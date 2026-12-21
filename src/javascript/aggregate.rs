//! Scalar replacement for fixed-shape, unaliased records and dense arrays.
//! Each own property is a hidden mutable cell. The source binding is a
//! separate TDZ guard initialized only after all initializers have succeeded.
//! Any operation that can expose the object identity is rejected.
use super::{Node, Result, Scope, UNDEFINED, sequence, unsupported};
mod callbacks;
mod collections;
mod methods;
mod pattern;
mod special;
mod typed;
mod vectors;
pub(super) use pattern::bound_names;
use std::borrow::Cow;

#[derive(Clone)]
struct Field<'a> {
    key: Vec<u16>,
    slot: String,
    init: Option<Node<'a>>,
}

#[derive(Clone)]
pub(super) struct Aggregate<'a> {
    array: bool,
    typed: Option<typed::Kind<'a>>,
    internal: Option<special::Internal<'a>>,
    fields: Vec<Field<'a>>,
    vector: Option<String>,
    arguments: bool,
}

fn digits(n: u64) -> Vec<u16> {
    n.to_string().encode_utf16().collect()
}

fn literal_key(key: Node, computed: bool) -> Result<Vec<u16>> {
    Ok(match key.kind() {
        "Identifier" if !computed => key.text().encode_utf16().collect(),
        "number" => digits(key.constant().ok_or_else(|| unsupported(key))? as u64),
        "bigint" => key.text().encode_utf16().collect(),
        "string" => key.units().to_vec(),
        _ => return Err(unsupported(key)),
    })
}

fn key(e: Node) -> Result<Vec<u16>> {
    literal_key(e.get("property"), e.kind() == "ComputedMember")
}

fn is(text: &[u16], name: &str) -> bool {
    text.iter().copied().eq(name.encode_utf16())
}

impl Aggregate<'_> {
    fn stored(name: String, arguments: bool) -> Self {
        Self {
            array: true,
            typed: None,
            internal: None,
            fields: Vec::new(),
            vector: Some(name),
            arguments,
        }
    }

    fn reference(&self) -> String {
        if let Some(name) = &self.vector {
            return format!("(.stored \"{name}\")");
        }
        let names: Vec<_> = self.fields.iter().map(|field| &field.slot).collect();
        format!("(.slots {names:?})")
    }

    fn length(&self) -> String {
        if self.vector.is_some() {
            format!("(.arrayLength {})", self.reference())
        } else {
            format!("(.lit (.number (.ofNat {})))", self.fields.len())
        }
    }

    fn field(&self, key: &[u16]) -> Option<&str> {
        // Duplicate data keys overwrite earlier values, whose initializers
        // must still have run in source order.
        self.fields
            .iter()
            .rev()
            .find(|f| f.key == key)
            .map(|f| f.slot.as_str())
    }

    fn read(&self, e: Node) -> Result<String> {
        self.read_key(e, &key(e)?)
    }

    fn read_key(&self, e: Node, k: &[u16]) -> Result<String> {
        if let Some(internal) = &self.internal {
            if is(k, "size")
                && let Some(kind) = internal.collection
            {
                return Ok(format!(
                    "(.collection (.count .{} (.stored \"{}\")))",
                    kind.op(),
                    internal.slot
                ));
            }
            return Err(unsupported(e));
        }
        if let Some(slot) = self.field(k) {
            return Ok(format!("(.read \"{slot}\")"));
        }
        if self.array && is(k, "length") {
            return Ok(self.length());
        }
        if let Some(kind) = self.typed
            && let Some(size) = kind.metadata(k, self.fields.len())
        {
            return Ok(format!("(.lit (.number (.ofNat {size})))"));
        }
        // On standard unmodified prototypes numeric keys cannot resolve to
        // an inherited method, including beyond the end of a dense array.
        if !k.is_empty() && k.iter().all(|c| (48..=57).contains(c)) {
            if self.vector.is_some() {
                return Ok(format!(
                    "(.arrayIndex {} (.lit (.string {k:?})))",
                    self.reference()
                ));
            }
            return Ok(UNDEFINED.into());
        }
        // Absent properties of plain records are undefined except for
        // the names inherited from a pristine Object.prototype.
        if !self.array
            && ![
                "__proto__",
                "constructor",
                "toString",
                "toLocaleString",
                "valueOf",
                "hasOwnProperty",
                "isPrototypeOf",
                "propertyIsEnumerable",
                "__defineGetter__",
                "__defineSetter__",
                "__lookupGetter__",
                "__lookupSetter__",
            ]
            .iter()
            .any(|s| is(k, s))
        {
            return Ok(UNDEFINED.into());
        }
        Err(unsupported(e))
    }

    fn initialize(&self, scope: &Scope, parts: &mut Vec<String>, reserved: bool) -> Result<()> {
        if let Some(internal) = &self.internal {
            return internal.initialize(scope, parts, reserved);
        }
        // Check after lexical declaration collection, including later TDZ shadows.
        if let Some(kind) = self.typed {
            kind.require_intrinsic(scope)?;
        }
        for field in &self.fields {
            let value = match field.init {
                Some(node) => scope.expr(node, parts)?,
                None => self
                    .typed
                    .expect("zero-filled typed array")
                    .zero()
                    .to_owned(),
            };
            let slot = &field.slot;
            parts.push(if reserved {
                format!("(.initialize \"{slot}\" {value})")
            } else {
                format!("(.declare \"{slot}\" true {value})")
            });
        }
        // The complete input literal is evaluated before element conversion.
        if let Some(kind) = self.typed {
            for f in self.fields.iter().filter(|f| f.init.is_some()) {
                let slot = &f.slot;
                parts.push(format!(
                    "(.assign \"{slot}\" (.typed .{} (.read \"{slot}\")))",
                    kind.op
                ));
            }
        }
        Ok(())
    }

    // A balanced selection keeps the Lean expression depth logarithmic.
    fn select(&self, index: &str) -> String {
        if self.vector.is_some() {
            return format!("(.arrayIndex {} {index})", self.reference());
        }
        fn tree(fields: &[Field], base: usize, index: &str) -> String {
            match fields {
                [] => UNDEFINED.into(),
                [field] => format!(
                    "(.choose (.bin .eq {index} (.lit (.bigint {base}))) (.read \"{}\") {UNDEFINED})",
                    field.slot
                ),
                _ => {
                    let (left, right) = fields.split_at(fields.len() / 2);
                    let mid = base + left.len();
                    format!(
                        "(.choose (.bin .lt {index} (.lit (.bigint {mid}))) {} {})",
                        tree(left, base, index),
                        tree(right, mid, index)
                    )
                }
            }
        }
        tree(&self.fields, 0, index)
    }
}

impl<'a> Scope<'a> {
    // A computed property can name an inherited method. Accept numeric
    // keys only when successful evaluation guarantees a Number or BigInt.
    // Account for writes anywhere in this function, including back edges.
    // A shadow's write may conservatively disqualify a name.
    pub(super) fn record_writes(&mut self, e: Node<'a>) {
        if let Some((mut receiver, _)) = vectors::resizer(e) {
            while let Some((base, _)) = vectors::mutator(receiver) {
                receiver = base;
            }
            if receiver.kind() == "Identifier" {
                self.resized.insert(receiver.text());
            }
        }
        if matches!(
            e.kind(),
            "AssignmentExpression" | "ForOfStatement" | "ForInStatement"
        ) {
            let lhs = e.get("left");
            let numeric_update = e.kind() == "AssignmentExpression"
                && match e.operator() {
                    "-=" | "*=" | "/=" | "%=" | "**=" | "&=" | "|=" | "^=" | "<<=" | ">>="
                    | ">>>=" => true,
                    "+=" | "=" => matches!(e.get("right").kind(), "number" | "bigint"),
                    _ => false,
                };
            if lhs.kind() == "Identifier" && !numeric_update {
                self.unsafe_writes.insert(lhs.text());
            }
        }
        for child in e.children() {
            self.record_writes(child);
        }
    }

    pub(super) fn numeric_key(&self, e: Node) -> bool {
        match e.kind() {
            "Identifier" => self
                .locals
                .iter()
                .rposition(|n| *n == e.text())
                .is_some_and(|index| self.numeric.contains(&index)),
            "number" | "bigint" | "UpdateExpression" => true,
            "UnaryExpression" => matches!(e.operator(), "+" | "-" | "~"),
            "BinaryExpression" => match e.operator() {
                "-" | "*" | "/" | "%" | "**" | "&" | "|" | "^" | "<<" | ">>" | ">>>" => true,
                "+" => self.numeric_key(e.get("left")) && self.numeric_key(e.get("right")),
                _ => false,
            },
            _ => false,
        }
    }

    fn layout<'b>(&self, init: Node<'b>) -> Result<Aggregate<'b>> {
        if init.kind() == "NewExpression" || collections::algebra(init).is_some() {
            if let Some(layout) = self.special_layout(init) {
                return Ok(layout);
            }
            return self.typed_layout(init);
        }
        let mut fields = Vec::new();
        let array = init.kind() == "ArrayExpression";
        if array {
            for (i, element) in init.list("elements").into_iter().enumerate() {
                fields.push(Field {
                    key: digits(i as u64),
                    slot: self.temp(),
                    init: Some(element),
                });
            }
        } else {
            for prop in init.list("properties") {
                if prop.kind() != "Property" || prop.declaration_kind() != "init" {
                    return Err(unsupported(prop));
                }
                let key = literal_key(prop.get("key"), false)?;
                if is(&key, "__proto__") {
                    return Err(unsupported(prop));
                }
                fields.push(Field {
                    key,
                    slot: self.temp(),
                    init: Some(prop.get("value")),
                });
            }
        }
        Ok(Aggregate {
            array,
            fields,
            typed: None,
            internal: None,
            vector: None,
            arguments: false,
        })
    }

    pub(super) fn bind_vector(&mut self, name: &'a str, slot: String, arguments: bool) {
        self.aggregates
            .insert(self.locals.len(), Aggregate::stored(slot, arguments));
        self.locals.push(name);
    }

    pub(super) fn aggregate(&self, name: &str) -> Option<&Aggregate<'a>> {
        let index = self.locals.iter().rposition(|n| *n == name)?;
        self.aggregates.get(&index)
    }

    pub(super) fn truncate(&mut self, base: usize) {
        self.locals.truncate(base);
        self.numeric.retain(|index| *index < base);
        self.aggregates.retain(|&index, _| index < base);
    }

    pub(super) fn bind_lexical(&mut self, d: Node<'a>) -> Result<Vec<&'a str>> {
        if d.get("id").kind() != "Identifier" {
            let names = bound_names(d.get("id"))?;
            self.locals.extend(&names);
            return Ok(names);
        }
        let name = d.get("id").identifier()?;
        if !self.unsafe_writes.contains(name)
            && d.child("init")
                .is_some_and(|e| matches!(e.kind(), "number" | "bigint"))
        {
            self.numeric.insert(self.locals.len());
        }
        if let Some(init) = d.child("init")
            && (self.vector_result(init)
                || (init.kind() == "ArrayExpression" && self.resized.contains(name)))
        {
            self.aggregates
                .insert(self.locals.len(), Aggregate::stored(self.temp(), false));
        } else if let Some(init) = d.child("init")
            && (collections::algebra(init).is_some()
                || matches!(
                    init.kind(),
                    "ArrayExpression" | "ObjectExpression" | "NewExpression"
                ))
        {
            let layout = self.layout(init)?;
            self.aggregates.insert(self.locals.len(), layout);
        }
        self.locals.push(name);
        Ok(vec![name])
    }

    pub(super) fn reserve_fields(&self, name: &str, parts: &mut Vec<String>) {
        if let Some(a) = self.aggregate(name) {
            if let Some(internal) = &a.internal {
                parts.push(format!("(.reserve \"{}\" true)", internal.slot));
            }
            if let Some(slot) = &a.vector {
                parts.push(format!("(.reserve \"{slot}\" false)"));
            }
            for f in &a.fields {
                parts.push(format!("(.reserve \"{}\" true)", f.slot));
            }
        }
    }

    pub(super) fn init_lexical(
        &self,
        d: Node,
        parts: &mut Vec<String>,
        reserved: bool,
    ) -> Result<String> {
        let name = d.get("id").identifier()?;
        if let Some(a) = self.aggregate(name) {
            if let Some(slot) = &a.vector {
                if !reserved {
                    parts.push(format!("(.reserve \"{slot}\" false)"));
                }
                self.vector_build(d.get("init"), &a.reference(), parts)?;
            } else {
                a.initialize(self, parts, reserved)?;
            }
            Ok(UNDEFINED.into())
        } else {
            d.child("init")
                .map(|init| self.expr(init, parts))
                .unwrap_or_else(|| Ok(UNDEFINED.into()))
        }
    }

    pub(super) fn aggregate_member(
        &self,
        e: Node,
        steps: &mut Vec<String>,
    ) -> Result<Option<String>> {
        let obj = e.get("object");
        let dynamic = e.kind() == "ComputedMember"
            && self.numeric_key(e.get("property"))
            && e.get("property").constant().is_none()
            && e.get("property").kind() != "bigint";
        if obj.kind() == "Identifier"
            && let Some(a) = self.aggregate(obj.text())
        {
            if a.array && dynamic {
                steps.push(format!("(.evaluate (.read \"{}\"))", obj.text()));
                let value = self.expr(e.get("property"), steps)?;
                let index = self.save(steps, value);
                return Ok(Some(a.select(&index)));
            }
            return Ok(Some(format!(
                "(.comma (.read \"{}\") {})",
                obj.text(),
                a.read(e)?
            )));
        }
        if let Some(a) = self.data(obj, steps)? {
            if a.array && dynamic {
                let value = self.expr(e.get("property"), steps)?;
                let index = self.save(steps, value);
                return Ok(Some(a.select(&index)));
            }
            return a.read(e).map(Some);
        }
        Ok(None)
    }

    pub(super) fn destination(&self, target: Node, steps: &mut Vec<String>) -> Result<String> {
        if matches!(target.kind(), "MemberExpression" | "ComputedMember") {
            let name = target.get("object").identifier()?;
            if let Some(a) = self.aggregate(name) {
                if a.typed.is_some() {
                    return Err(unsupported(target));
                }
                let slot = a.field(&key(target)?).ok_or_else(|| unsupported(target))?;
                // Evaluate the member base before the RHS, even for plain '='.
                steps.push(format!("(.evaluate (.read \"{name}\"))"));
                return Ok(slot.to_owned());
            }
        } else if target.kind() == "Identifier" {
            let name = target.text();
            if self.locals.contains(&name) && self.aggregate(name).is_none() {
                return Ok(name.to_owned());
            }
        }
        Err(unsupported(target))
    }

    // Evaluate the base before any arguments, including the lexical TDZ
    // check. Defer reading individual fields until the operation needs them.
    fn data<'b>(
        &'b self,
        e: Node<'b>,
        steps: &mut Vec<String>,
    ) -> Result<Option<Cow<'b, Aggregate<'b>>>> {
        if let Some(a) = self.insertion_result(e, steps)? {
            return Ok(Some(Cow::Owned(a)));
        }
        if collections::algebra(e).is_some() {
            let layout = self.layout(e)?;
            layout.initialize(self, steps, false)?;
            return Ok(Some(Cow::Owned(layout)));
        }
        if self.vector_result(e) {
            let layout = self.new_vector(steps);
            self.vector_build(e, &layout.reference(), steps)?;
            return Ok(Some(Cow::Owned(layout)));
        }
        if let Some((receiver, op)) = vectors::mutator(e) {
            let Some(layout) = self.data(receiver, steps)? else {
                return Err(unsupported(e));
            };
            if !layout.ordinary_array() {
                return Err(unsupported(receiver));
            }
            let dest = layout.reference();
            let args = self.vector_args(&e.list("arguments"), steps)?;
            steps.push(format!(
                "(.makeArray {dest} (.transform .{op} {dest} {args}))"
            ));
            return Ok(Some(layout));
        }
        match e.kind() {
            "ArrayExpression" | "ObjectExpression" | "NewExpression" => {
                let layout = self.layout(e)?;
                layout.initialize(self, steps, false)?;
                Ok(Some(Cow::Owned(layout)))
            }
            "Identifier" => {
                let Some(a) = self.aggregate(e.text()) else {
                    return Ok(None);
                };
                steps.push(format!("(.evaluate (.read \"{}\"))", e.text()));
                Ok(Some(Cow::Borrowed(a)))
            }
            _ => Ok(None),
        }
    }

    // The built-in array iterator reads each slot when advancing, so a
    // mutation of an upcoming element is visible on the next iteration.
    pub(super) fn for_of(&mut self, s: Node<'a>, labels: &[&str]) -> Result<String> {
        let base = self.locals.len();
        let lhs = s.get("left");
        let rhs = s.get("right");
        let mut parts = Vec::new();
        let (name, lexical, mutable) = if lhs.kind() == "VariableDeclaration" {
            let name = lhs.list("declarations")[0].get("id").identifier()?;
            match lhs.declaration_kind() {
                "let" | "const" => (name, true, lhs.declaration_kind() == "let"),
                "var" => (name, false, true),
                _ => return Err(unsupported(lhs)),
            }
        } else {
            (lhs.identifier()?, false, true)
        };
        if lexical {
            // The head binding shadows outer names while evaluating the RHS.
            self.locals.push(name);
            parts.push(format!("(.reserve \"{name}\" {mutable})"));
        } else if !self.locals.contains(&name) || self.aggregate(name).is_some() {
            return Err(unsupported(lhs));
        }
        let data = if s.kind() == "ForInStatement" {
            let keys = self.new_vector(&mut parts);
            let source = self.properties(rhs, true, true, &mut parts)?;
            parts.push(format!("(.makeArray {} {source})", keys.reference()));
            Some(Cow::Owned(keys))
        } else if let Some(view) = self.consume_collection(rhs, &mut parts)? {
            if collections::may_mutate(s.get("body")) {
                return Err(unsupported(s));
            }
            let values = self.new_vector(&mut parts);
            parts.push(format!(
                "(.makeArray {} (.drop {view} 0))",
                values.reference()
            ));
            Some(Cow::Owned(values))
        } else {
            self.data(rhs, &mut parts)?
        };
        let arr = data.as_deref().filter(|a| a.array);
        let counter = self.temp();
        let index = format!("(.read \"{counter}\")");
        let (guard, current, next) = if let Some(arr) = arr {
            (
                if arr.vector.is_some() {
                    format!("(.bin .lt {index} (.arraySize {}))", arr.reference())
                } else {
                    format!("(.bin .lt {index} (.lit (.bigint {})))", arr.fields.len())
                },
                arr.select(&index),
                format!("(.unary .inc {index})"),
            )
        } else {
            let source = self.expr(rhs, &mut parts)?;
            let string = self.save(&mut parts, format!("(.unary .requireString {source})"));
            let item = format!("(.stringOp .iteratorElement {string} {index} {UNDEFINED})");
            // Read the original string on the back edge. Reassigning the
            // iteration binding cannot change the iterator's next index.
            (
                format!("(.bin .lt {index} (.unary .length {string}))"),
                item.clone(),
                format!("(.bin .add {index} (.unary .length {item}))"),
            )
        };
        let binding = if lexical {
            format!("(.declare \"{name}\" {mutable} {current})")
        } else {
            format!("(.assign \"{name}\" {current})")
        };
        let zero = if arr.is_some_and(|a| a.vector.is_some()) {
            "(.bigint 0)"
        } else {
            "(.number .zero)"
        };
        let body = self.stmt(s.get("body"))?;
        let update = format!("(.assign \"{counter}\" {next})");
        parts.push(format!("(.declare \"{counter}\" true (.lit {zero}))"));
        parts.push(super::labelled(
            labels,
            format!("(.forLoop {guard} (.seq {binding} {body}) {update})"),
        ));
        self.truncate(base);
        Ok(format!("(.block {})", sequence(&parts)))
    }
}
