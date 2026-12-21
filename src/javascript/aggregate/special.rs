//! Internal slots for non-escaping built-in objects. The source binding
//! remains a separate TDZ guard, even if a method only reads hidden data.
use super::{Aggregate, Node, Result, Scope, collections, unsupported};

#[derive(Clone)]
pub(super) struct Internal<'a> {
    init: Node<'a>,
    pub(super) collection: Option<collections::Kind>,
    pub(super) slot: String,
}

impl Internal<'_> {
    pub(super) fn initialize(
        &self,
        scope: &Scope,
        steps: &mut Vec<String>,
        reserved: bool,
    ) -> Result<()> {
        if let Some(kind) = self.collection {
            if !reserved {
                steps.push(format!("(.reserve \"{}\" false)", self.slot));
            }
            return scope.collection_build(kind, self.init, &self.slot, steps);
        }
        if !scope.intrinsic("Date") {
            return Err(unsupported(self.init));
        }
        let args = self.init.list("arguments");
        // An empty spread can otherwise turn a deterministic constructor
        // into an implicit read of the host clock.
        if args.iter().all(|a| a.kind() == "SpreadElement") {
            return Err(unsupported(self.init));
        }
        let value = if let [arg] = args.as_slice()
            && let Some(slot) = scope.date_slot(*arg, steps)?
        {
            format!("(.read \"{slot}\")")
        } else {
            format!("(.dateNew {})", scope.vector_args(&args, steps)?)
        };
        let slot = &self.slot;
        steps.push(if reserved {
            format!("(.initialize \"{slot}\" {value})")
        } else {
            format!("(.declare \"{slot}\" true {value})")
        });
        Ok(())
    }

    pub(super) fn json(&self) -> String {
        if self.collection.is_some() {
            return "(.jsonRecord [])".into();
        }
        format!("(.jsonValue (.dateGet .json (.read \"{}\")))", self.slot)
    }
}

impl Scope<'_> {
    pub(super) fn special_layout<'b>(&self, init: Node<'b>) -> Option<Aggregate<'b>> {
        let callee = init.child("callee")?;
        let collection = self.collection_result(init);
        if collection.is_none() && (callee.kind() != "Identifier" || callee.text() != "Date") {
            return None;
        }
        Some(Aggregate {
            array: false,
            typed: None,
            internal: Some(Internal {
                init,
                collection,
                slot: self.temp(),
            }),
            fields: vec![],
            vector: None,
            arguments: false,
        })
    }

    pub(in crate::javascript) fn date_slot(
        &self,
        obj: Node,
        steps: &mut Vec<String>,
    ) -> Result<Option<String>> {
        if self.collection_result(obj).is_some() {
            return Ok(None);
        }
        match obj.kind() {
            "NewExpression" => {
                let Some(layout) = self.special_layout(obj) else {
                    return Ok(None);
                };
                layout.initialize(self, steps, false)?;
                Ok(layout.internal.map(|i| i.slot))
            }
            "Identifier" => {
                let Some(internal) = self.aggregate(obj.text()).and_then(|a| a.internal.as_ref())
                else {
                    return Ok(None);
                };
                steps.push(format!("(.evaluate (.read \"{}\"))", obj.text()));
                Ok(Some(internal.slot.clone()))
            }
            _ => Ok(None),
        }
    }

    pub(super) fn special_call(
        &self,
        obj: Node,
        name: &str,
        args: &[Node],
        steps: &mut Vec<String>,
    ) -> Result<Option<String>> {
        if self.collection_result(obj).is_some() {
            return self.collection_call(obj, name, args, steps).map(Some);
        }
        let Some(slot) = self.date_slot(obj, steps)? else {
            return Ok(None);
        };
        let (op, set) = date_method(name).ok_or_else(|| unsupported(obj))?;
        // The receiver is obtained before the arguments. Read its time
        // only after all arguments (including ignored extras) have run.
        let args = self.vector_args(args, steps)?;
        let read = format!("(.read \"{slot}\")");
        if set {
            steps.push(format!(
                "(.assign \"{slot}\" (.dateSet .{op} {read} {args}))"
            ));
            Ok(Some(read))
        } else {
            Ok(Some(format!("(.dateGet .{op} {read})")))
        }
    }
}

// Local forms use the explicit UTC host profile of Leaner.Source.Date.
fn date_method(name: &str) -> Option<(&'static str, bool)> {
    let op = match name {
        "valueOf" | "getTime" => "time",
        "getDay" | "getUTCDay" => "day",
        "getTimezoneOffset" => "timezoneOffset",
        "toISOString" => "isoString",
        "toUTCString" => "utcString",
        "toJSON" => "json",
        "toDateString" => "dateString",
        "toTimeString" => "timeString",
        "toString" => "string",
        "setTime" => return Some(("time", true)),
        _ => {
            let field = name
                .strip_prefix("get")
                .or_else(|| name.strip_prefix("set"))?;
            let op = match field.strip_prefix("UTC").unwrap_or(field) {
                "FullYear" => "fullYear",
                "Month" => "month",
                "Date" => "date",
                "Hours" => "hours",
                "Minutes" => "minutes",
                "Seconds" => "seconds",
                "Milliseconds" => "milliseconds",
                _ => return None,
            };
            return Some((op, name.starts_with("set")));
        }
    };
    Some((op, false))
}
