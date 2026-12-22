//! The verifier and project manifests share one catalog of bundled Lean sources.
use std::io;

macro_rules! modules {
    ($($name:literal),* $(,)?) => {
        &[$(($name, include_str!(concat!("../Leaner/", $name, ".lean")))),*]
    };
}

type Module = (&'static str, &'static str);

const BUNDLED: &[Module] = modules![
    "Check/Project",
    "Runtime/Arithmetic",
    "Runtime/Binary64",
    "Runtime/Bitwise",
    "Runtime/Number",
    "Source",
    "Source/ArrayOps",
    "Source/BigInt",
    "Source/BigInt/Check",
    "Source/BigInt/Proofs",
    "Source/Casing",
    "Source/Check",
    "Source/Collection",
    "Source/Date",
    "Source/Decimal",
    "Source/Dense",
    "Source/Elementary",
    "Source/Env",
    "Source/Eval",
    "Source/Heap",
    "Source/Heap/Action",
    "Source/Heap/Arguments",
    "Source/Heap/ArrayFromAsync",
    "Source/Heap/Arrays",
    "Source/Heap/AsyncGenerators",
    "Source/Heap/AsyncGenerators/Core",
    "Source/Heap/AsyncIterators",
    "Source/Heap/AsyncTasks",
    "Source/Heap/AsyncTasks/Core",
    "Source/Heap/Atomics",
    "Source/Heap/Base",
    "Source/Heap/Binary",
    "Source/Heap/Binary/Base",
    "Source/Heap/Binary/Buffer",
    "Source/Heap/Binary/Codecs",
    "Source/Heap/Binary/Methods",
    "Source/Heap/Binary/Typed",
    "Source/Heap/Bytes",
    "Source/Heap/Cells",
    "Source/Heap/Certified",
    "Source/Heap/Certified/Arithmetic",
    "Source/Heap/Certified/Branches",
    "Source/Heap/Certified/Control",
    "Source/Heap/Certified/Expressions",
    "Source/Heap/Certified/Source",
    "Source/Heap/Certified/Split",
    "Source/Heap/Classes",
    "Source/Heap/Code",
    "Source/Heap/Collection",
    "Source/Heap/Convert",
    "Source/Heap/Dates",
    "Source/Heap/Dates/Locale",
    "Source/Heap/Dates/LocaleFormat",
    "Source/Heap/Disposal",
    "Source/Heap/Elements",
    "Source/Heap/Environments",
    "Source/Heap/Evaluation",
    "Source/Heap/Functions",
    "Source/Heap/Generators",
    "Source/Heap/Instructions",
    "Source/Heap/Iterator",
    "Source/Heap/IteratorHelpers",
    "Source/Heap/Json",
    "Source/Heap/JsonObjects",
    "Source/Heap/Machine",
    "Source/Heap/Maps",
    "Source/Heap/Modules",
    "Source/Heap/Object",
    "Source/Heap/Objects",
    "Source/Heap/Primitive",
    "Source/Heap/Promises",
    "Source/Heap/Promises/Core",
    "Source/Heap/Proof",
    "Source/Heap/Properties",
    "Source/Heap/Proxies",
    "Source/Heap/Realm",
    "Source/Heap/RegexObjects",
    "Source/Heap/RegexObjects/Text",
    "Source/Heap/Regexp",
    "Source/Heap/Regexp/Exec",
    "Source/Heap/Regexp/Model",
    "Source/Heap/Regexp/Parser",
    "Source/Heap/Regexp/Unicode",
    "Source/Heap/Regexp/UnicodeData",
    "Source/Heap/Scalar",
    "Source/Heap/Steps",
    "Source/Heap/Strings",
    "Source/Heap/SumPrecise",
    "Source/Heap/WeakRefs",
    "Source/Heap/World",
    "Source/Json",
    "Source/Keyed",
    "Source/Local",
    "Source/Local/Arithmetic",
    "Source/Local/Binding",
    "Source/Local/BooleanExpr",
    "Source/Local/Branch",
    "Source/Local/Calls",
    "Source/Local/Certified",
    "Source/Local/Compatibility",
    "Source/Local/Compose",
    "Source/Local/Conditional",
    "Source/Local/Equality",
    "Source/Local/Fold",
    "Source/Local/Formula",
    "Source/Local/Infix",
    "Source/Local/MappedUnary",
    "Source/Local/Named",
    "Source/Local/Predicate",
    "Source/Local/Proofs",
    "Source/Local/Unary",
    "Source/Local/While",
    "Source/Machine",
    "Source/Math",
    "Source/Normalize",
    "Source/NumberText",
    "Source/Operators",
    "Source/ParsePrefix",
    "Source/Power",
    "Source/Precision",
    "Source/Radix",
    "Source/Regexp",
    "Source/StringNumeric",
    "Source/StringOps",
    "Source/Syntax",
    "Source/Trig",
    "Source/TypedArray",
    "Source/Uri",
    "Source/Value",
    "Source/Vector",
    "Theorems/Number",
];

/// The Leaner modules required by generated Lean text, in dependency order.
/// Only the contiguous leading imports emitted by Leaner are recognized.
/// This is a catalog lookup for generated code, not a general Lean parser.
pub fn dependencies(code: &str) -> io::Result<Vec<Module>> {
    fn visit(code: &str, out: &mut Vec<Module>, stack: &mut Vec<&str>) -> io::Result<()> {
        for name in code.lines().map_while(|s| s.strip_prefix("import ")) {
            let Some(module) = name.strip_prefix("Leaner.") else {
                continue;
            };
            let path = module.replace('.', "/");
            let &(id, text) = BUNDLED
                .iter()
                .find(|(id, _)| *id == path)
                .ok_or_else(|| io::Error::other(format!("Missing bundled module {name}.")))?;
            if out.iter().any(|(built, _)| *built == id) {
                continue;
            }
            if stack.contains(&id) {
                return Err(io::Error::other(format!("Cyclic bundled import {name}.")));
            }
            stack.push(id);
            visit(text, out, stack)?;
            stack.pop();
            out.push((id, text));
        }
        Ok(())
    }
    let mut out = Vec::new();
    visit(code, &mut out, &mut Vec::new())?;
    Ok(out)
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn private_module_graph_covers_every_import_once_before_use() {
        let mut names = std::collections::BTreeSet::new();
        for (id, text) in BUNDLED {
            assert!(names.insert(id));
            let imports = dependencies(text).unwrap();
            for import in text
                .lines()
                .filter_map(|s| s.strip_prefix("import Leaner."))
            {
                let path = import.replace('.', "/");
                assert!(
                    imports.iter().any(|(dep, _)| *dep == path),
                    "{id} -> {import}"
                );
            }
        }
        let order = dependencies(
            "import Leaner.Source.Local.Named\nimport Leaner.Source.Local.Conditional\n",
        )
        .unwrap();
        let index = |name| order.iter().position(|(id, _)| *id == name).unwrap();
        assert!(index("Source/Local/Infix") < index("Source/Local/Named"));
        assert!(index("Source/Local/Equality") < index("Source/Local/Conditional"));
        assert_eq!(
            order.iter().filter(|(id, _)| *id == "Source/Local").count(),
            1
        );
        assert!(!order.iter().any(|(id, _)| *id == "Source/Local/While"));
        let heap = dependencies("import Leaner.Source.Heap\n").unwrap();
        assert_eq!(heap.last().unwrap().0, "Source/Heap");
        assert!(heap.iter().any(|(id, _)| *id == "Source/Heap/Machine"));
        assert!(!heap.iter().any(|(id, _)| *id == "Source/Local"));
        let certified =
            dependencies("import Leaner.Source.Heap\nimport Leaner.Source.Heap.Certified\n")
                .unwrap();
        assert_eq!(certified.last().unwrap().0, "Source/Heap/Certified");
        assert!(
            certified
                .iter()
                .any(|(id, _)| *id == "Source/Heap/Certified/Source")
        );
        assert_eq!(
            certified
                .iter()
                .filter(|(id, _)| *id == "Source/Heap")
                .count(),
            1
        );
        assert!(dependencies("import Leaner.OutOfTree").is_err());
    }
}
