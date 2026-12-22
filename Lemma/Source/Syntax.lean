namespace Lemma.Source

/-- A strict, import-free module with one ordinary function declaration:
    `export function name(parameter) { return !operand; }`.
    Keep the reference separate from its binder until scope checking. -/
structure Module where
  name : String
  parameter : String
  operand : String
  deriving Repr, DecidableEq

end Lemma.Source
