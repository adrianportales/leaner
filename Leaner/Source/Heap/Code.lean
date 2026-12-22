import Leaner.Source.Heap.Base

/-!
Stack instructions for ECMAScript execution with escaping references.
Every jump target is an instruction index within the current function.
User calls, accessors and implicit conversions may suspend the current action.
The caller can inspect the whole resulting store or a projection of a trace.
-/
namespace Leaner.Source.Heap

inductive Form where
  | module | ordinary | arrow | method | getter | setter
  | baseClass | derivedClass
  | generator | asyncGenerator
  | asyncFn | asyncArrow
  deriving Repr, DecidableEq, Inhabited

def Form.constructable : Form → Bool
  | .ordinary | .baseClass | .derivedClass => true
  | _ => false

def Form.asynchronous : Form → Bool
  | .asyncFn | .asyncArrow => true
  | _ => false

inductive Test where
  | truthy | falsy | nullish | present | defined | absent
  deriving Repr, DecidableEq

def Test.check : Test → Val → Bool
  | .truthy, v => v.truthy
  | .falsy, v => !v.truthy
  | .nullish, v => v.nullish
  | .present, v => !v.nullish
  | .defined, v => v != .undefined
  | .absent, v => v == .undefined

inductive Define where
  | data | method | getter | setter | prototype
  deriving Repr, DecidableEq

/-- Operand order in the comments runs from the bottom of the stack to
the top. A new function starts with an empty stack and its saved arguments. -/
inductive Instr where
  | lit (v : Value)
  | regexp (source flags : Units)
  | template (parts : List (Option Units × Units))
  | importMeta (file : Nat)
  | dynamicImport (file : Nat)
  | jsonModule (file : Nat)
  | dup (depth : Nat)
  | swap
  | pop
  | read (name : String)
  | typeName (name : String)
  | globals (lexical functions variables : List String)
  | scriptScope
  | saveVars
  | publishBlock (name : String)
  | evalScope (names barriers : List String)
  | simpleCatch (name : String)
  | evalVars (functions variables legacy : List String)
  | evalWrite (name : String)
  | evalEnd
  | openWith
  | methodName (name : String)
  | eraseName (name : String)
  | resolveName (name : String)
  | loadName (name : String)
  | storeName (name : String)
  | stepName (name : String) (increment prefixForm : Bool)
  | reserve (name : String) (writable : Bool)
  | init (name : String)
  | write (name : String)
  | param (index : Nat)
  | rest (index : Nat)
  | actuals
  | mapped (names : List String)
  | closure (index : Nat)
  | inferName
  | privateName (name : String)
  /-- The optional inferred name is the computed key below the heritage. -/
  | classStart (index : Nat) (dynamicName : Bool)
  | classMethod (mode : Define) (isStatic : Bool)
  | classField (isStatic : Bool)
  | classBlock
  | classFinish
  | superRef
  | superCtor
  | superCall (count : Nat)
  | superApply
  | superDefault
  | startGenerator
  | startAsyncGenerator
  | asyncYield
  | asyncDelegate
  | asyncDelegated
  | yieldValue
  | resumeYield
  | delegateYield
  | awaitValue
  | unary (op : UnaryOp)
  | binary (op : BinOp)
  | logicalNot
  | typeOf
  | inOp
  | instanceOf
  | text
  | key
  | object
  | array
  | append
  | hole
  | spread
  | copyData
  | requireBase
  | objectRest (count : Nat)
  | iterate
  | asyncIterate (closePC : Nat)
  | asyncNext
  | asyncDone (done : Nat)
  | asyncClose
  | asyncClosed
  | enumerate
  | next (done : Nat)
  | take
  | elision
  | collect
  /-- Object, key, value to object. Used by literal properties and class elements. -/
  | define (mode : Define) (enumerable : Bool)
  /-- Simple assignment delays key conversion until after the RHS.
  For read-modify-write, GetValue saves the key in the reference. -/
  | get
  | getKeep
  | put
  | erase
  /-- Receiver, raw key to previous or updated numeric value. -/
  | update (increment prefixForm : Bool)
  /-- Function, receiver, then arguments in source order. -/
  | call (count : Nat)
  | apply
  | callEval (count : Option Nat)
  | construct (count : Nat)
  | constructArray
  | jump (pc : Nat)
  | branch (cond : Test) (pc : Nat)
  /-- Drop the operands that belong to an untaken assignment or chain. -/
  | keep (drop : Nat)
  | enter
  | copy (names : List String)
  | leave
  | catchAt (pc : Nat)
  | finallyAt (pc : Nat)
  | escape (target count : Nat)
  | resume
  | ret
  | raise
  | expressionResult
  | resetResult
  | moduleEnd
  deriving Repr

structure Function where
  name : String
  form : Form
  arity : Nat
  selfName : Option String := none
  strict : Bool := true
  classInitializer : Bool := false
  /-- Source index, UTF-16 offset and length of the original definition.
  Fragment indices immediately follow module indices. -/
  source : Option (Nat × Nat × Nat) := none
  body : Array Instr
  deriving Repr

/-- A resolved name denotes a binding, never a snapshot of its value.
The two offsets split declaration instantiation from evaluation. -/
structure ModulePlan where
  path : String
  hoist : Nat
  evaluate : Nat
  requests : List Nat := []
  hasTLA : Bool := false
  /-- A deferred parse or link error on a dynamic import path. -/
  loadError : Option Fault := none
  spaces : List (String × Nat) := []
  imports : List (String × Nat × String) := []
  exports : List (String × Nat × String) := []
  deriving Repr

inductive FragmentGoal where
  | dynamic | eval | strictEval
  deriving Repr, DecidableEq

/-- The caller's environment determines the validity of contextual
syntax in eval input, including private names from enclosing classes. -/
structure EvalNeeds where
  newTarget : Bool := false
  superProperty : Bool := false
  superCall : Bool := false
  arguments : Bool := false
  privateNames : List String := []
  deriving Repr

/-- Source text admitted for dynamic compilation. Keep the parameter
boundary even if two different argument lists spell the same function.
A missing entry records a catchable parse failure. -/
structure Fragment where
  owner : Nat
  source : Units
  split : Nat
  entry : Option Nat
  goal : FragmentGoal := .dynamic
  needs : EvalNeeds := {}
  deriving Repr

structure Program where
  /-- Entry zero instantiates and evaluates the source module. -/
  code : Array Function
  /-- Exported name to local live binding. -/
  exports : List (String × String)
  sources : Array String := #[]
  modules : Array ModulePlan := #[]
  order : List Nat := []
  /-- A single unlinked module with top-level await. -/
  asyncMain : Bool := false
  /-- Script goal with global bindings and statement completion values. -/
  script : Bool := false
  fragments : Array Fragment := #[]
  deriving Repr

end Leaner.Source.Heap
