import Leaner.Source.Collection
import Leaner.Source.Vector

/-!
The private slots of local collections are never exposed as ordinary arrays.
Read all arguments from their saved slots after their side effects have run.
The only iterator consumers here immediately exhaust a pristine iterator.
-/
namespace Leaner.Source.Collection

inductive Build where
  | fromList (kind : Kind) (source : ArrayRef)
  | fromValue (kind : Kind) (slot : String)
  | fromPairs (rows : List ArrayRef)
  | insert (kind : Kind) (source args : ArrayRef)
  | erase (kind : Kind) (source args : ArrayRef)
  | view (kind : Kind) (source : ArrayRef) (names : Bool)
  | algebra (op : Algebra) (left : ArrayRef) (kind : Kind) (right : ArrayRef)
  deriving Repr, DecidableEq

def Build.eval (env : Env) : Build → Except Fault (List Value)
  | .fromList k src => do return ofList k (← src.read env)
  | .fromValue k slot => do
    let v ← env.read slot
    if v.nullish then return []
    let items ← ArraySource.eval env (.points slot)
    if k = .map && !items.isEmpty then throw .typeError
    return ofList k items
  | .fromPairs rows => do
    let pairs ← rows.mapM fun row => do
      let xs ← row.read env
      return [xs[0]?.getD .undefined, xs[1]?.getD .undefined]
    return ofList .map pairs.flatten
  | .insert kind src args => do
    let xs ← src.read env
    let vs ← args.read env
    let key := vs[0]?.getD .undefined
    return match kind with
      | .set => add xs key
      | .map => set xs key (vs[1]?.getD .undefined)
  | .erase k src args => do
    return delete k (← src.read env) ((← args.read env).headD .undefined)
  | .view k src names => do
    let xs ← src.read env
    return if names then keys k xs else values k xs
  | .algebra op left kind right => do
    return combine op (← left.read env) (keys kind (← right.read env))

inductive Query where
  | count (kind : Kind) (source : ArrayRef)
  | member (kind : Kind) (source args : ArrayRef)
  | lookup (source args : ArrayRef)
  | relation (op : Relation) (left : ArrayRef) (kind : Kind) (right : ArrayRef)
  deriving Repr, DecidableEq

def Query.eval (env : Env) : Query → Except Fault Value
  | .count k src => do return size k (← src.read env)
  | .member k src args => do
    return .bool (has k (← src.read env) ((← args.read env).headD .undefined))
  | .lookup src args => do
    return get (← src.read env) ((← args.read env).headD .undefined)
  | .relation op left k right => do
    return .bool (relate op (← left.read env) (keys k (← right.read env)))

@[simp] theorem Query.eval_scope (q : Query) (env : Env) :
    q.eval (.scope env) = q.eval env := by
  cases q <;> simp only [Query.eval, ArrayRef.read_scope]

end Leaner.Source.Collection
