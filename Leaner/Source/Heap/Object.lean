import Leaner.Source.Heap.Base

/-!
Ordinary and Array objects (ECMA-262 2025 §§10.1 and 10.4.2), including
the integrity operations of §§7.3.15–16. Objects retain creation order.
Object and symbol ids come from the surrounding execution. The caller
checks that accessor ids are callable and performs any user calls, including
conversions for property keys and Array length. Literal objects and arrays
begin with valid prototype ids and no duplicate own keys.

A Boolean returned along with an updated store is the internal method's
success flag. Always keep the returned store, even on failure. In particular
a failed Array length change can delete some elements and lock the length.
-/
namespace Leaner.Source.Heap

def Key.length : Key := .name "length"

private def decimal : Units → Nat → Option Nat
  | [], n => if n < 0xffffffff then some n else none
  | u :: us, n =>
    if n > 0xffffffff / 10 || u < 48 || u > 57 then none
    else decimal us (10 * n + (u.toNat - 48))

/-- Only canonical decimal spellings from 0 through 2^32 − 2. In
particular "-0", "01" and "4294967295" are ordinary string keys. -/
def Key.arrayIndex : Key → Option Nat
  | .sym _ | .str [] => none
  | .str (u :: us) =>
    if u == 48 then if us.isEmpty then some 0 else none
    else decimal (u :: us) 0

/-- ArraySetLength performs two conversions in sequence. An object's
coercion can have effects and can give different results on the two calls.
The second Number must equal the first conversion's Uint32, up to ±0. -/
def checkArrayLength (first second : JS.Number) : Except Fault Nat :=
  let n := first.toUint32
  if second.isInteger && second.truncInt == (n : Int) then .ok n
  else .error .rangeError

def arrayLength (n : JS.Number) : Except Fault Nat := checkArrayLength n n

inductive Property where
  | data (value : Val) (writable enumerable configurable : Bool)
  | accessor (getter setter : Option Nat) (enumerable configurable : Bool)
  deriving DecidableEq, Repr, Inhabited

def Property.enumerable : Property → Bool
  | .data _ _ e _ | .accessor _ _ e _ => e

def Property.configurable : Property → Bool
  | .data _ _ _ c | .accessor _ _ _ c => c

def Property.writable : Property → Bool
  | .data _ w _ _ => w
  | .accessor .. => false

/-- The outer option means a field is present. For a getter or setter,
`some none` explicitly specifies undefined. -/
structure Descriptor where
  value : Option Val := none
  writable : Option Bool := none
  getter : Option (Option Nat) := none
  setter : Option (Option Nat) := none
  enumerable : Option Bool := none
  configurable : Option Bool := none
  deriving DecidableEq, Repr, Inhabited

def Descriptor.isData (d : Descriptor) : Bool := d.value.isSome || d.writable.isSome
def Descriptor.isAccessor (d : Descriptor) : Bool := d.getter.isSome || d.setter.isSome
def Descriptor.valid (d : Descriptor) : Bool := !(d.isData && d.isAccessor)

/-- CreateDataProperty. -/
def Descriptor.data (v : Val) : Descriptor :=
  { value := some v, writable := some true, enumerable := some true, configurable := some true }

def Property.descriptor : Property → Descriptor
  | .data v w e c =>
    { value := some v, writable := some w, enumerable := some e, configurable := some c }
  | .accessor g s e c =>
    { getter := some g, setter := some s, enumerable := some e, configurable := some c }

/-- A change of kind retains only the two common attributes. -/
private def Descriptor.fill (d : Descriptor) (p : Property) : Property :=
  let e := d.enumerable.getD p.enumerable
  let c := d.configurable.getD p.configurable
  match p with
  | .data v w _ _ =>
    if d.isAccessor then .accessor (d.getter.getD none) (d.setter.getD none) e c
    else .data (d.value.getD v) (d.writable.getD w) e c
  | .accessor g s _ _ =>
    if d.isData then .data (d.value.getD .undefined) (d.writable.getD false) e c
    else .accessor (d.getter.getD g) (d.setter.getD s) e c

/-- With configurable false, only writable data properties can change,
and then only their value and writable attributes. Equality of complete
properties uses SameValue, so NaNs match and the two zero signs differ. -/
private def Property.accepts (old new : Property) : Bool :=
  if old.configurable then true
  else match old, new with
    | .data _ true e _, .data _ _ f false => e == f
    | _, _ => old == new

/-- ValidateAndApplyPropertyDescriptor on one slot. Absence of a result
denotes refusal. The caller rejects a mixed descriptor at ToPropertyDescriptor. -/
def Descriptor.apply (d : Descriptor) (extensible : Bool) (current : Option Property) :
    Option Property :=
  if !d.valid then none
  else match current with
    | none => if extensible then some (d.fill (.data .undefined false false false)) else none
    | some old =>
      let next := d.fill old
      if old.accepts next then some next else none

structure Object where
  proto : Option Nat := none
  extensible : Bool := true
  isArray : Bool := false
  properties : List (Key × Property) := []
  deriving DecidableEq, Repr, Inhabited

namespace Object

/-- ArrayCreate after validating the length with `arrayLength`. No holes
are materialized, even at the maximum legal length. -/
def array (proto : Option Nat := none) (length : Nat := 0) : Object :=
  { proto, isArray := true, properties := [(.length, .data (.nat length) true false false)] }

def getOwn (o : Object) (k : Key) : Option Property := o.properties.lookup k

private def insert (k : Key) (p : Property) : List (Key × Property) → List (Key × Property)
  | [] => [(k, p)]
  | (x, v) :: xs =>
    if k == x then (x, p) :: xs else (x, v) :: insert k p xs

private def put (o : Object) (k : Key) (p : Property) : Object :=
  { o with properties := insert k p o.properties }

private def ordinaryDefine (o : Object) (k : Key) (d : Descriptor) : Object × Bool :=
  match d.apply o.extensible (o.getOwn k) with
  | none => (o, false)
  | some p => (o.put k p, true)

def delete (o : Object) (k : Key) : Object × Bool :=
  match o.getOwn k with
  | none => (o, true)
  | some p =>
    if !p.configurable then (o, false)
    else ({ o with properties := o.properties.filter fun e => e.1 != k }, true)

private def lengthInfo (o : Object) : Option (Nat × Bool) :=
  match o.getOwn .length with
  | some (.data (.prim (.number n)) w false false) => some (n.toUint32, w)
  | _ => none

/-- Deleting in descending order stops at the highest non-configurable
index at or above the requested length. Since element deletion performs no
calls, computing that bound first and filtering once has the same effect. -/
def lengthAfterShrink (o : Object) (requested : Nat) : Nat :=
  o.properties.foldl (fun n (k, p) =>
    if p.configurable then n
    else match k.arrayIndex with
      | some i => max n (i + 1)
      | none => n) requested

private def keep (actual : Nat) (k : Key) : Bool :=
  match k.arrayIndex with
  | some i => decide (i < actual)
  | none => true

private def shrink (o : Object) (requested : Nat) (writable : Bool) : Object × Bool :=
  let actual := o.lengthAfterShrink requested
  let retained := o.properties.filter fun e => keep actual e.1
  let o' := { o with properties := retained }
  (o'.put .length (.data (.nat actual) writable false false), actual == requested)

/-- The caller checks both coercions before reading the current length.
A request to make the length read-only also takes effect on partial failure. -/
private def setLength (o : Object) (d : Descriptor) : Object × Bool :=
  match d.value with
  | none => o.ordinaryDefine .length d
  | some (.prim (.number n)) =>
    match arrayLength n, o.lengthInfo with
    | .ok newLen, some (oldLen, w) =>
      let d := { d with value := some (.nat newLen) }
      if newLen ≥ oldLen then o.ordinaryDefine .length d
      else if !w then (o, false)
      else
        let temporary := { d with writable := some true }
        if (temporary.apply o.extensible (o.getOwn .length)).isSome then
          o.shrink newLen (d.writable.getD true)
        else (o, false)
    | _, _ => (o, false)
  | _ => (o, false)

/-- For Array length definitions, pass a checked Number after any conversion
effects. Other keys and ordinary objects use the original descriptor. -/
def define (o : Object) (k : Key) (d : Descriptor) : Object × Bool :=
  if !o.isArray then o.ordinaryDefine k d
  else if k == .length then o.setLength d
  else match k.arrayIndex, o.lengthInfo with
  | none, _ => o.ordinaryDefine k d
  | some _, none => (o, false)
  | some i, some (length, w) =>
    if i < length then o.ordinaryDefine k d
    else if !w then (o, false)
    else
      let (next, ok) := o.ordinaryDefine k d
      if ok then (next.put .length (.data (.nat (i + 1)) true false false), true)
      else (o, false)

/-- Numeric indices come first, followed by the other strings and finally symbols. -/
def rank (k : Key) : Nat :=
  match k with
  | .str _ => k.arrayIndex.getD 0xffffffff
  | .sym _ => 0x100000000

-- Stable radix sort over 33-bit ranks. The cost is linear in the number
-- of stored properties, even for extremely sparse arrays.
private def order : Nat → List (Nat × Key) → List (Nat × Key)
  | 0, xs => xs
  | _+1, [] => []
  | _+1, [x] => [x]
  | n+1, a :: b :: xs =>
    let (lo, hi) := (a :: b :: xs).partition fun x => !x.1.testBit n
    order n lo ++ order n hi

def ownKeys (o : Object) : List Key :=
  (order 33 (o.properties.map fun (k, _) => (rank k, k))).map Prod.snd

private def restrictProperty (frozen : Bool) : Property → Property
  | .data v w e _ => .data v (w && !frozen) e false
  | .accessor g s e _ => .accessor g s e false

/-- Only data properties lose writability. Frozen accessors still call setters. -/
def restrict (o : Object) (frozen : Bool) : Object :=
  { o with
    extensible := false
    properties := o.properties.map fun (k, p) => (k, restrictProperty frozen p) }

def integrity (o : Object) (frozen : Bool) : Bool :=
  !o.extensible && o.properties.all fun (_, p) =>
    !p.configurable && !(frozen && p.writable)

end Object

/-- The caller supplies the original receiver as `this`, even if the
accessor is inherited or the receiver is a primitive. -/
inductive ReadPlan where
  | value (v : Val)
  | getter (id : Nat)
  deriving DecidableEq, Repr, Inhabited

/-- A data write goes through DefineOwnProperty on the receiver. A setter
is called with the original receiver and the assigned value. -/
inductive WritePlan where
  | refused
  | setter (id : Nat)
  | define (target : Nat) (descriptor : Descriptor)
  deriving DecidableEq, Repr, Inhabited

/-! The kernel implements an array through a list. A push onto a long
initial library would repeatedly traverse the entire list. Save the
library length separately and push new objects into a second array. -/

private structure Segments (α : Type) where
  initial : Array α
  boundary : Nat
  valid : initial.size = boundary
  fresh : Array α

private def Segments.flatten (s : Segments α) : Array α := s.initial ++ s.fresh

/-- Two representations are equal exactly when concatenating their
contents yields the same array. Clients cannot observe the split. -/
def HeapArray (α : Type) := Quot (fun a b : Segments α => a.flatten = b.flatten)

namespace HeapArray

variable {α : Type}

/-- Typed arrays coerce automatically. Use this function for literals
whose elements need an expected type, such as `#[{}, {}]`. -/
def ofArray (a : Array α) : HeapArray α := Quot.mk _ ⟨#[], 0, rfl, a⟩

def indexed (a : Array α) (n : Nat) (h : a.size = n) : HeapArray α :=
  Quot.mk _ ⟨a, n, h, #[]⟩

def toArray : HeapArray α → Array α := Quot.lift Segments.flatten (fun _ _ h => h)

theorem ext {a b : HeapArray α} (h : a.toArray = b.toArray) : a = b := by
  revert h
  refine Quot.inductionOn a ?_
  intro x
  refine Quot.inductionOn b ?_
  exact fun y eq => Quot.sound eq

instance : Coe (Array α) (HeapArray α) := ⟨ofArray⟩
instance : Inhabited (HeapArray α) := ⟨ofArray #[]⟩
instance [Repr α] : Repr (HeapArray α) where
  reprPrec a := reprPrec a.toArray
instance [DecidableEq α] : DecidableEq (HeapArray α) := fun a b =>
  decidable_of_iff (a.toArray = b.toArray) ⟨ext, congrArg toArray⟩

@[simp] theorem ofArray_toArray (a : Array α) : (ofArray a).toArray = a := by
  change #[] ++ a = a
  simp

@[simp] theorem indexed_toArray (a : Array α) (n : Nat) (h : a.size = n) :
    (indexed a n h).toArray = a := by
  change a ++ #[] = a
  simp

-- Each optimized operation must agree with its flat-array counterpart.
-- That proof also discharges the quotient's independence obligation.
private def observe {β : Type} (op : Array α → β) (fast : Segments α → β)
    (correct : ∀ s, fast s = op s.flatten) : HeapArray α → β :=
  Quot.lift fast fun a b same =>
    (correct a).trans ((congrArg op same).trans (correct b).symm)

private theorem observe_eq {β : Type} (op : Array α → β) (fast : Segments α → β)
    (correct : ∀ s, fast s = op s.flatten) (a : HeapArray α) :
    observe op fast correct a = op a.toArray :=
  Quot.inductionOn a correct

def size : HeapArray α → Nat :=
  observe Array.size (fun s => s.boundary + s.fresh.size) (by
    intro s; simp [Segments.flatten, s.valid])

@[simp] theorem size_toArray (a : HeapArray α) : a.toArray.size = a.size := by
  unfold size
  rw [observe_eq]

private def read (a : HeapArray α) (i : Nat) : Option α :=
  observe (fun xs => xs[i]?)
    (fun s => if i < s.boundary then s.initial[i]? else s.fresh[i - s.boundary]?)
    (by intro s; simp only [Segments.flatten, Array.getElem?_append, s.valid]) a

private theorem read_eq (a : HeapArray α) (i : Nat) : a.read i = a.toArray[i]? := by
  unfold read
  rw [observe_eq]

instance : GetElem? (HeapArray α) Nat α (fun a i => i < a.size) where
  getElem a i h := (a.read i).get (by simp [read_eq, h])
  getElem? := read

@[simp] theorem getElem?_eq (a : HeapArray α) (i : Nat) : a[i]? = a.toArray[i]? :=
  read_eq a i

instance : LawfulGetElem (HeapArray α) Nat α (fun a i => i < a.size) where
  getElem?_def a i _ := by
    change a.read i = if h : i < a.size then some ((a.read i).get _) else none
    split
    · simp
    · rw [read_eq]; simp; omega

private def modify (op : Array α → Array α) (fast : Segments α → Segments α)
    (correct : ∀ s, (fast s).flatten = op s.flatten) : HeapArray α → HeapArray α :=
  Quot.lift (fun s => Quot.mk _ (fast s)) fun a b same =>
    Quot.sound ((correct a).trans ((congrArg op same).trans (correct b).symm))

private theorem modify_eq (op : Array α → Array α) (fast : Segments α → Segments α)
    (correct : ∀ s, (fast s).flatten = op s.flatten) (a : HeapArray α) :
    (modify op fast correct a).toArray = op a.toArray :=
  Quot.inductionOn a correct

def push (a : HeapArray α) (x : α) : HeapArray α :=
  modify (·.push x) (fun s => { s with fresh := s.fresh.push x })
    (fun _ => Array.append_push) a

def setIfInBounds (a : HeapArray α) (i : Nat) (x : α) : HeapArray α :=
  modify (·.setIfInBounds i x) (fun s =>
    if i < s.boundary then
      { s with initial := s.initial.setIfInBounds i x, valid := Array.size_setIfInBounds.trans s.valid }
    else { s with fresh := s.fresh.setIfInBounds (i - s.boundary) x })
    (by
      intro s
      simp only [Segments.flatten, Array.setIfInBounds_append, s.valid]
      split <;> rfl) a

@[simp] theorem push_toArray (a : HeapArray α) (x : α) :
    (a.push x).toArray = a.toArray.push x := by
  unfold push
  rw [modify_eq]

@[simp] theorem set_toArray (a : HeapArray α) (i : Nat) (x : α) :
    (a.setIfInBounds i x).toArray = a.toArray.setIfInBounds i x := by
  unfold setIfInBounds
  rw [modify_eq]

@[simp] theorem size_push (a : HeapArray α) (x : α) : (a.push x).size = a.size + 1 := by
  rw [← size_toArray, push_toArray, Array.size_push, size_toArray]

theorem getElem?_push_size (a : HeapArray α) (x : α) : (a.push x)[a.size]? = some x := by
  rw [getElem?_eq, push_toArray, ← size_toArray a, Array.getElem?_push_size]

theorem lt_of_present {a : HeapArray α} {i : Nat} {v : α} (h : a[i]? = some v) :
    i < a.size := by
  rw [getElem?_eq] at h
  simpa using (Array.getElem?_eq_some_iff.mp h).choose

end HeapArray

structure Store where
  objects : HeapArray Object := HeapArray.ofArray #[]
  deriving DecidableEq, Repr, Inhabited

namespace Store

def alloc (s : Store) (o : Object) : Store × Nat :=
  (⟨s.objects.push o⟩, s.objects.size)

def get? (s : Store) (id : Nat) : Option Object := s.objects[id]?

def getPrototype (s : Store) (id : Nat) : Option Nat := (s.get? id).bind Object.proto

def isArray (s : Store) (id : Nat) : Bool := (s.get? id).any Object.isArray

def isExtensible (s : Store) (id : Nat) : Bool := (s.get? id).any Object.extensible

def getOwn (s : Store) (id : Nat) (k : Key) : Option Property :=
  (s.get? id).bind fun o => o.getOwn k

def hasOwn (s : Store) (id : Nat) (k : Key) : Bool := (s.getOwn id k).isSome

def ownKeys (s : Store) (id : Nat) : List Key :=
  ((s.get? id).map Object.ownKeys).getD []

-- A valid acyclic prototype chain can visit at most s.objects.size objects.
private def lookupFrom (s : Store) (k : Key) : Nat → Option Nat → Option Property
  | 0, _ | _, none => none
  | n+1, some id =>
    match s.getOwn id k with
    | some p => some p
    | none => lookupFrom s k n (s.getPrototype id)

def lookup (s : Store) (id : Nat) (k : Key) : Option Property :=
  s.lookupFrom k s.objects.size (some id)

def has (s : Store) (id : Nat) (k : Key) : Bool := (s.lookup id k).isSome

def get (s : Store) (id : Nat) (k : Key) : ReadPlan :=
  match s.lookup id k with
  | some (.data v ..) => .value v
  | some (.accessor (some getter) ..) => .getter getter
  | _ => .value .undefined

/-- OrdinarySetWithOwnDescriptor. An accessor on the receiver cannot be
overwritten by an inherited data write with a separate lookup target. -/
def set (s : Store) (id : Nat) (k : Key) (value receiver : Val) : WritePlan :=
  match s.lookup id k with
  | some (.accessor _ (some setter) ..) => .setter setter
  | some (.accessor _ none ..) | some (.data _ false ..) => .refused
  | some (.data _ true ..) | none =>
    match receiver with
    | .obj target =>
      match s.getOwn target k with
      | some (.data _ true ..) => .define target { value := some value }
      | some _ => .refused
      | none => .define target (.data value)
    | _ => .refused

private def edit (s : Store) (id : Nat) (f : Object → Object × Bool) : Store × Bool :=
  match s.get? id with
  | none => (s, false)
  | some o =>
    let (next, ok) := f o
    (⟨s.objects.setIfInBounds id next⟩, ok)

def define (s : Store) (id : Nat) (k : Key) (d : Descriptor) : Store × Bool :=
  s.edit id fun o => o.define k d

def delete (s : Store) (id : Nat) (k : Key) : Store × Bool :=
  s.edit id fun o => o.delete k

private def chainContains (s : Store) (target : Nat) : Nat → Option Nat → Bool
  | 0, _ | _, none => false
  | n+1, some id => id == target || chainContains s target n (s.getPrototype id)

/-- Does the prototype chain of id, starting at its parent, contain proto? -/
def hasPrototype (s : Store) (id proto : Nat) : Bool :=
  s.chainContains proto s.objects.size (s.getPrototype id)

def setPrototype (s : Store) (id : Nat) (proto : Option Nat) : Store × Bool :=
  s.edit id fun o =>
    if o.proto == proto then (o, true)
    else if !o.extensible || proto.any (fun p => (s.get? p).isNone) ||
        s.chainContains id s.objects.size proto then (o, false)
    else ({ o with proto }, true)

def preventExtensions (s : Store) (id : Nat) : Store × Bool :=
  s.edit id fun o => ({ o with extensible := false }, true)

def «seal» (s : Store) (id : Nat) : Store × Bool := s.edit id fun o => (o.restrict false, true)
def freeze (s : Store) (id : Nat) : Store × Bool := s.edit id fun o => (o.restrict true, true)

def isSealed (s : Store) (id : Nat) : Bool := (s.get? id).any fun o => o.integrity false
def isFrozen (s : Store) (id : Nat) : Bool := (s.get? id).any fun o => o.integrity true

end Store

/-! Basic laws for proofs about executions. -/

theorem checkArrayLength_ok (x y : JS.Number) (n : Nat) :
    checkArrayLength x y = .ok n ↔
      n = x.toUint32 ∧ y.isInteger = true ∧ y.truncInt = (n : Int) := by
  simp only [checkArrayLength]
  split
  · rename_i h
    simp at h
    rw [Except.ok.injEq, eq_comm]
    exact ⟨fun eq => ⟨eq, h.1, eq.symm ▸ h.2⟩, And.left⟩
  · rename_i h
    simp at h
    simp only [Except.error.injEq, reduceCtorEq, false_iff]
    rintro ⟨rfl, yes, eq⟩
    exact h yes eq

theorem arrayLength_bound {x : JS.Number} {n : Nat} (h : arrayLength x = .ok n) :
    n < 2^32 := by
  rw [((checkArrayLength_ok x x n).mp h).1]
  exact x.toUint32_lt

private theorem decimal_bound (xs : Units) (acc n : Nat) (h : decimal xs acc = some n) :
    n < 0xffffffff := by
  induction xs generalizing acc with
  | nil =>
    simp [decimal] at h
    omega
  | cons x xs ih =>
    rw [decimal] at h
    split at h
    · contradiction
    · exact ih _ h

theorem Key.arrayIndex_bound {k : Key} {n : Nat} (h : k.arrayIndex = some n) :
    n < 0xffffffff := by
  match k with
  | .sym _ | .str [] => contradiction
  | .str (u :: us) =>
    rw [Key.arrayIndex] at h
    split at h
    · split at h <;> simp_all <;> omega
    · exact decimal_bound _ _ _ h

@[simp] theorem Descriptor.empty (extensible : Bool) (p : Property) :
    Descriptor.apply {} extensible (some p) = some p := by
  cases p with
  | data v w e c =>
    cases w <;> cases c <;>
      simp [Descriptor.apply, valid, isAccessor, isData, fill, Property.accepts,
        Property.configurable, Property.enumerable]
  | accessor g s e c =>
    cases c <;> simp [Descriptor.apply, valid, isAccessor, isData, fill,
      Property.accepts, Property.configurable, Property.enumerable]

@[simp] theorem Descriptor.nonextensible (d : Descriptor) : d.apply false none = none := by
  simp [Descriptor.apply]

/-- A non-configurable accessor or non-writable data property is immutable. -/
theorem Descriptor.locked {d : Descriptor} {extensible : Bool} {p q : Property}
    (fixed : p.configurable = false) (readonly : p.writable = false)
    (success : d.apply extensible (some p) = some q) : q = p := by
  have test : p.accepts q = true := by
    unfold Descriptor.apply at success
    split at success
    · contradiction
    · simp only at success
      split at success
      next ok => rw [← Option.some.inj success]; exact ok
      next => contradiction
  cases p with
  | data v w e c =>
    simp only [Property.configurable, Property.writable] at fixed readonly
    subst w c
    exact (eq_of_beq test).symm
  | accessor g s e c =>
    simp only [Property.configurable] at fixed
    subst c
    exact (eq_of_beq test).symm

namespace Object

private theorem lookup_insert (xs : List (Key × Property)) (k q : Key) (p : Property) :
    (insert k p xs).lookup q = if k = q then some p else xs.lookup q := by
  induction xs with
  | nil =>
    by_cases h : k = q
    · simp [insert, List.lookup, h]
    · simp [insert, List.lookup, h, beq_eq_false_iff_ne.mpr (Ne.symm h)]
  | cons e xs ih =>
    obtain ⟨x, v⟩ := e
    by_cases h : k = x
    · subst x
      by_cases g : q = k
      · subst q
        simp [insert, List.lookup]
      · simp [insert, List.lookup, beq_eq_false_iff_ne.mpr g, Ne.symm g]
    · by_cases g : q = x
      · subst q
        simp [insert, List.lookup, h]
      · simp [insert, List.lookup, h, beq_eq_false_iff_ne.mpr g, ih]

/-- Ordinary writes leave every other descriptor untouched. -/
theorem define_ordinary {o : Object} (h : o.isArray = false) (k q : Key) (d : Descriptor) :
    (o.define k d).1.getOwn q =
      if k = q then (d.apply o.extensible (o.getOwn k)).or (o.getOwn k)
      else o.getOwn q := by
  simp only [define, h, Bool.not_false, ↓reduceIte, ordinaryDefine]
  cases hd : d.apply o.extensible (o.getOwn k) with
  | none => by_cases eq : k = q <;> simp [eq]
  | some p => simp [put, getOwn, lookup_insert]

theorem delete_fixed {o : Object} {k : Key} {p : Property}
    (hit : o.getOwn k = some p) (fixed : p.configurable = false) :
    o.delete k = (o, false) := by simp [delete, hit, fixed]

theorem delete_success {o : Object} {k : Key} (ok : (o.delete k).2 = true) :
    (o.delete k).1.getOwn k = none := by
  unfold delete at *
  cases h : o.getOwn k with
  | none => exact h
  | some p =>
    rw [h] at ok
    cases e : p.configurable with
    | false => simp [e] at ok
    | true =>
      simp only [e, Bool.not_true, Bool.false_eq_true, ↓reduceIte, getOwn]
      apply List.lookup_eq_none_iff.mpr
      intro x hx
      exact bne_iff_ne.mpr (Ne.symm (bne_iff_ne.mp (List.mem_filter.mp hx).2))

private theorem order_perm (n : Nat) (xs : List (Nat × Key)) : (order n xs).Perm xs := by
  induction n generalizing xs with
  | zero => simp [order]
  | succ n ih =>
    match xs with
    | [] | [_] => simp [order]
    | a :: b :: ys =>
      rw [order, List.partition_eq_filter_filter]
      exact ((ih _).append (ih _)).trans (List.filter_append_perm _ _)

/-- Enumeration includes every own key exactly as often as in storage. -/
theorem ownKeys_perm (o : Object) : o.ownKeys.Perm (o.properties.map Prod.fst) := by
  unfold ownKeys
  apply (List.Perm.map _ (order_perm _ _)).trans
  simp [List.map_map, Function.comp_def]

private theorem order_stable (n r : Nat) (xs : List (Nat × Key)) :
    (order n xs).filter (fun x => x.1 == r) = xs.filter (fun x => x.1 == r) := by
  induction n generalizing xs with
  | zero => rfl
  | succ n ih =>
    match xs with
    | [] | [_] => rfl
    | a :: b :: ys =>
      rw [order, List.partition_eq_filter_filter, List.filter_append, ih, ih,
        List.filter_filter, List.filter_filter]
      generalize a :: b :: ys = zs
      have select (p : Nat → Bool) :
          zs.filter (fun x => x.1 == r && p x.1) =
            (zs.filter (fun x => x.1 == r)).filter (fun _ => p r) := by
        rw [List.filter_filter]
        apply List.filter_congr
        intro x _
        by_cases h : x.1 = r
        · simp [h]
        · simp [beq_eq_false_iff_ne.mpr h]
      simp only [Function.comp_def, Bool.not_not]
      rw [select (fun x => !x.testBit n), select (fun x => x.testBit n)]
      cases r.testBit n <;> simp

private theorem bit_mod (n x : Nat) :
    x % 2^(n+1) = x % 2^n + if x.testBit n then 2^n else 0 := by
  rw [Nat.pow_succ, Nat.mod_mul, Nat.testBit_to_div_mod]
  rcases Nat.mod_two_eq_zero_or_one (x / 2^n) with h | h <;> simp [h]

private theorem order_sorted (n : Nat) (xs : List (Nat × Key)) :
    (order n xs).Pairwise (fun a b => a.1 % 2^n ≤ b.1 % 2^n) := by
  induction n generalizing xs with
  | zero =>
    simp only [order, Nat.pow_zero, Nat.mod_one]
    induction xs <;> simp_all
  | succ n ih =>
    match xs with
    | [] | [_] => simp [order]
    | a :: b :: ys =>
      let lo := (a :: b :: ys).filter fun x => !x.1.testBit n
      let hi := (a :: b :: ys).filter fun x => !!x.1.testBit n
      have low (x) (mem : x ∈ order n lo) : x.1.testBit n = false := by
        simpa using (List.mem_filter.mp ((order_perm n lo).mem_iff.mp mem)).2
      have high (x) (mem : x ∈ order n hi) : x.1.testBit n = true := by
        simpa using (List.mem_filter.mp ((order_perm n hi).mem_iff.mp mem)).2
      rw [order, List.partition_eq_filter_filter]
      apply List.pairwise_append.mpr
      refine ⟨(ih lo).imp_of_mem ?_, (ih hi).imp_of_mem ?_, ?_⟩
      · intro x y hx hy le
        rw [bit_mod, bit_mod, low x hx, low y hy]
        exact Nat.add_le_add_right le _
      · intro x y hx hy le
        rw [bit_mod, bit_mod, high x hx, high y hy]
        exact Nat.add_le_add_right le _
      · intro x hx y hy
        rw [bit_mod, bit_mod, low x hx, high y hy]
        have lt := Nat.mod_lt x.1 (Nat.two_pow_pos n)
        simp only [Bool.false_eq_true, ↓reduceIte]
        omega

private theorem rank_bound (k : Key) : rank k < 2^33 := by
  cases k with
  | sym _ => change 0x100000000 < 2^33; decide
  | str u =>
    unfold rank
    cases h : (Key.str u).arrayIndex with
    | none => change 0xffffffff < 2^33; decide
    | some i =>
      have bound := Key.arrayIndex_bound h
      simp only [Option.getD_some]
      omega

theorem ownKeys_sorted (o : Object) : o.ownKeys.Pairwise (fun k q => rank k ≤ rank q) := by
  unfold ownKeys
  rw [List.pairwise_map]
  apply (order_sorted _ _).imp_of_mem
  intro x y hx hy le
  obtain ⟨⟨k, p⟩, _, rfl⟩ := List.mem_map.mp ((order_perm _ _).mem_iff.mp hx)
  obtain ⟨⟨q, v⟩, _, rfl⟩ := List.mem_map.mp ((order_perm _ _).mem_iff.mp hy)
  simpa only [Nat.mod_eq_of_lt (rank_bound k), Nat.mod_eq_of_lt (rank_bound q)] using le

/-- All non-index string keys and all symbol keys preserve their relative order. -/
theorem ownKeys_stable (o : Object) (r : Nat) :
    o.ownKeys.filter (fun k => rank k == r) =
      (o.properties.map Prod.fst).filter (fun k => rank k == r) := by
  unfold ownKeys
  rw [List.filter_map]
  let xs := o.properties.map fun (k, _) => (rank k, k)
  have same : (order 33 xs).filter (fun x => rank x.2 == r) =
      (order 33 xs).filter (fun x => x.1 == r) := by
    apply List.filter_congr
    intro x hx
    obtain ⟨⟨k, p⟩, _, rfl⟩ := List.mem_map.mp ((order_perm _ _).mem_iff.mp hx)
    rfl
  rw [show ((fun k => rank k == r) ∘ Prod.snd) = (fun x : Nat × Key => rank x.2 == r) by rfl]
  rw [same, order_stable]
  simp [xs, List.filter_map, List.map_map, Function.comp_def]

@[simp] theorem ownKeys_restrict (o : Object) (frozen : Bool) :
    (o.restrict frozen).ownKeys = o.ownKeys := by
  simp [restrict, ownKeys, List.map_map, Function.comp_def]

@[simp] theorem integrity_restrict (o : Object) (frozen : Bool) :
    (o.restrict frozen).integrity frozen = true := by
  simp only [restrict, integrity, Bool.not_false, Bool.true_and, List.all_eq_true]
  intro x h
  obtain ⟨⟨k, p⟩, _, rfl⟩ := List.mem_map.mp h
  cases frozen <;> cases p <;>
    simp [restrictProperty, Property.configurable, Property.writable]

@[simp] theorem restrict_idempotent (o : Object) (frozen : Bool) :
    (o.restrict frozen).restrict frozen = o.restrict frozen := by
  simp only [restrict, List.map_map]
  congr 1
  apply List.map_congr_left
  rintro ⟨k, p⟩ _
  cases frozen <;> cases p <;> simp [Function.comp, restrictProperty]

/-- The resulting length is the least length at least the request that
still covers every non-configurable array index. -/
theorem lengthAfterShrink_le (o : Object) (requested bound : Nat) :
    o.lengthAfterShrink requested ≤ bound ↔ requested ≤ bound ∧
      ∀ e ∈ o.properties, e.2.configurable = false →
        ∀ i, e.1.arrayIndex = some i → i < bound := by
  unfold lengthAfterShrink
  generalize o.properties = xs
  induction xs generalizing requested with
  | nil => simp
  | cons e xs ih =>
    obtain ⟨k, p⟩ := e
    rw [List.foldl_cons, ih]
    cases c : p.configurable <;> cases h : k.arrayIndex <;>
      simp [c, h, Nat.max_le, and_assoc]
    intros
    omega

private theorem lookup_keep (xs : List (Key × Property)) (n : Nat) (q : Key) :
    (xs.filter (fun e => keep n e.1)).lookup q =
      if keep n q then xs.lookup q else none := by
  induction xs with
  | nil => simp [List.lookup]
  | cons e xs ih =>
    obtain ⟨k, p⟩ := e
    by_cases h : q = k
    · subst q
      cases eq : keep n k <;> simp [eq, List.lookup, ih]
    · cases eq : keep n k <;>
        simp [eq, List.lookup, ih, beq_eq_false_iff_ne.mpr h]

/-- The exact observable effect of a checked shrink on a writable array.
The returned flag can be false even after deletion of higher indices.
Setting writable to false takes effect in either case. -/
theorem define_shrink {o : Object} {old new : JS.Number} {n : Nat}
    (array : o.isArray = true)
    (current : o.getOwn .length = some (.data (.prim (.number old)) true false false))
    (checked : arrayLength new = .ok n) (lower : n < old.toUint32)
    (w : Option Bool) (q : Key) :
    let result := o.define .length { value := some (.prim (.number new)), writable := w }
    let actual := o.lengthAfterShrink n
    result.2 = (actual == n) ∧ result.1.getOwn q =
      if Key.length = q then some (.data (.nat actual) (w.getD true) false false)
      else if q.arrayIndex.any (fun i => decide (i ≥ actual)) then none else o.getOwn q := by
  have reduce : o.define .length { value := some (.prim (.number new)), writable := w } =
      o.shrink n (w.getD true) := by
    simp [define, array, setLength, checked, lengthInfo, current, Nat.not_le.mpr lower,
      Descriptor.apply, Descriptor.valid, Descriptor.isAccessor, Descriptor.isData,
      Descriptor.fill, Property.configurable, Property.enumerable, Property.accepts]
  simp only [reduce, shrink, getOwn, put, lookup_insert, lookup_keep, true_and]
  cases h : q.arrayIndex with
  | none => simp [keep, h]
  | some i =>
    by_cases lt : i < o.lengthAfterShrink n
    · simp [keep, h, lt, Nat.not_le.mpr lt]
    · simp [keep, h, lt, Nat.le_of_not_lt lt]

end Object

namespace Store

@[simp] theorem get_alloc (s : Store) (o : Object) :
    (s.alloc o).1.get? (s.alloc o).2 = some o := by
  exact HeapArray.getElem?_push_size s.objects o

theorem alloc_preserves {s : Store} {id : Nat} {old : Object}
    (present : s.get? id = some old) (o : Object) : (s.alloc o).1.get? id = some old := by
  have h := HeapArray.lt_of_present (a := s.objects) present
  simp [get?, alloc, Array.getElem?_push, Nat.ne_of_lt h]
  simpa [get?] using present

private theorem edit_here {s : Store} {id : Nat} {o : Object}
    (present : s.get? id = some o) (f : Object → Object × Bool) :
    (s.edit id f).1.get? id = some (f o).1 := by
  have h := HeapArray.lt_of_present (a := s.objects) present
  rw [edit, present]
  simp [get?, Array.getElem?_setIfInBounds, h]

private theorem edit_other {s : Store} {id other : Nat} (different : id ≠ other)
    (f : Object → Object × Bool) : (s.edit id f).1.get? other = s.get? other := by
  unfold edit
  cases h : s.get? id <;> simp [get?, Array.getElem?_setIfInBounds, different]

/-- Preserve the post-state of DefineOwnProperty independently of success. -/
theorem define_here {s : Store} {id : Nat} {o : Object} (present : s.get? id = some o)
    (k : Key) (d : Descriptor) :
    (s.define id k d).1.get? id = some (o.define k d).1 :=
  edit_here present (fun obj => obj.define k d)

theorem define_other (s : Store) {id other : Nat} (different : id ≠ other)
    (k : Key) (d : Descriptor) :
    (s.define id k d).1.get? other = s.get? other :=
  edit_other different _

theorem delete_other (s : Store) {id other : Nat} (different : id ≠ other) (k : Key) :
    (s.delete id k).1.get? other = s.get? other :=
  edit_other different _

theorem freeze_frozen {s : Store} {id : Nat} {o : Object} (present : s.get? id = some o) :
    (s.freeze id).1.isFrozen id = true := by
  rw [isFrozen, freeze, edit_here present]
  simp

theorem seal_sealed {s : Store} {id : Nat} {o : Object} (present : s.get? id = some o) :
    (s.seal id).1.isSealed id = true := by
  rw [isSealed, «seal», edit_here present]
  simp

theorem lookup_own {s : Store} {id : Nat} {k : Key} {p : Property}
    (present : s.getOwn id k = some p) : s.lookup id k = some p := by
  unfold lookup
  cases h : s.objects.size with
  | zero =>
    have missing : s.get? id = none := by simp [get?, h]
    simp [getOwn, missing] at present
  | succ _ => simp [lookupFrom, present]

theorem read_data {s : Store} {id : Nat} {k : Key} {v : Val} {w e c : Bool}
    (present : s.getOwn id k = some (.data v w e c)) : s.get id k = .value v := by
  rw [get, lookup_own present]

/-- Even an inherited setter is dispatched before inspecting the receiver. -/
theorem write_accessor {s : Store} {id : Nat} {k : Key} {g : Option Nat} {fn : Nat} {e c : Bool}
    (found : s.lookup id k = some (.accessor g (some fn) e c)) (v receiver : Val) :
    s.set id k v receiver = .setter fn := by
  cases receiver <;> simp [set, found]

theorem write_data {s : Store} {id : Nat} {k : Key} {old : Val} {e c : Bool}
    (present : s.getOwn id k = some (.data old true e c)) (v : Val) :
    s.set id k v (.obj id) = .define id { value := some v } := by
  simp [set, lookup_own present, present]

end Store

/-! Concrete boundary cases checked by the kernel. -/

example : arrayLength .negZero = .ok 0 := rfl
example : arrayLength (.ofNat 0x100000000) = .error .rangeError := rfl
example : checkArrayLength (.ofNat 0x100000002) (.ofNat 2) = .ok 2 := rfl
example : checkArrayLength (.ofNat 1) (.ofNat 2) = .error .rangeError := rfl

example : (Key.name "4294967294").arrayIndex = some 0xfffffffe := by decide +kernel
example : (Key.name "4294967295").arrayIndex = none := by decide +kernel
example : (Key.name "-0").arrayIndex = none := by decide +kernel
example : (Key.name "01").arrayIndex = none := by decide +kernel

example : Descriptor.apply { value := some (.prim (.number .negZero)) } true
    (some (.data (.prim (.number .zero)) false true false)) = none := by decide +kernel
example : Descriptor.apply { setter := some none } true
    (some (.accessor (some 1) (some 2) false true)) =
    some (.accessor (some 1) none false true) := by decide +kernel
example : Descriptor.apply { getter := some (some 1) } true
    (some (.data .null true true true)) = some (.accessor (some 1) none true true) :=
  by decide +kernel

private def sample : Store :=
  { objects := HeapArray.ofArray #[{ properties := [(.name "x", .data .null true false false),
                    (.name "y", .accessor (some 2) (some 3) false false)] },
                 { proto := some 0 }, {}, {}] }

example : sample.get 1 (.name "y") = .getter 2 := by decide +kernel
example : sample.set 1 (.name "y") .null .undefined = .setter 3 := by decide +kernel
example : sample.set 1 (.name "x") .undefined (.obj 1) =
    .define 1 (.data .undefined) := by decide +kernel
example : (sample.setPrototype 0 (some 1)).2 = false := by decide +kernel
example : ((sample.freeze 1).1.setPrototype 1 (some 0)).2 = true := by decide +kernel

-- A maximum-index write creates only one sparse element. Shrinking past
-- a non-configurable element removes higher indices and applies the lock.
private def sparse : Store :=
  let s := (({} : Store).alloc (Object.array none)).1
  let s := (s.define 0 (.name "3") { value := some .null }).1
  let s := (s.define 0 (.name "4294967294") (.data .null)).1
  (s.define 0 (.name "4294967295") (.data .null)).1

private def shortened : Store × Bool :=
  sparse.define 0 .length { value := some (.nat 1), writable := some false }

example : sparse.get 0 .length = .value (.nat 0xffffffff) := by decide +kernel
example : shortened.2 = false := by decide +kernel
example : shortened.1.getOwn 0 .length = some (.data (.nat 4) false false false) :=
  by decide +kernel
example : shortened.1.ownKeys 0 = [.name "3", .length, .name "4294967295"] :=
  by decide +kernel

-- Even an empty, non-extensible array still has a writable length.
-- TestIntegrityLevel must inspect that own property (§7.3.16).
private def stopped : Store := ((Store.mk #[Object.array none]).preventExtensions 0).1
example : stopped.isSealed 0 = true ∧ stopped.isFrozen 0 = false := by decide +kernel
example : (stopped.define 0 .length { value := some (.nat 3) }).2 = true :=
  by decide +kernel
example : ((stopped.freeze 0).1.define 0 .length { value := some (.nat 3) }).2 = false :=
  by decide +kernel

end Leaner.Source.Heap
