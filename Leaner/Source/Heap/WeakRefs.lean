import Leaner.Source.Heap.Maps

/-!
WeakRef and FinalizationRegistry, ECMA-262 2025 §§9.9–9.13 and 26.
This single-realm model takes no optional collection steps (§9.9.3),
as for WeakMap and WeakSet. Every target remains available even across
jobs, so keeping a target alive within a job needs no extra bookkeeping.
No cell becomes eligible for a cleanup job. A caller cannot request
collection of an arbitrary identity that could still be observed.
-/
namespace Leaner.Source.Heap.WeakRefs

def setup : Realm.Setup Unit := do
  let weak ← Realm.constructor "WeakRef" 1
  -- Include the normative-optional property with its §26.1.3.1
  -- descriptor. In the 2025 edition it is non-writable.
  Realm.value (← Realm.ref "WeakRef.prototype") "constructor" (.obj weak) false
  Realm.methods "WeakRef.prototype" [("deref", 0)]
  Realm.tag "WeakRef.prototype" "WeakRef"
  discard <| Realm.constructor "FinalizationRegistry" 1
  Realm.methods "FinalizationRegistry.prototype" [("register", 2), ("unregister", 1)]
  Realm.tag "FinalizationRegistry.prototype" "FinalizationRegistry"

def handles (name : String) : Bool :=
  name == "WeakRef" || "WeakRef.".toList.isPrefixOf name.toList ||
  name == "FinalizationRegistry" || "FinalizationRegistry.".toList.isPrefixOf name.toList

-- Check the argument before the observable Get(newTarget, "prototype").
private def weakRef (target : Val) (newTarget : Option Val) : Eval Val := do
  let some ctor := newTarget | fault .typeError
  ensure (Maps.weakKey (← world) target)
  return .obj (← makeFrom ctor "WeakRef" (some (.weakRef target)))

private def registry (callback : Val) (newTarget : Option Val) : Eval Val := do
  let some ctor := newTarget | fault .typeError
  let fn ← requireCallable callback
  return .obj (← makeFrom ctor "FinalizationRegistry" (some (.finalizationRegistry fn [])))

private def deref (receiver : Val) : Eval Val := do
  let id ← requireObject receiver
  let some (.weakRef target) ← getSlot id | fault .typeError
  return target

private def register (receiver target heldValue token : Val) : Eval Val := do
  let id ← requireObject receiver
  let w ← world
  let some (.finalizationRegistry fn cells) := w.slot id | fault .typeError
  ensure (Maps.weakKey w target)
  ensure (!target.sameValue heldValue)
  let key := if token == .undefined then none else some token
  if let some v := key then ensure (Maps.weakKey w v)
  -- Store registrations newest first. Removing a token preserves the
  -- relative order of all other cells, including duplicate registrations.
  putSlot id (.finalizationRegistry fn (⟨target, heldValue, key⟩ :: cells))
  return .undefined

def Registration.matchesToken (cell : Registration) (token : Val) : Bool :=
  cell.token.any (·.sameValue token)

def removeToken (cells : List Registration) (token : Val) : List Registration :=
  cells.filter fun cell => !cell.matchesToken token

private def unregister (receiver token : Val) : Eval Val := do
  let id ← requireObject receiver
  let w ← world
  let some (.finalizationRegistry fn cells) := w.slot id | fault .typeError
  ensure (Maps.weakKey w token)
  if !(cells.any (·.matchesToken token)) then return .bool false
  putSlot id (.finalizationRegistry fn (removeToken cells token))
  return .bool true

def run : Native := fun name receiver args newTarget =>
  match name with
  | "WeakRef" => weakRef (arg args) newTarget
  | "FinalizationRegistry" => registry (arg args) newTarget
  | _ =>
    if newTarget.isSome then fault .typeError
    else match name with
    | "WeakRef.prototype.deref" => deref receiver
    | "FinalizationRegistry.prototype.register" =>
      register receiver (arg args) (arg args 1) (arg args 2)
    | "FinalizationRegistry.prototype.unregister" => unregister receiver (arg args)
    | _ => block ("unknown weak reference intrinsic " ++ name)

@[simp] theorem Registration.matchesToken_iff (cell : Registration) (token : Val) :
    cell.matchesToken token = true ↔ cell.token = some token := by
  cases cell with
  | mk _ _ key => cases key <;> simp [matchesToken, Val.sameValue]

theorem mem_removeToken (cell : Registration) (cells : List Registration) (token : Val) :
    cell ∈ removeToken cells token ↔ cell ∈ cells ∧ cell.token ≠ some token := by
  simp [removeToken, ← Bool.not_eq_true]

theorem removeToken_complete (cells : List Registration) (token : Val) :
    (removeToken cells token).any (·.matchesToken token) = false := by
  rw [List.any_eq_false]
  intro cell h
  rw [Registration.matchesToken_iff]
  exact ((mem_removeToken cell cells token).mp h).2

theorem deref_target {id : Nat} {target : Val} {c : Context}
    (h : c.world.slot id = some (.weakRef target)) (args : List Val) :
    run "WeakRef.prototype.deref" (.obj id) args none c = .ok target c := by
  change deref (.obj id) c = _
  simp only [deref, requireObject, getSlot, world, Bind.bind, instMonadEval, Progress.bind, h]

theorem deref_rejects_proxy {id : Nat} {refs : Option (Nat × Nat)} {a b : Bool} {c : Context}
    (h : c.world.slot id = some (.proxy refs a b)) :
    run "WeakRef.prototype.deref" (.obj id) [] none c = .error (.fault .typeError) c := by
  change deref (.obj id) c = _
  simp only [deref, requireObject, getSlot, world, Bind.bind, instMonadEval, Progress.bind, h]
  rfl

theorem weakRef_rejects {target : Val} {c : Context}
    (bad : Maps.weakKey c.world target = false) (ctor : Val) :
    run "WeakRef" .undefined [target] (some ctor) c = .error (.fault .typeError) c := by
  change weakRef target (some ctor) c = _
  simp only [weakRef, world, Bind.bind, instMonadEval, Progress.bind, bad]
  rfl

theorem registry_rejects {callback : Val} {c : Context}
    (bad : c.world.hasCall callback = false) (ctor : Val) :
    run "FinalizationRegistry" .undefined [callback] (some ctor) c =
      .error (.fault .typeError) c := by
  change registry callback (some ctor) c = _
  cases callback <;>
    simp only [registry, requireCallable, callable, world, Bind.bind, instMonadEval,
      Progress.bind, bad] <;> rfl

/-- Prototype lookup can itself run arbitrary code. Preserve the state
returned by that lookup on both normal and abrupt completion. -/
theorem weakRef_prototype (ctor : Nat) {target : Val} {c : Context}
    (valid : Maps.weakKey c.world target = true) :
    ∃ k, run "WeakRef" .undefined [target] (some (.obj ctor)) c =
        .suspend (.get ctor (.name "prototype") (.obj ctor)) c k ∧
      (∀ e d, k (.error e) d = .error e d) ∧
      ∀ proto d, k (.ok (.value (.obj proto))) d =
        .ok (.obj d.world.store.objects.size)
          { d with world := (d.world.alloc { proto := some proto } (some (.weakRef target))).1 } := by
  change ∃ k, weakRef target (some (.obj ctor)) c = _ ∧ _
  simp only [weakRef, world, Bind.bind, instMonadEval, Progress.bind, valid]
  exact ⟨_, rfl, fun _ _ => rfl, fun _ _ => rfl⟩

theorem register_same {id fn : Nat} {cells : List Registration} {c : Context}
    (h : c.world.slot id = some (.finalizationRegistry fn cells)) (target token : Val) :
    run "FinalizationRegistry.prototype.register" (.obj id) [target, target, token] none c =
      .error (.fault .typeError) c := by
  change register (.obj id) target target token c = _
  simp only [register, requireObject, world, Bind.bind, instMonadEval, Progress.bind, h]
  cases Maps.weakKey c.world target <;> simp [Val.sameValue] <;> rfl

theorem register_without_token {id fn : Nat} {cells : List Registration} {c : Context}
    (h : c.world.slot id = some (.finalizationRegistry fn cells)) {target held : Val}
    (valid : Maps.weakKey c.world target) (different : target ≠ held) :
    run "FinalizationRegistry.prototype.register" (.obj id) [target, held] none c =
      .ok .undefined { c with
        world := c.world.update id
          (.finalizationRegistry fn (⟨target, held, none⟩ :: cells)) } := by
  change register (.obj id) target held .undefined c = _
  simp only [register, requireObject, world, Bind.bind, instMonadEval, Progress.bind, h]
  simp [valid, Val.sameValue, different]
  rfl

theorem register_token {id fn : Nat} {cells : List Registration} {c : Context}
    (h : c.world.slot id = some (.finalizationRegistry fn cells)) {target held token : Val}
    (valid : Maps.weakKey c.world target) (different : target ≠ held)
    (key : Maps.weakKey c.world token) :
    run "FinalizationRegistry.prototype.register" (.obj id) [target, held, token] none c =
      .ok .undefined { c with
        world := c.world.update id
          (.finalizationRegistry fn (⟨target, held, some token⟩ :: cells)) } := by
  have notUndef : token ≠ .undefined := by
    intro contra
    subst token
    contradiction
  change register (.obj id) target held token c = _
  simp only [register, requireObject, world, Bind.bind, instMonadEval, Progress.bind, h]
  simp [valid, Val.sameValue, different, notUndef, key]
  rfl

theorem unregister_found {id fn : Nat} {cells : List Registration} {c : Context}
    (h : c.world.slot id = some (.finalizationRegistry fn cells)) {token : Val}
    (valid : Maps.weakKey c.world token)
    (hit : ∃ cell ∈ cells, cell.token = some token) :
    run "FinalizationRegistry.prototype.unregister" (.obj id) [token] none c =
      .ok (.bool true) { c with
        world := c.world.update id (.finalizationRegistry fn (removeToken cells token)) } := by
  have found : cells.any (·.matchesToken token) = true := by simpa using hit
  change unregister (.obj id) token c = _
  simp only [unregister, requireObject, world, Bind.bind, instMonadEval, Progress.bind, h]
  simp [valid, found]
  rfl

theorem unregister_again {id fn : Nat} {cells : List Registration} {c : Context}
    {token : Val} (valid : Maps.weakKey c.world token)
    (h : c.world.slot id = some (.finalizationRegistry fn (removeToken cells token))) :
    run "FinalizationRegistry.prototype.unregister" (.obj id) [token] none c =
      .ok (.bool false) c := by
  change unregister (.obj id) token c = _
  simp only [unregister, requireObject, world, Bind.bind, instMonadEval, Progress.bind, h]
  simp [valid, removeToken_complete]
  rfl

example : handles "WeakMap.prototype.set" = false := by decide +kernel
example : handles "WeakSet" = false := by decide +kernel
example : handles "WeakRef.prototype.deref" = true := by decide +kernel
example : handles "FinalizationRegistry.prototype.register" = true := by decide +kernel

end Leaner.Source.Heap.WeakRefs
