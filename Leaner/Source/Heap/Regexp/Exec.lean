import Leaner.Source.Heap.Regexp.Model

/-!
An ordered backtracking interpreter for ECMA-262 §§22.2.2 and 22.2.7.
Every alternative stores its own position, capture snapshot and remaining
work. Calls into assertions have separate choice stacks, making each
successful lookaround atomic. A single explicit budget covers the search,
all nested assertions, and retries from later positions.
-/
namespace Leaner.Source.Heap.Regex

private abbrev Captures := List (Option Span)

-- Use character indices internally. offsets also contains the end boundary.
private structure Input where
  chars : Array Nat
  offsets : Array Nat

private def prepare (full : Bool) (s : Units) : Input :=
  let chars := if full then Regexp.decode s [] else s.map UInt16.toNat
  let (n, offsets) := chars.foldl (fun (i, acc) c =>
    (i + (if c > 65535 then 2 else 1), acc.push i)) (0, #[])
  ⟨chars.toArray, offsets.push n⟩

private def Input.index (s : Input) (n : Nat) : Nat :=
  if n = 0 then 0 else (s.offsets.toList.takeWhile (· ≤ n)).length - 1

private def Input.toUnits (s : Input) (span : Span) : Span :=
  ⟨s.offsets[span.start]?.getD 0, s.offsets[span.stop]?.getD 0⟩

private def Input.slice (s : Input) (i n : Nat) : List Nat :=
  (List.range n).map fun k => s.chars[i + k]?.getD 0

/-- Always return the text in source order. Backward execution changes
the candidate interval and continuation position together. -/
private def Input.window (s : Input) (back : Bool) (pos n : Nat) : Option (List Nat × Nat) :=
  if back then
    if n ≤ pos then some (s.slice (pos - n) n, pos - n) else none
  else if pos + n ≤ s.chars.size then some (s.slice pos n, pos + n) else none

private def namedCapture (p : Pattern) (caps : Captures) (key : Units) : Option Span :=
  p.names.findSome? fun (name, idx) => if name = key then caps[idx - 1]?.join else none

private def matchResult (p : Pattern) (s : Input) (start stop : Nat) (caps : Captures) : Match :=
  let captures := caps.map (·.map s.toUnits)
  let keys := (p.names.map Prod.fst).eraseDups
  ⟨s.toUnits ⟨start, stop⟩, captures, keys.map (fun key => (key, namedCapture p captures key))⟩

private def reference (p : Pattern) (s : Input) (back fold : Bool) (pos : Nat)
    (caps : Captures) (ref : Reference) : Option Nat := do
  let target := match ref with
    | .number n => caps[n - 1]?.join
    | .name name => namedCapture p caps name
  -- Unmatched and forward references match the empty string.
  let some span := target | return pos
  let n := span.stop - span.start
  let (candidate, next) ← s.window back pos n
  guard (sameChars p.flags.fullUnicode fold (s.slice span.start n) candidate)
  return next

private inductive Task where
  | run (expr : Expr)
  | save (idx start : Nat)
  | requireProgress (start : Nat)

private structure Thread where
  pos : Nat
  captures : Captures
  todo : List Task

private structure Parent where
  negative : Bool
  back : Bool
  resume : Thread
  choices : List Thread

private structure Machine where
  origin : Nat
  back : Bool
  pending : List Thread
  parents : List Parent

private def initial (p : Pattern) (pos : Nat) : Machine :=
  ⟨pos, false, [⟨pos, List.replicate p.groups none, [.run p.body]⟩], []⟩

private def push (m : Machine) (t : Thread) : Machine :=
  { m with pending := t :: m.pending }

private def clear (q : Quantifier) (caps : Captures) : Captures :=
  if q.count = 0 then caps else
    caps.mapIdx (fun i x => if q.before ≤ i && i < q.before + q.count then none else x)

/-- RepeatMatcher. Only speculative iterations must consume input.
The stop branch retains its original captures, including those from
the previous iteration. -/
private def repeatStep (m : Machine) (t : Thread) (q : Quantifier) (body : Expr) : Machine :=
  if q.most = some 0 then push m t else
    let next := { q with least := q.least - 1, most := q.most.map (· - 1) }
    let retry := Task.run (.repeat next body) :: t.todo
    let after := if q.least = 0 then .requireProgress t.pos :: retry else retry
    let more := { t with captures := clear q t.captures, todo := .run body :: after }
    if q.least ≠ 0 then push m more
    else if q.greedy then push (push m t) more else push (push m more) t

private def advance (p : Pattern) (s : Input) (m : Machine) (t : Thread) : Task → Machine
  | .save idx start =>
    let capture := some (Span.mk (min start t.pos) (max start t.pos))
    push m { t with captures := t.captures.set (idx - 1) capture }
  | .requireProgress start => if start = t.pos then m else push m t
  | .run e =>
    match e with
    | .empty => push m t
    | .seq a b =>
      let (first, second) := if m.back then (b, a) else (a, b)
      push m { t with todo := .run first :: .run second :: t.todo }
    | .choice a b =>
      let right := { t with todo := .run b :: t.todo }
      push (push m right) { t with todo := .run a :: t.todo }
    | .assertion test =>
      let prev := if t.pos = 0 then none else s.chars[t.pos - 1]?
      if test.holds prev s.chars[t.pos]? then push m t else m
    | .consume fold set lengths =>
      let accepted := lengths.filterMap fun n => do
        let (text, next) ← s.window m.back t.pos n
        guard (set.accepts p.flags.fullUnicode fold text)
        return { t with pos := next }
      { m with pending := accepted ++ m.pending }
    | .reference fold ref =>
      match reference p s m.back fold t.pos t.captures ref with
      | none => m
      | some pos => push m { t with pos }
    | .capture idx body =>
      push m { t with todo := .run body :: .save idx t.pos :: t.todo }
    | .look behind negative body =>
      let parent := Parent.mk negative m.back t m.pending
      { m with back := behind, parents := parent :: m.parents,
               pending := [{ t with todo := [.run body] }] }
    | .repeat q body => repeatStep m t q body

private inductive Transition where
  | next (state : Machine)
  | done (found : Option Match)

private def step (p : Pattern) (s : Input) (m : Machine) : Transition :=
  match m.pending with
  | [] =>
    match m.parents with
    | [] =>
      if p.flags.sticky || m.origin ≥ s.chars.size then .done none
      else .next (initial p (m.origin + 1))
    | parent :: rest =>
      let pending := if parent.negative then parent.resume :: parent.choices else parent.choices
      .next ⟨m.origin, parent.back, pending, rest⟩
  | t :: others =>
    match t.todo with
    | op :: todo => .next (advance p s { m with pending := others } { t with todo } op)
    | [] =>
      match m.parents with
      | [] => .done (some (matchResult p s m.origin t.pos t.captures))
      | parent :: rest =>
        let resume := { parent.resume with captures := t.captures }
        let pending := if parent.negative then parent.choices else resume :: parent.choices
        .next ⟨m.origin, parent.back, pending, rest⟩

-- The outer option distinguishes exhaustion from a completed failed search.
private def run (p : Pattern) (s : Input) : Nat → Machine → Option (Option Match)
  | 0, _ => none
  | budget + 1, m =>
    match step p s m with
    | .done found => some found
    | .next state => run p s budget state

private def outcome (steps : Nat) (p : Pattern) (input : Units) (lastIndex : Nat) :
    Option (Option Match) :=
  let start := if p.flags.stateful then lastIndex else 0
  if start > input.length then some none else
    let s := prepare p.flags.fullUnicode input
    run p s steps (initial p (s.index start))

/-- lastIndex has already passed through ToLength. On a non-global,
non-sticky pattern the caller should preserve the original slot untouched.
Exhaustion is an inconclusive result, never a JavaScript match failure. -/
def execWith (steps : Nat) (p : Pattern) (input : Units) (lastIndex : Nat) : Result :=
  match outcome steps p input lastIndex with
  | none => .limit
  | some none => .miss (if p.flags.stateful then 0 else lastIndex)
  | some (some m) => .hit m (if p.flags.stateful then m.whole.stop else lastIndex)

def exec (p : Pattern) (input : Units) (lastIndex : Nat) : Result :=
  execWith 100000 p input lastIndex

private theorem run_more (p : Pattern) (s : Input) (steps extra : Nat) (m : Machine)
    (result : Option Match) (h : run p s steps m = some result) :
    run p s (steps + extra) m = some result := by
  induction steps generalizing m with
  | zero => contradiction
  | succ steps ih =>
    rw [Nat.succ_add, run]
    rw [run] at h
    cases hs : step p s m <;> rw [hs] at h
    · exact ih _ h
    · exact h

/-- Increasing the budget cannot change any completed answer. -/
theorem execWith_more (steps extra : Nat) (p : Pattern) (input : Units) (i : Nat)
    (h : execWith steps p input i ≠ .limit) :
    execWith (steps + extra) p input i = execWith steps p input i := by
  unfold execWith at *
  cases he : outcome steps p input i with
  | none => rw [he] at h; contradiction
  | some result =>
    have stable : outcome (steps + extra) p input i = some result := by
      unfold outcome at *
      dsimp only at he ⊢
      by_cases outside : (if p.flags.stateful then i else 0) > input.length
      · rw [if_pos outside] at he ⊢
        exact he
      · rw [if_neg outside] at he ⊢
        exact run_more _ _ _ _ _ _ he
    rw [stable]

theorem hit_lastIndex {steps : Nat} {p : Pattern} {input : Units} {i next : Nat} {m : Match}
    (h : execWith steps p input i = .hit m next) :
    next = if p.flags.stateful then m.whole.stop else i := by
  unfold execWith at h
  split at h <;> first | contradiction | cases h; rfl

theorem miss_lastIndex {steps : Nat} {p : Pattern} {input : Units} {i next : Nat}
    (h : execWith steps p input i = .miss next) :
    next = if p.flags.stateful then 0 else i := by
  unfold execWith at h
  split at h <;> first | contradiction | cases h; rfl

-- The number of capture slots is fixed by the pattern, across pending
-- alternatives and across the separate stacks used by lookarounds.
private def Sized (groups : Nat) (threads : List Thread) : Prop :=
  ∀ t ∈ threads, t.captures.length = groups

private def StackSized (groups : Nat) (stack : List Parent) : Prop :=
  ∀ frame ∈ stack, frame.resume.captures.length = groups ∧ Sized groups frame.choices

private def Machine.SizedFor (groups : Nat) (m : Machine) : Prop :=
  Sized groups m.pending ∧ StackSized groups m.parents

@[simp] private theorem stack_cons {n : Nat} {frame : Parent} {xs : List Parent} :
    StackSized n (frame :: xs) ↔ (frame.resume.captures.length = n ∧ Sized n frame.choices) ∧
      StackSized n xs := by
  simp [StackSized]

@[simp] private theorem sized_cons {n : Nat} {t : Thread} {ts : List Thread} :
    Sized n (t :: ts) ↔ t.captures.length = n ∧ Sized n ts := by
  simp [Sized]

@[simp] private theorem sized_nil (n : Nat) : Sized n [] := by simp [Sized]

@[simp] private theorem initial_sized (p : Pattern) (i : Nat) : (initial p i).SizedFor p.groups := by
  simp [initial, Machine.SizedFor, StackSized]

@[simp] private theorem clear_length (q : Quantifier) (cs : Captures) :
    (clear q cs).length = cs.length := by
  unfold clear
  split <;> simp

private theorem repeat_sized {n : Nat} {m : Machine} {t : Thread}
    (hm : m.SizedFor n) (ht : t.captures.length = n) (q : Quantifier) (b : Expr) :
    (repeatStep m t q b).SizedFor n := by
  unfold repeatStep
  simp only [Machine.SizedFor] at hm
  split
  · simp [push, Machine.SizedFor, hm, ht]
  · dsimp only
    split
    · simp [push, Machine.SizedFor, hm, ht]
    · split <;> simp [push, Machine.SizedFor, hm, ht]

private theorem advance_sized {n : Nat} {m : Machine} {t : Thread}
    (hm : m.SizedFor n) (ht : t.captures.length = n) (p : Pattern) (s : Input) (op : Task) :
    (advance p s m t op).SizedFor n := by
  have hp := hm.1
  have hr := hm.2
  cases op with
  | save => simp [advance, push, Machine.SizedFor, hp, hr, ht]
  | requireProgress =>
    simp only [advance]
    split
    · exact hm
    · simp [push, Machine.SizedFor, hp, hr, ht]
  | run e =>
    cases e with
    | empty | choice | capture => simp [advance, push, Machine.SizedFor, hp, hr, ht]
    | seq =>
      simp only [advance]
      split <;> simp [push, Machine.SizedFor, hp, hr, ht]
    | assertion | reference =>
      simp only [advance]
      repeat' split
      all_goals simp [push, Machine.SizedFor, hp, hr, ht]
    | look => simp [advance, Machine.SizedFor, hp, hr, ht]
    | «repeat» q b => exact repeat_sized hm ht q b
    | consume =>
      simp only [advance, Machine.SizedFor]
      refine ⟨?_, hr⟩
      intro u hu
      rcases List.mem_append.mp hu with ha | ha
      · obtain ⟨k, _, hk⟩ := List.mem_filterMap.mp ha
        simp only [Option.bind_eq_some, Option.pure_def, Option.some.injEq, bind] at hk
        obtain ⟨_, _, _, _, rfl⟩ := hk
        exact ht
      · exact hp u ha

private def Transition.SizedFor (n : Nat) : Transition → Prop
  | .done none => True
  | .done (some m) => m.captures.length = n
  | .next state => state.SizedFor n

private theorem step_sized {p : Pattern} (s : Input) {m : Machine}
    (hm : m.SizedFor p.groups) : (step p s m).SizedFor p.groups := by
  cases m with
  | mk origin back pending parents =>
    cases pending with
    | nil =>
      cases parents with
      | nil =>
        simp only [step]
        split <;> simp [Transition.SizedFor]
      | cons frame parents =>
        simp [Machine.SizedFor] at hm
        cases h : frame.negative <;> simp [step, h, Transition.SizedFor, Machine.SizedFor, hm]
    | cons t others =>
      simp only [Machine.SizedFor, sized_cons] at hm
      cases h : t.todo with
      | cons op todo =>
        simp only [step, h, Transition.SizedFor]
        exact advance_sized (m := ⟨origin, back, others, parents⟩) (t := { t with todo })
          ⟨hm.1.2, hm.2⟩ hm.1.1 p s op
      | nil =>
        cases parents with
        | nil => simp [step, h, Transition.SizedFor, matchResult, hm]
        | cons frame parents =>
          simp only [stack_cons] at hm
          cases hn : frame.negative <;> simp [step, h, hn, Transition.SizedFor, Machine.SizedFor, hm]

private theorem run_sized {p : Pattern} (s : Input) (steps : Nat) {m : Machine}
    (hm : m.SizedFor p.groups) {found : Match} (h : run p s steps m = some (some found)) :
    found.captures.length = p.groups := by
  induction steps generalizing m with
  | zero => contradiction
  | succ steps ih =>
    have hs := step_sized s hm
    rw [run] at h
    cases he : step p s m <;> rw [he] at hs h
    · exact ih hs h
    · cases h
      exact hs

/-- A successful exec has exactly one slot per numbered group. -/
theorem hit_capture_count {steps : Nat} {p : Pattern} {input : Units} {i next : Nat} {m : Match}
    (h : execWith steps p input i = .hit m next) : m.captures.length = p.groups := by
  unfold execWith at h
  split at h <;> try contradiction
  rename_i result he
  cases h
  unfold outcome at he
  dsimp only at he
  repeat' split at he
  all_goals first | cases Option.some.inj he | exact run_sized _ _ (initial_sized _ _) he

end Leaner.Source.Heap.Regex
