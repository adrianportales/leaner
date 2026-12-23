import Lemma.Script.Lex

/-!
The Script goal accepts zero or more semicolon-terminated console.log
calls. Expressions consist of unsigned decimal integers, parentheses and
left-associative + and * with the usual precedence. Tokens are consumed
through the unique EOF token before the host may run the program.
-/
namespace Lemma.Script
namespace Parser

-- Only tokenize constructs an input stream. Its final token locates EOF.
def peek (ts : List Token) := ts.headD ⟨.eof, ⟨0, 0⟩, false⟩

def expect (wanted : Kind) (desc : String) (ts : List Token) : Except Diagnostic (Token × List Token) := do
  let t := peek ts
  if t.kind = wanted then return (t, ts.drop 1)
  if t.kind == .comma || t.kind == .assign then
    throw ⟨.unsupported, t.span, "unexpected comma or assignment outside the supported grammar"⟩
  if wanted = .semi && (t.kind = .eof || t.kind = .rbrace || t.lineBreakBefore) then
    throw ⟨.unsupported, t.span, "explicit semicolon required"⟩
  if wanted = .log && (t.kind matches .ident _) then
    throw ⟨.unsupported, t.span, "only console.log is available"⟩
  throw ⟨.syntaxError, t.span, "expected " ++ desc⟩

def infixOp : Kind → Option (Op × Nat)
  | .plus => some (.add, 1)
  | .star => some (.mul, 2)
  | _ => none

def exhausted (ts : List Token) : Diagnostic :=
  ⟨.limit, (peek ts).span, "expression nesting limit"⟩

-- Parsing an operand and then inspecting the following operator takes at
-- most two recursive calls per token. Parentheses restart at precedence 0.
mutual
  private def expression : Nat → Nat → List Token → Except Diagnostic (Expr × List Token)
    | 0, _, ts => .error (exhausted ts)
    | fuel + 1, prec, ts => do
      let t := peek ts
      match t.kind with
      | .ident _ => throw ⟨.unsupported, t.span, "identifier outside arithmetic grammar"⟩
      | .plus => throw ⟨.unsupported, t.span, "unary plus"⟩
      | .number n => operators fuel prec (.literal t.span n) (ts.drop 1)
      | .lparen =>
        let (inner, rest) ← expression fuel 0 (ts.drop 1)
        let (closing, rest) ← expect .rparen "')'" rest
        operators fuel prec (.group ⟨t.span.start, closing.span.stop⟩ inner) rest
      | _ => throw ⟨.syntaxError, t.span, "expected an integer or '('"⟩

  private def operators : Nat → Nat → Expr → List Token → Except Diagnostic (Expr × List Token)
    | 0, _, _, ts => .error (exhausted ts)
    | fuel + 1, prec, left, ts => do
      let some (op, level) := infixOp (peek ts).kind | return (left, ts)
      if level < prec then return (left, ts)
      let (right, rest) ← expression fuel (level + 1) (ts.drop 1)
      let span := Span.mk left.span.start right.span.stop
      operators fuel prec (.binary span op left right) rest
end

private def statement (fuel : Nat) (ts : List Token) : Except Diagnostic (Log × List Token) := do
  match (peek ts).kind with
  | .number _ | .plus | .lparen | .log | .semi =>
    throw ⟨.unsupported, (peek ts).span, "only console.log statements are supported"⟩
  | _ => pure ()
  let (start, ts) ← expect .console "console" ts
  let (_, ts) ← expect .dot "'.'" ts
  let (_, ts) ← expect .log "log" ts
  let (_, ts) ← expect .lparen "'('" ts
  if (peek ts).kind = .rparen then
    throw ⟨.unsupported, (peek ts).span, "console.log requires one argument"⟩
  let (argument, ts) ← expression (2 * fuel) 0 ts
  let (_, ts) ← expect .rparen "')'" ts
  let (last, ts) ← expect .semi "';'" ts
  return (⟨⟨start.span.start, last.span.stop⟩, argument⟩, ts)

def statements : Nat → List Token → Program → Except Diagnostic Program
  | 0, ts, _ => .error (exhausted ts)
  | _ + 1, [⟨.eof, _, _⟩], acc => .ok acc.reverse
  | fuel + 1, ⟨.semi, _, _⟩ :: ts, acc => statements fuel ts acc
  | fuel + 1, ⟨.lbrace, _, _⟩ :: ⟨.rbrace, _, _⟩ :: ts, acc => statements fuel ts acc
  | _ + 1, ⟨.lbrace, span, _⟩ :: _, _ =>
    .error ⟨.unsupported, span, "only empty blocks are supported"⟩
  | fuel + 1, ts, acc => do
    let (stmt, rest) ← statement fuel ts
    statements fuel rest (stmt :: acc)

end Parser

def parse (bytes : List UInt8) : Except Diagnostic Program := do
  let tokens ← tokenize bytes
  Parser.statements tokens.length tokens []

namespace Parser

private theorem expect_length {kind : Kind} {desc : String} {ts rest : List Token} {t : Token}
    (nonempty : kind ≠ .eof) (h : expect kind desc ts = .ok (t, rest)) :
    rest.length + 1 = ts.length := by
  unfold expect at h
  dsimp only at h
  split at h
  · rename_i heq
    cases ts with
    | nil => exact False.elim (nonempty heq.symm)
    | cons first ts =>
      cases Except.ok.inj h
      rfl
  · repeat' first | contradiction | split at h

-- Expressions account for all consumed tokens. The operator loop also
-- has a left operand already parsed by its caller.
private theorem expression_length (fuel : Nat) :
    (∀ {prec ts e rest}, expression fuel prec ts = .ok (e, rest) →
      e.tokens + rest.length = ts.length) ∧
    (∀ {prec left ts e rest}, operators fuel prec left ts = .ok (e, rest) →
      e.tokens + rest.length = left.tokens + ts.length) := by
  induction fuel with
  | zero => constructor <;> intros <;> contradiction
  | succ fuel ih =>
    constructor
    · intro prec ts e rest h
      cases ts with
      | nil => contradiction
      | cons t ts =>
        rw [expression] at h
        simp only [bind, Except.bind, List.drop_succ_cons, List.drop_zero] at h
        split at h <;> try contradiction
        · simpa only [Expr.tokens, List.length_cons, Nat.add_comm 1] using ih.2 h
        · split at h
          · contradiction
          rename_i inner
          split at h
          · contradiction
          rename_i close
          have hi := ih.1 inner
          have hc := expect_length (by decide) close
          rw [ih.2 h, Expr.tokens, List.length_cons]
          omega
    · intro prec left ts e rest h
      cases ts with
      | nil =>
        cases Except.ok.inj h
        rfl
      | cons t ts =>
        rw [operators] at h
        simp only [bind, Except.bind, pure, Except.pure, List.drop_succ_cons, List.drop_zero] at h
        split at h
        · split at h
          · cases Except.ok.inj h
            rfl
          split at h
          · contradiction
          rename_i rhs
          have hr := ih.1 rhs
          rw [ih.2 h, Expr.tokens, List.length_cons]
          omega
        · cases Except.ok.inj h
          rfl

-- Peel off one required punctuator or name from a successful statement.
private theorem consume {α : Type} {kind : Kind} {desc : String} {ts : List Token}
    {k : Token × List Token → Except Diagnostic α} {result : α}
    (present : kind ≠ .eof)
    (h : (expect kind desc ts >>= k) = .ok result) :
    ∃ t rest, rest.length + 1 = ts.length ∧ k (t, rest) = .ok result := by
  cases he : expect kind desc ts with
  | error err => rw [he] at h; contradiction
  | ok pair =>
    rw [he] at h
    exact ⟨_, _, expect_length present he, h⟩

private theorem statement_length {fuel : Nat} {ts rest : List Token} {s : Log}
    (h : statement fuel ts = .ok (s, rest)) :
    s.argument.tokens + 6 + rest.length = ts.length := by
  unfold statement at h
  split at h <;> try contradiction
  simp only [pure_bind] at h
  obtain ⟨_, _, hc, h⟩ := consume (by decide) h
  obtain ⟨_, _, hd, h⟩ := consume (by decide) h
  obtain ⟨_, _, hl, h⟩ := consume (by decide) h
  obtain ⟨_, args, hopen, h⟩ := consume (by decide) h
  split at h
  · contradiction
  simp only [pure_bind] at h
  cases ha : expression (2 * fuel) 0 args with
  | error err => rw [ha] at h; contradiction
  | ok arg =>
    rw [ha] at h
    simp only [bind, Except.bind] at h
    obtain ⟨_, _, hr, h⟩ := consume (by decide) h
    obtain ⟨_, _, hs, h⟩ := consume (by decide) h
    cases Except.ok.inj h
    have hexpr := (expression_length _).1 ha
    dsimp only at *
    omega

private theorem tokensNeeded_reverse_cons (s : Log) (acc : Program) :
    tokensNeeded (s :: acc).reverse = tokensNeeded acc.reverse + (s.argument.tokens + 6) := by
  rw [List.reverse_cons]
  generalize acc.reverse = xs
  induction xs with
  | nil => simp [tokensNeeded]
  | cons a xs ih =>
    simp only [List.cons_append, tokensNeeded, ih, Nat.add_assoc]

private theorem statements_length {fuel : Nat} {ts : List Token} {acc p : Program}
    (h : statements fuel ts acc = .ok p) :
    tokensNeeded p + 1 ≤ tokensNeeded acc.reverse + ts.length := by
  induction fuel generalizing ts acc with
  | zero => contradiction
  | succ fuel ih =>
    rw [statements.eq_def] at h
    split at h <;> try contradiction
    all_goals simp only [Nat.succ.injEq] at *
    all_goals subst_vars
    · cases Except.ok.inj h
      exact Nat.le_refl _
    · exact Nat.le.step (ih h)
    · exact Nat.le.step (Nat.le.step (ih h))
    · simp only [bind, Except.bind] at h
      split at h
      · contradiction
      rename_i stmt
      have hs := statement_length stmt
      have hr := ih h
      rw [tokensNeeded_reverse_cons] at hr
      omega

end Parser

/-- A successful parse accounts for every call and the scanner's EOF.
Trivia, empty statements and empty blocks may use additional bytes. -/
theorem parse_size {bytes : List UInt8} {p : Program} (h : parse bytes = .ok p) :
    tokensNeeded p ≤ bytes.length ∧ bytes.length ≤ maxBytes := by
  simp only [parse, bind, Except.bind] at h
  split at h
  · contradiction
  rename_i lexed
  obtain ⟨count, limit⟩ := tokenize_length lexed
  have hp := Parser.statements_length h
  simp only [List.reverse_nil, tokensNeeded, Nat.zero_add] at hp
  exact ⟨by omega, limit⟩

end Lemma.Script
