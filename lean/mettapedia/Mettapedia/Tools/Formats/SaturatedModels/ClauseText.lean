module

public import Mathlib.Data.List.Basic
public import Mathlib.Tactic.Cases

/-!
# A strict reader for clause problems and saturation output

The accepted fragment of the TPTP CNF syntax: a sequence of `cnf(name,role,body).` entries, where a
body is `$false` or a disjunction of `s = t`, `s != t`, `p(..)`, `~p(..)`; names are lower-case
words, variables upper-case words; blanks and `%` comments may appear between tokens. Everything
else is refused, in particular `~ s = t`, quoted names, numbers, other formula languages, include
directives and trailing text.

* `parse_iff`: the token parser succeeds exactly on the printed form of its result, so the
  grammar is unambiguous and the whole input is consumed.
* `lex_layout`: lexing recovers the tokens from any layout of blanks and comments.
* `parse_print`: printing and then reading gives the same problem back.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Tools.Formats.SaturatedModels.ClauseText

/-! ## Syntax -/

abbrev Name := List Char

inductive Tm where
  | var (x : Name)
  | app (f : Name) (args : List Tm)

inductive Literal where
  | eq (positive : Bool) (a b : Tm)
  | rel (positive : Bool) (p : Name) (args : List Tm)

inductive Role where
  | axiom_ | hypothesis | negatedConjecture | plain
  deriving DecidableEq

structure Entry where
  name : Name
  role : Role
  body : List Literal

/-! ## Tokens -/

inductive Tok where
  | lower (x : Name) | upper (x : Name) | dollar (x : Name)
  | lpar | rpar | comma | dot | bar | tilde | eq | ne
  deriving DecidableEq

def isLow (c : Char) : Bool := 'a' ≤ c && c ≤ 'z'
def isUp (c : Char) : Bool := 'A' ≤ c && c ≤ 'Z'
def isWord (c : Char) : Bool := isLow c || isUp c || ('0' ≤ c && c ≤ '9') || c == '_'
def isBlank (c : Char) : Bool := c == ' ' || c == '\n' || c == '\t' || c == '\r'

/-- The kind of the word being read. -/
inductive Kind where
  | low | up | dol
  deriving DecidableEq

def Kind.tok : Kind → Name → Tok
  | .low, w => .lower w
  | .up, w => .upper w
  | .dol, w => .dollar w

inductive Mode where
  | idle
  | word (k : Kind) (rev : Name)
  | comment
  | bang
  deriving DecidableEq

/-- Start reading at `c` outside any word: the tokens completed by `c` and the next mode. -/
def start (c : Char) : Option (List Tok × Mode) :=
  if isBlank c then some ([], .idle)
  else if isLow c then some ([], .word .low [c])
  else if isUp c then some ([], .word .up [c])
  else if c = '$' then some ([], .word .dol [])
  else if c = '%' then some ([], .comment)
  else if c = '!' then some ([], .bang)
  else if c = '(' then some ([.lpar], .idle)
  else if c = ')' then some ([.rpar], .idle)
  else if c = ',' then some ([.comma], .idle)
  else if c = '.' then some ([.dot], .idle)
  else if c = '|' then some ([.bar], .idle)
  else if c = '~' then some ([.tilde], .idle)
  else if c = '=' then some ([.eq], .idle)
  else none

def step : Mode → Char → Option (List Tok × Mode)
  | .idle, c => start c
  | .comment, c => some ([], if c = '\n' then .idle else .comment)
  | .bang, c => if c = '=' then some ([.ne], .idle) else none
  | .word k w, c =>
      if isWord c then some ([], .word k (c :: w))
      else (start c).map fun r => (k.tok w.reverse :: r.1, r.2)

def finish : Mode → Option (List Tok)
  | .idle => some []
  | .comment => some []
  | .bang => none
  | .word k w => some [k.tok w.reverse]

def lexFrom : Mode → List Char → Option (List Tok)
  | m, [] => finish m
  | m, c :: cs =>
      match step m c with
      | none => none
      | some (ts, m') => (lexFrom m' cs).map (ts ++ ·)

def lex : List Char → Option (List Tok) := lexFrom .idle

/-! ## The token parser -/

mutual
def parseTm : ℕ → List Tok → Option (Tm × List Tok)
  | n + 1, .lower f :: .lpar :: r =>
      match parseArgs n r with
      | some (args, r') => some (.app f args, r')
      | none => none
  | _ + 1, .lower f :: r => some (.app f [], r)
  | _ + 1, .upper x :: r => some (.var x, r)
  | _, _ => none
def parseArgs : ℕ → List Tok → Option (List Tm × List Tok)
  | n + 1, r =>
      match parseTm n r with
      | some (t, .comma :: r') =>
          match parseArgs n r' with
          | some (ts, r'') => some (t :: ts, r'')
          | none => none
      | some (t, .rpar :: r') => some ([t], r')
      | _ => none
  | _, _ => none
end

def parseLiteral (n : ℕ) : List Tok → Option (Literal × List Tok)
  | .tilde :: r =>
      match parseTm n r with
      | some (.app p args, r') =>
          match r' with
          | .eq :: _ => none
          | .ne :: _ => none
          | _ => some (.rel false p args, r')
      | _ => none
  | r =>
      match parseTm n r with
      | some (a, .eq :: r') =>
          match parseTm n r' with
          | some (b, r'') => some (.eq true a b, r'')
          | none => none
      | some (a, .ne :: r') =>
          match parseTm n r' with
          | some (b, r'') => some (.eq false a b, r'')
          | none => none
      | some (.app p args, r') => some (.rel true p args, r')
      | _ => none

def parseDisjunction : ℕ → List Tok → Option (List Literal × List Tok)
  | n + 1, r =>
      match parseLiteral n r with
      | some (l, .bar :: r') =>
          match parseDisjunction n r' with
          | some (ls, r'') => some (l :: ls, r'')
          | none => none
      | some (l, r') => some ([l], r')
      | none => none
  | 0, _ => none

def falseName : Name := ['f', 'a', 'l', 's', 'e']

def parseBody (n : ℕ) : List Tok → Option (List Literal × List Tok)
  | .dollar w :: r => if w = falseName then some ([], r) else none
  | r => parseDisjunction n r

def Role.name : Role → Name
  | .axiom_ => "axiom".toList
  | .hypothesis => "hypothesis".toList
  | .negatedConjecture => "negated_conjecture".toList
  | .plain => "plain".toList

def readRole (w : Name) : Option Role :=
  if w = Role.axiom_.name then some .axiom_
  else if w = Role.hypothesis.name then some .hypothesis
  else if w = Role.negatedConjecture.name then some .negatedConjecture
  else if w = Role.plain.name then some .plain
  else none

def cnfName : Name := ['c', 'n', 'f']

def parseEntries : ℕ → List Tok → Option (List Entry)
  | _, [] => some []
  | n + 1, .lower k :: .lpar :: .lower name :: .comma :: .lower role :: .comma :: r =>
      if k = cnfName then
        match readRole role, parseBody n r with
        | some q, some (body, .rpar :: .dot :: r') =>
            match parseEntries n r' with
            | some es => some (⟨name, q, body⟩ :: es)
            | none => none
        | _, _ => none
      else none
  | _, _ => none

def parseTokens (ts : List Tok) : Option (List Entry) := parseEntries (2 * ts.length + 1) ts

def parse (s : List Char) : Option (List Entry) := (lex s).bind parseTokens

/-! ## Printing to tokens -/

mutual
def Tm.toks : Tm → List Tok
  | .var x => [.upper x]
  | .app f args => .lower f :: argToks args
/-- Arguments with their parentheses; nothing for a constant. -/
def argToks : List Tm → List Tok
  | [] => []
  | t :: ts => .lpar :: (t.toks ++ moreToks ts)
/-- Further arguments and the closing parenthesis. -/
def moreToks : List Tm → List Tok
  | [] => [.rpar]
  | t :: ts => .comma :: (t.toks ++ moreToks ts)
end

def Literal.toks : Literal → List Tok
  | .eq true a b => a.toks ++ .eq :: b.toks
  | .eq false a b => a.toks ++ .ne :: b.toks
  | .rel true p args => (Tm.app p args).toks
  | .rel false p args => .tilde :: (Tm.app p args).toks

def disjToks : Literal → List Literal → List Tok
  | l, [] => l.toks
  | l, k :: ks => l.toks ++ .bar :: disjToks k ks

def bodyToks : List Literal → List Tok
  | [] => [.dollar falseName]
  | l :: ls => disjToks l ls

def Entry.toks (e : Entry) : List Tok :=
  .lower cnfName :: .lpar :: .lower e.name :: .comma :: .lower e.role.name :: .comma ::
    (bodyToks e.body ++ [.rpar, .dot])

def problemToks (es : List Entry) : List Tok := es.flatMap Entry.toks

/-! ## The token parser is exact -/

mutual
theorem parseTm_sound : ∀ (n : ℕ) (ts : List Tok) (t : Tm) (r : List Tok),
    parseTm n ts = some (t, r) → ts = t.toks ++ r
  | 0, ts, t, r, h => by simp [parseTm] at h
  | n + 1, [], t, r, h => by simp [parseTm] at h
  | n + 1, .upper x :: ts, t, r, h => by
      simp only [parseTm, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h; rfl
  | n + 1, .lower f :: ts, t, r, h => by
      cases ts with
      | nil =>
        simp only [parseTm, Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h; rfl
      | cons k ks =>
        cases k with
        | lpar =>
          simp only [parseTm] at h
          cases hp : parseArgs n ks with
          | none => simp [hp] at h
          | some q =>
            obtain ⟨args, r'⟩ := q
            simp only [hp, Option.some.injEq, Prod.mk.injEq] at h
            obtain ⟨rfl, rfl⟩ := h
            obtain ⟨a, as, rfl, e⟩ := parseArgs_sound n ks args r' hp
            rw [e]
            simp [Tm.toks, argToks]
        | _ =>
          simp only [parseTm, Option.some.injEq, Prod.mk.injEq] at h
          obtain ⟨rfl, rfl⟩ := h; rfl
  | n + 1, .dollar _ :: _, _, _, h => by simp [parseTm] at h
  | n + 1, .lpar :: _, _, _, h => by simp [parseTm] at h
  | n + 1, .rpar :: _, _, _, h => by simp [parseTm] at h
  | n + 1, .comma :: _, _, _, h => by simp [parseTm] at h
  | n + 1, .dot :: _, _, _, h => by simp [parseTm] at h
  | n + 1, .bar :: _, _, _, h => by simp [parseTm] at h
  | n + 1, .tilde :: _, _, _, h => by simp [parseTm] at h
  | n + 1, .eq :: _, _, _, h => by simp [parseTm] at h
  | n + 1, .ne :: _, _, _, h => by simp [parseTm] at h
theorem parseArgs_sound : ∀ (n : ℕ) (ts : List Tok) (args : List Tm) (r : List Tok),
    parseArgs n ts = some (args, r) → ∃ a as, args = a :: as ∧ ts = a.toks ++ (moreToks as ++ r)
  | 0, ts, args, r, h => by simp [parseArgs] at h
  | n + 1, ts, args, r, h => by
      simp only [parseArgs] at h
      cases ht : parseTm n ts with
      | none => simp [ht] at h
      | some q =>
        obtain ⟨t, r'⟩ := q
        have e := parseTm_sound n ts t r' ht
        cases r' with
        | nil => simp [ht] at h
        | cons k ks =>
          cases k with
          | comma =>
            simp only [ht] at h
            cases hp : parseArgs n ks with
            | none => simp [hp] at h
            | some q =>
              obtain ⟨as, r''⟩ := q
              simp only [hp, Option.some.injEq, Prod.mk.injEq] at h
              obtain ⟨rfl, rfl⟩ := h
              obtain ⟨b, bs, rfl, e'⟩ := parseArgs_sound n ks as r'' hp
              exact ⟨t, b :: bs, rfl, by rw [e, e']; simp [moreToks]⟩
          | rpar =>
            simp only [ht, Option.some.injEq, Prod.mk.injEq] at h
            obtain ⟨rfl, rfl⟩ := h
            exact ⟨t, [], rfl, by rw [e]; simp [moreToks]⟩
          | _ => simp [ht] at h
end

/-- The next token does not start an argument list. -/
def NoParen (r : List Tok) : Prop := ∀ r', r ≠ .lpar :: r'

mutual
theorem parseTm_complete : ∀ (t : Tm) (n : ℕ) (r : List Tok), t.toks.length ≤ n → NoParen r →
    parseTm n (t.toks ++ r) = some (t, r)
  | .var x, n, r, hn, _ => by
      cases n with
      | zero => simp [Tm.toks] at hn
      | succ n => simp [Tm.toks, parseTm]
  | .app f [], n, r, hn, hr => by
      cases n with
      | zero => simp [Tm.toks] at hn
      | succ n =>
        cases r with
        | nil => simp [Tm.toks, argToks, parseTm]
        | cons k ks =>
          cases k with
          | lpar => exact absurd rfl (hr ks)
          | _ => simp [Tm.toks, argToks, parseTm]
  | .app f (a :: as), n, r, hn, _ => by
      cases n with
      | zero => simp [Tm.toks] at hn
      | succ n =>
        have := parseArgs_complete a as n r (by simp [Tm.toks, argToks] at hn; omega)
        simp [Tm.toks, argToks, parseTm, this]
termination_by t => sizeOf t
theorem parseArgs_complete : ∀ (a : Tm) (as : List Tm) (n : ℕ) (r : List Tok),
    a.toks.length + (moreToks as).length ≤ n →
      parseArgs n (a.toks ++ (moreToks as ++ r)) = some (a :: as, r)
  | a, [], n, r, hn => by
      cases n with
      | zero => simp [moreToks] at hn
      | succ n =>
        have := parseTm_complete a n (.rpar :: r) (by simp [moreToks] at hn; omega)
          (fun r' h => by cases h)
        simp only [moreToks, List.cons_append, List.nil_append]
        simp only [parseArgs, this]
  | a, b :: bs, n, r, hn => by
      cases n with
      | zero => simp [moreToks] at hn
      | succ n =>
        have h1 := parseTm_complete a n (.comma :: (b.toks ++ (moreToks bs ++ r)))
          (by simp [moreToks] at hn; omega) (fun r' h => by cases h)
        have h2 := parseArgs_complete b bs n r (by simp [moreToks] at hn; omega)
        simp only [moreToks, List.append_assoc, List.cons_append]
        simp only [parseArgs, h1, h2]
termination_by a as => sizeOf a + sizeOf as + 1
end

theorem Tm.toks_ne_tilde (t : Tm) (r r' : List Tok) : t.toks ++ r ≠ .tilde :: r' := by
  cases t with
  | var x => simp [Tm.toks]
  | app f args => simp [Tm.toks]

theorem Tm.toks_ne_dollar (t : Tm) (w : Name) (r r' : List Tok) :
    t.toks ++ r ≠ .dollar w :: r' := by
  cases t with
  | var x => simp [Tm.toks]
  | app f args => simp [Tm.toks]

theorem parseLiteral_sound {n : ℕ} {ts : List Tok} {l : Literal} {r : List Tok}
    (h : parseLiteral n ts = some (l, r)) : ts = l.toks ++ r := by
  unfold parseLiteral at h
  split at h
  · next r0 =>
    cases ht : parseTm n r0 with
    | none => simp [ht] at h
    | some q =>
      obtain ⟨t, r'⟩ := q
      have e := parseTm_sound n r0 t r' ht
      cases t with
      | var x => simp [ht] at h
      | app p args =>
        simp only [ht] at h
        split at h
        · cases h
        · cases h
        · simp only [Option.some.injEq, Prod.mk.injEq] at h
          obtain ⟨rfl, rfl⟩ := h
          rw [e]; rfl
  · cases ht : parseTm n ts with
    | none => simp [ht] at h
    | some q =>
      obtain ⟨a, r'⟩ := q
      have e := parseTm_sound n ts a r' ht
      have pred : ∀ {r' : List Tok}, (match a, r' with
          | .app p args, r' => some (Literal.rel true p args, r')
          | _, _ => none) = some (l, r) → a.toks ++ r' = l.toks ++ r := by
        intro r' h
        cases a with
        | var x => cases h
        | app p args =>
          simp only [Option.some.injEq, Prod.mk.injEq] at h
          obtain ⟨rfl, rfl⟩ := h; rfl
      have two : ∀ {q : Bool} {k : Tok} {ks : List Tok}, (Literal.eq q a a).toks = a.toks ++ k :: a.toks →
          (∀ b, (Literal.eq q a b).toks = a.toks ++ k :: b.toks) → (match parseTm n ks with
          | some (b, r'') => some (Literal.eq q a b, r'')
          | none => none) = some (l, r) → a.toks ++ k :: ks = l.toks ++ r := by
        intro q k ks _ hk h
        cases hb : parseTm n ks with
        | none => simp [hb] at h
        | some q' =>
          obtain ⟨b, r''⟩ := q'
          simp only [hb, Option.some.injEq, Prod.mk.injEq] at h
          obtain ⟨rfl, rfl⟩ := h
          rw [hk, parseTm_sound n ks b r'' hb]; simp
      rw [e]
      cases r' with
      | nil =>
        cases a with
        | var x => simp [ht] at h
        | app p args =>
          simp only [ht, Option.some.injEq, Prod.mk.injEq] at h
          obtain ⟨rfl, rfl⟩ := h; rfl
      | cons k ks =>
        cases k with
        | eq => simp only [ht] at h; exact two rfl (fun _ => rfl) h
        | ne => simp only [ht] at h; exact two rfl (fun _ => rfl) h
        | _ =>
          cases a with
          | var x => simp [ht] at h
          | app p args =>
            simp only [ht, Option.some.injEq, Prod.mk.injEq] at h
            obtain ⟨rfl, rfl⟩ := h; rfl

/-- The next token ends a literal. -/
def EndsLiteral (r : List Tok) : Prop := ∃ k ks, r = k :: ks ∧ (k = .bar ∨ k = .rpar)

theorem parseLiteral_complete (l : Literal) {n : ℕ} {r : List Tok} (hn : l.toks.length ≤ n)
    (hr : EndsLiteral r) : parseLiteral n (l.toks ++ r) = some (l, r) := by
  obtain ⟨k, ks, rfl, hk⟩ := hr
  have np : NoParen (k :: ks) := by rcases hk with rfl | rfl <;> intro r' h <;> cases h
  cases l with
  | eq q a b =>
    have key : ∀ (e : Tok), e = .eq ∨ e = .ne → a.toks.length + (b.toks.length + 1) ≤ n →
        parseTm n (a.toks ++ e :: (b.toks ++ k :: ks)) = some (a, e :: (b.toks ++ k :: ks)) ∧
          parseTm n (b.toks ++ k :: ks) = some (b, k :: ks) := fun e he hl =>
      ⟨parseTm_complete a n _ (by omega) (by rcases he with rfl | rfl <;> intro r' h <;> cases h),
        parseTm_complete b n _ (by omega) np⟩
    cases q with
    | true =>
      obtain ⟨h1, h2⟩ := key .eq (Or.inl rfl) (by simpa [Literal.toks] using hn)
      simp only [Literal.toks, List.append_assoc, List.cons_append]
      unfold parseLiteral
      split
      · next r0 h => exact absurd h (Tm.toks_ne_tilde a _ _)
      · simp only [h1, h2]
    | false =>
      obtain ⟨h1, h2⟩ := key .ne (Or.inr rfl) (by simpa [Literal.toks] using hn)
      simp only [Literal.toks, List.append_assoc, List.cons_append]
      unfold parseLiteral
      split
      · next r0 h => exact absurd h (Tm.toks_ne_tilde a _ _)
      · simp only [h1, h2]
  | rel q p args =>
    cases q with
    | true =>
      have h1 := parseTm_complete (.app p args) n (k :: ks) hn np
      simp only [Literal.toks]
      unfold parseLiteral
      split
      · next r0 h => exact absurd h (Tm.toks_ne_tilde _ _ _)
      · rcases hk with rfl | rfl <;> simp only [h1]
    | false =>
      have h1 := parseTm_complete (.app p args) n (k :: ks)
        (by simp only [Literal.toks, List.length_cons] at hn; omega) np
      simp only [Literal.toks, List.cons_append]
      unfold parseLiteral
      rcases hk with rfl | rfl <;> simp only [h1]

theorem parseDisjunction_sound : ∀ {n : ℕ} {ts : List Tok} {ls : List Literal} {r : List Tok},
    parseDisjunction n ts = some (ls, r) → ∃ k ks, ls = k :: ks ∧ ts = disjToks k ks ++ r
  | 0, _, _, _, h => by simp [parseDisjunction] at h
  | n + 1, ts, ls, r, h => by
      simp only [parseDisjunction] at h
      cases hl : parseLiteral n ts with
      | none => simp [hl] at h
      | some q =>
        obtain ⟨l, r'⟩ := q
        have e := parseLiteral_sound hl
        have last : some ([l], r') = some (ls, r) → ∃ k ks, ls = k :: ks ∧ ts = disjToks k ks ++ r := by
          intro h
          simp only [Option.some.injEq, Prod.mk.injEq] at h
          obtain ⟨rfl, rfl⟩ := h
          exact ⟨l, [], rfl, e⟩
        cases r' with
        | nil => simp only [hl] at h; exact last h
        | cons k ks =>
          cases k with
          | bar =>
            simp only [hl] at h
            cases hd : parseDisjunction n ks with
            | none => simp [hd] at h
            | some q =>
              obtain ⟨ls', r''⟩ := q
              simp only [hd, Option.some.injEq, Prod.mk.injEq] at h
              obtain ⟨rfl, rfl⟩ := h
              obtain ⟨k, ks', rfl, e'⟩ := parseDisjunction_sound hd
              exact ⟨l, k :: ks', rfl, by rw [e, e']; simp [disjToks]⟩
          | _ => simp only [hl] at h; exact last h

theorem parseDisjunction_complete : ∀ (l : Literal) (ls : List Literal) {n : ℕ} {ks : List Tok},
    (disjToks l ls).length + 1 ≤ n →
      parseDisjunction n (disjToks l ls ++ .rpar :: ks) = some (l :: ls, .rpar :: ks)
  | l, [], n, ks, hn => by
      cases n with
      | zero => omega
      | succ n =>
        have := parseLiteral_complete l (n := n) (r := .rpar :: ks) (by simp [disjToks] at hn; omega)
          ⟨_, _, rfl, Or.inr rfl⟩
        simp only [disjToks, parseDisjunction, this]
  | l, k :: ls, n, ks, hn => by
      cases n with
      | zero => omega
      | succ n =>
        have h1 := parseLiteral_complete l (n := n) (r := .bar :: (disjToks k ls ++ .rpar :: ks))
          (by simp [disjToks] at hn; omega) ⟨_, _, rfl, Or.inl rfl⟩
        have h2 := parseDisjunction_complete k ls (n := n) (ks := ks) (by simp [disjToks] at hn; omega)
        simp only [disjToks, List.append_assoc, List.cons_append, parseDisjunction, h1, h2]

theorem disjToks_ne_dollar (l : Literal) (ls : List Literal) (w : Name) (r r' : List Tok) :
    disjToks l ls ++ r ≠ .dollar w :: r' := by
  have lit : ∀ r, l.toks ++ r ≠ .dollar w :: r' := by
    intro r
    cases l with
    | eq q a b => cases q <;> simp only [Literal.toks, List.append_assoc] <;> exact Tm.toks_ne_dollar _ _ _ _
    | rel q p args =>
      cases q
      · simp [Literal.toks]
      · exact Tm.toks_ne_dollar _ _ _ _
  cases ls with
  | nil => exact lit r
  | cons k ks => simp only [disjToks, List.append_assoc]; exact lit _

theorem parseBody_sound {n : ℕ} {ts : List Tok} {ls : List Literal} {r : List Tok}
    (h : parseBody n ts = some (ls, r)) : ts = bodyToks ls ++ r := by
  unfold parseBody at h
  split at h
  · next w r0 =>
    split at h
    · next hw =>
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      rw [hw]; rfl
    · cases h
  · obtain ⟨k, ks, rfl, e⟩ := parseDisjunction_sound h
    exact e

theorem parseBody_complete (ls : List Literal) {n : ℕ} {ks : List Tok}
    (hn : (bodyToks ls).length + 1 ≤ n) :
    parseBody n (bodyToks ls ++ .rpar :: ks) = some (ls, .rpar :: ks) := by
  cases ls with
  | nil => simp [bodyToks, parseBody]
  | cons l ls =>
    unfold parseBody bodyToks
    split
    · next w r h => exact absurd h (disjToks_ne_dollar l ls w _ _)
    · exact parseDisjunction_complete l ls hn

theorem readRole_name (q : Role) : readRole q.name = some q := by cases q <;> decide

theorem readRole_sound {w : Name} {q : Role} (h : readRole w = some q) : w = q.name := by
  unfold readRole at h
  split at h
  · next e => cases h; exact e
  · split at h
    · next e => cases h; exact e
    · split at h
      · next e => cases h; exact e
      · split at h
        · next e => cases h; exact e
        · cases h

theorem parseEntries_sound : ∀ {n : ℕ} {ts : List Tok} {es : List Entry},
    parseEntries n ts = some es → ts = problemToks es := by
  intro n
  induction n with
  | zero =>
    intro ts es h
    cases ts with
    | nil => simp only [parseEntries, Option.some.injEq] at h; subst h; rfl
    | cons k ks => simp [parseEntries] at h
  | succ n ih =>
    intro ts es h
    unfold parseEntries at h
    split at h
    · simp only [Option.some.injEq] at h; subst h; rfl
    · next n' k name role r e' =>
      obtain rfl : n' = n := by omega
      split at h
      · next hk =>
        split at h
        · next q body r' hq hb =>
          split at h
          · next es' he =>
            simp only [Option.some.injEq] at h
            subst h
            rw [hk, readRole_sound hq, parseBody_sound hb, ih he]
            simp [problemToks, Entry.toks]
          · cases h
        · cases h
      · cases h
    · cases h

theorem parseEntries_complete : ∀ (es : List Entry) {n : ℕ}, (problemToks es).length ≤ n →
    parseEntries n (problemToks es) = some es
  | [], n, _ => by cases n <;> simp [problemToks, parseEntries]
  | e :: es, n, hn => by
      cases n with
      | zero => simp [problemToks, Entry.toks] at hn
      | succ n =>
        have hlen : (bodyToks e.body).length + 1 ≤ n ∧ (problemToks es).length ≤ n := by
          simp only [problemToks, List.flatMap_cons, Entry.toks, List.length_append, List.length_cons,
            List.length_nil] at hn ⊢
          omega
        have hb := parseBody_complete e.body (n := n) (ks := .dot :: problemToks es) hlen.1
        have he := parseEntries_complete es hlen.2
        show parseEntries (n + 1) (e.toks ++ problemToks es) = _
        simp only [Entry.toks, List.cons_append, List.append_assoc, List.nil_append]
        simp only [parseEntries, ↓reduceIte, readRole_name, hb, he]

/-- **The token parser is exact**: it succeeds precisely on the tokens of its result, and it
consumes all of them. -/
theorem parse_iff (ts : List Tok) (es : List Entry) :
    parseTokens ts = some es ↔ ts = problemToks es :=
  ⟨parseEntries_sound, fun h => h ▸ parseEntries_complete es (by omega)⟩

/-- Different problems have different token sequences. -/
theorem problemToks_injective : Function.Injective problemToks := by
  intro es es' h
  have h1 := (parse_iff _ es).mpr rfl
  rw [h, (parse_iff _ es').mpr rfl] at h1
  exact (Option.some.inj h1).symm

/-! ## Lexing any layout -/

def Tok.text : Tok → List Char
  | .lower x => x | .upper x => x | .dollar x => '$' :: x
  | .lpar => ['('] | .rpar => [')'] | .comma => [','] | .dot => ['.'] | .bar => ['|']
  | .tilde => ['~'] | .eq => ['='] | .ne => ['!', '=']

/-- Names are what they claim to be. -/
def Tok.Valid : Tok → Prop
  | .lower x => ∃ c w, x = c :: w ∧ isLow c = true ∧ ∀ d ∈ w, isWord d = true
  | .upper x => ∃ c w, x = c :: w ∧ isUp c = true ∧ ∀ d ∈ w, isWord d = true
  | .dollar x => ∀ d ∈ x, isWord d = true
  | _ => True

def Tok.isName : Tok → Bool
  | .lower _ | .upper _ | .dollar _ => true
  | _ => false

/-- Blanks and complete comment lines. -/
inductive Blank : List Char → Prop
  | nil : Blank []
  | char {c : Char} {s : List Char} (hc : isBlank c = true) (hs : Blank s) : Blank (c :: s)
  | comment {b s : List Char} (hb : '\n' ∉ b) (hs : Blank s) : Blank ('%' :: (b ++ '\n' :: s))

theorem lexFrom_comment (b s : List Char) (hb : '\n' ∉ b) :
    lexFrom .comment (b ++ '\n' :: s) = lexFrom .idle s := by
  induction b with
  | nil => simp [lexFrom, step]
  | cons c b ih =>
    have hc : c ≠ '\n' := fun h => hb (by simp [h])
    simp only [List.cons_append, lexFrom, step, hc, ↓reduceIte]
    rw [ih fun h => hb (List.mem_cons_of_mem c h)]
    simp

theorem lexFrom_blank {f : List Char} (hf : Blank f) (s : List Char) :
    lexFrom .idle (f ++ s) = lexFrom .idle s := by
  induction hf with
  | nil => rfl
  | char hc _ ih => simp only [List.cons_append, lexFrom, step, start, hc, ↓reduceIte, ih]; simp
  | @comment b t hb _ ih =>
    have e : start '%' = some ([], .comment) := by decide
    simp only [List.cons_append, List.append_assoc, lexFrom, step, e]
    rw [lexFrom_comment b _ hb, ih]
    simp

/-- The next character does not continue a word. -/
def Breaks : List Char → Prop
  | [] => True
  | c :: _ => isWord c = false

theorem lexFrom_word (k : Kind) : ∀ (u : List Char) (w : Name) (s : List Char),
    (∀ d ∈ u, isWord d = true) → Breaks s →
      lexFrom (.word k w) (u ++ s) = (lexFrom .idle s).map (k.tok (w.reverse ++ u) :: ·)
  | [], w, s, _, hs => by
      cases s with
      | nil => simp [lexFrom, finish]
      | cons c s =>
        have hc : isWord c = false := hs
        simp only [List.nil_append, List.append_nil, lexFrom, step, hc, Bool.false_eq_true, ↓reduceIte]
        cases h : start c with
        | none => simp
        | some r => obtain ⟨ts, m⟩ := r; simp [Function.comp_def]
  | c :: u, w, s, hu, hs => by
      have hc : isWord c = true := hu c List.mem_cons_self
      simp only [List.cons_append, lexFrom, step, hc, ↓reduceIte]
      rw [lexFrom_word k u (c :: w) s (fun d hd => hu d (List.mem_cons_of_mem c hd)) hs]
      simp [Function.comp_def]

theorem isLow_facts {c : Char} (h : isLow c = true) : isBlank c = false := by
  by_contra hb
  simp only [Bool.not_eq_false, isBlank, Bool.or_eq_true, beq_iff_eq] at hb
  rcases hb with ((rfl | rfl) | rfl) | rfl <;> revert h <;> decide

theorem isUp_facts {c : Char} (h : isUp c = true) : isBlank c = false ∧ isLow c = false := by
  constructor
  · by_contra hb
    simp only [Bool.not_eq_false, isBlank, Bool.or_eq_true, beq_iff_eq] at hb
    rcases hb with ((rfl | rfl) | rfl) | rfl <;> revert h <;> decide
  · by_contra hl
    simp only [Bool.not_eq_false, isUp, isLow, Bool.and_eq_true, decide_eq_true_eq, Char.le_def,
      UInt32.le_iff_toNat_le] at h hl
    have e1 : ('a' : Char).val.toNat = 97 := rfl
    have e2 : ('Z' : Char).val.toNat = 90 := rfl
    omega

/-- One token, followed by something that does not continue it. -/
theorem lexFrom_tok (t : Tok) (ht : t.Valid) (s : List Char) (hs : t.isName = true → Breaks s) :
    lexFrom .idle (t.text ++ s) = (lexFrom .idle s).map (t :: ·) := by
  cases t with
  | lower x =>
    obtain ⟨c, w, rfl, hc, hw⟩ := ht
    simp only [Tok.text, List.cons_append, lexFrom, step, start, isLow_facts hc, hc,
      Bool.false_eq_true, ↓reduceIte]
    rw [lexFrom_word .low w [c] s hw (hs rfl)]
    simp [Kind.tok, Function.comp_def]
  | upper x =>
    obtain ⟨c, w, rfl, hc, hw⟩ := ht
    simp only [Tok.text, List.cons_append, lexFrom, step, start, isUp_facts hc, hc,
      Bool.false_eq_true, ↓reduceIte]
    rw [lexFrom_word .up w [c] s hw (hs rfl)]
    simp [Kind.tok, Function.comp_def]
  | dollar x =>
    have e : start '$' = some ([], .word .dol []) := by decide
    simp only [Tok.text, List.cons_append, lexFrom, step, e]
    rw [lexFrom_word .dol x [] s ht (hs rfl)]
    simp [Kind.tok, Function.comp_def]
  | ne =>
    have e : start '!' = some ([], .bang) := by decide
    simp only [Tok.text, List.cons_append, List.nil_append, lexFrom, step, e, ↓reduceIte]
    cases lexFrom .idle s <;> simp
  | lpar => simp only [Tok.text, List.cons_append, List.nil_append, lexFrom, step,
      show start '(' = some ([.lpar], .idle) by decide]
  | rpar => simp only [Tok.text, List.cons_append, List.nil_append, lexFrom, step,
      show start ')' = some ([.rpar], .idle) by decide]
  | comma => simp only [Tok.text, List.cons_append, List.nil_append, lexFrom, step,
      show start ',' = some ([.comma], .idle) by decide]
  | dot => simp only [Tok.text, List.cons_append, List.nil_append, lexFrom, step,
      show start '.' = some ([.dot], .idle) by decide]
  | bar => simp only [Tok.text, List.cons_append, List.nil_append, lexFrom, step,
      show start '|' = some ([.bar], .idle) by decide]
  | tilde => simp only [Tok.text, List.cons_append, List.nil_append, lexFrom, step,
      show start '~' = some ([.tilde], .idle) by decide]
  | eq => simp only [Tok.text, List.cons_append, List.nil_append, lexFrom, step,
      show start '=' = some ([.eq], .idle) by decide]

/-- Tokens with the blanks before each, and the blanks at the end. -/
def layout : List (List Char × Tok) → List Char → List Char
  | [], last => last
  | (f, t) :: ps, last => f ++ (t.text ++ layout ps last)

/-- Fillers are blank, tokens are valid, and a name is separated from a following name. -/
def GoodLayout : List (List Char × Tok) → List Char → Prop
  | [], last => Blank last
  | (f, t) :: ps, last => Blank f ∧ t.Valid ∧ (t.isName = true → Breaks (layout ps last)) ∧
      GoodLayout ps last

/-- **Lexing does not depend on the layout.** -/
theorem lex_layout : ∀ (ps : List (List Char × Tok)) (last : List Char), GoodLayout ps last →
    lex (layout ps last) = some (ps.map Prod.snd)
  | [], last, h => by
      have := lexFrom_blank h []
      rw [List.append_nil] at this
      show lexFrom .idle last = _
      rw [this]; rfl
  | (f, t) :: ps, last, h => by
      have ih := lex_layout ps last h.2.2.2
      show lexFrom .idle (f ++ (t.text ++ layout ps last)) = _
      rw [lexFrom_blank h.1, lexFrom_tok t h.2.1 _ h.2.2.1]
      rw [show lexFrom .idle (layout ps last) = _ from ih]
      rfl

/-- Reading any layout of a problem gives the problem. -/
theorem parse_layout {ps : List (List Char × Tok)} {last : List Char} (h : GoodLayout ps last)
    {es : List Entry} (hes : ps.map Prod.snd = problemToks es) :
    parse (layout ps last) = some es := by
  rw [parse, lex_layout ps last h, hes, Option.bind_some, parse_iff]

/-! ## Printing -/

/-- The blank between two tokens of a printed problem. -/
def glue : Tok → Tok → List Char
  | .eq, _ | _, .eq | .ne, _ | _, .ne | .bar, _ | _, .bar => [' ']
  | _, _ => []

def fillers : Tok → List Tok → List (List Char × Tok)
  | _, [] => []
  | prev, t :: ts => (glue prev t, t) :: fillers t ts

/-- An entry after its first token. -/
def Entry.pieces (e : Entry) : List (List Char × Tok) :=
  ([], .lpar) :: ([], .lower e.name) :: ([], .comma) :: ([], .lower e.role.name) :: ([], .comma) ::
    (match bodyToks e.body ++ [.rpar, .dot] with
      | [] => []
      | b :: bs => ([' '], b) :: fillers b bs)

def piecesFrom : List Char → List Entry → List (List Char × Tok)
  | _, [] => []
  | f, e :: es => (f, .lower cnfName) :: (e.pieces ++ piecesFrom ['\n'] es)

/-- One entry per line. -/
def print (es : List Entry) : List Char := layout (piecesFrom [] es) (if es.isEmpty then [] else ['\n'])

def Entry.Valid (e : Entry) : Prop := ∀ t ∈ e.toks, t.Valid

theorem fillers_snd : ∀ (t : Tok) (ts : List Tok), (fillers t ts).map Prod.snd = ts
  | _, [] => rfl
  | _, t :: ts => by simp [fillers, fillers_snd t ts]

theorem pieces_snd (e : Entry) : .lower cnfName :: e.pieces.map Prod.snd = e.toks := by
  unfold Entry.pieces Entry.toks
  cases h : bodyToks e.body ++ [.rpar, .dot] with
  | nil => simp at h
  | cons b bs => simp [fillers_snd]

theorem piecesFrom_snd : ∀ (f : List Char) (es : List Entry),
    (piecesFrom f es).map Prod.snd = problemToks es
  | _, [] => rfl
  | f, e :: es => by
      simp only [piecesFrom, List.map_cons, List.map_append, piecesFrom_snd]
      rw [← List.cons_append, pieces_snd]; rfl

/-- No two names are neighbours. -/
def Apart : List Tok → Prop
  | [] => True
  | [_] => True
  | t :: u :: ts => (t.isName = true → u.isName = false) ∧ Apart (u :: ts)

theorem apart_append {k : Tok} (hk : k.isName = false) {ks : List Tok} (h : Apart (k :: ks)) :
    ∀ {ts : List Tok}, Apart ts → Apart (ts ++ k :: ks)
  | [], _ => h
  | [_], _ => ⟨fun _ => hk, h⟩
  | _ :: _ :: _, h' => ⟨h'.1, apart_append hk h h'.2⟩

theorem apart_punct {k : Tok} (hk : k.isName = false) {ks : List Tok} (h : Apart ks) :
    Apart (k :: ks) := by
  cases ks with
  | nil => trivial
  | cons u us => exact ⟨fun e => absurd (hk.symm.trans e) (by decide), h⟩

mutual
theorem apart_tm : ∀ t : Tm, Apart t.toks
  | .var _ => trivial
  | .app f [] => trivial
  | .app f (t :: ts) => by
      have := apart_more t ts
      simp only [Tm.toks, argToks]
      exact ⟨fun _ => rfl, apart_punct rfl this⟩
termination_by t => sizeOf t
theorem apart_more : ∀ (t : Tm) (ts : List Tm), Apart (t.toks ++ moreToks ts)
  | t, [] => apart_append (k := .rpar) (ks := []) rfl trivial (apart_tm t)
  | t, u :: us => by
      simp only [moreToks]
      exact apart_append (k := .comma) rfl (apart_punct rfl (apart_more u us)) (apart_tm t)
termination_by t ts => sizeOf t + sizeOf ts + 1
end

theorem apart_literal (l : Literal) : Apart l.toks := by
  cases l with
  | eq q a b =>
    cases q
    · exact apart_append (k := .ne) rfl (apart_punct rfl (apart_tm b)) (apart_tm a)
    · exact apart_append (k := .eq) rfl (apart_punct rfl (apart_tm b)) (apart_tm a)
  | rel q p args =>
    cases q
    · exact apart_punct rfl (apart_tm _)
    · exact apart_tm _

theorem apart_disj : ∀ (l : Literal) (ls : List Literal), Apart (disjToks l ls)
  | l, [] => apart_literal l
  | l, k :: ks => apart_append (k := .bar) rfl (apart_punct rfl (apart_disj k ks)) (apart_literal l)

theorem apart_body (ls : List Literal) : Apart (bodyToks ls) := by
  cases ls with
  | nil => trivial
  | cons l ls => exact apart_disj l ls

/-- The text of a token that is no name does not start with a word character. -/
theorem breaks_punct {t : Tok} (h : t.isName = false) (s : List Char) : Breaks (t.text ++ s) := by
  cases t with
  | lower _ => cases h
  | upper _ => cases h
  | dollar _ => cases h
  | _ => show isWord _ = false; decide

theorem good_fillers {last : List Char} (hl : Blank last) (hb : Breaks last)
    {rest : List (List Char × Tok)} (hr : GoodLayout rest last) (hbr : Breaks (layout rest last)) :
    ∀ (t : Tok) (ts : List Tok), Apart (t :: ts) → (∀ u ∈ t :: ts, u.Valid) → ∀ f, Blank f →
      GoodLayout ((f, t) :: (fillers t ts ++ rest)) last
  | t, [], _, hv, f, hf => ⟨hf, hv t List.mem_cons_self, fun _ => hbr, hr⟩
  | t, u :: ts, ha, hv, f, hf => by
      have hg : Blank (glue t u) := by
        unfold glue; split <;> first | exact .char (by decide) .nil | exact .nil
      refine ⟨hf, hv t List.mem_cons_self, fun hn => ?_,
        good_fillers hl hb hr hbr u ts ha.2 (fun v hv' => hv v (List.mem_cons_of_mem t hv')) _ hg⟩
      show Breaks (glue t u ++ (u.text ++ layout (fillers u ts ++ rest) last))
      have hu := ha.1 hn
      unfold glue
      split <;> first | (show isWord ' ' = false; decide) | exact breaks_punct hu _

theorem good_pieces {last : List Char} (hl : Blank last) (hb : Breaks last) (e : Entry)
    (he : e.Valid) {rest : List (List Char × Tok)} (hr : GoodLayout rest last)
    (hbr : Breaks (layout rest last)) {f : List Char} (hf : Blank f) :
    GoodLayout ((f, .lower cnfName) :: (e.pieces ++ rest)) last := by
  have valid : ∀ t ∈ e.toks, t.Valid := he
  unfold Entry.toks at valid
  unfold Entry.pieces
  have ab : Apart (bodyToks e.body ++ [.rpar, .dot]) :=
    apart_append (k := .rpar) (ks := [.dot]) rfl (apart_punct (ks := [.dot]) rfl trivial) (apart_body e.body)
  cases h : bodyToks e.body ++ [.rpar, .dot] with
  | nil => simp at h
  | cons b bs =>
    rw [h] at valid ab
    have body := good_fillers hl hb hr hbr b bs ab (fun u hu => valid u (by simp [List.mem_cons.mp hu]))
      [' '] (.char (by decide) .nil)
    exact ⟨hf, valid _ (by simp), fun _ => by show isWord '(' = false; decide, .nil, trivial, by simp [Tok.isName],
      .nil, valid _ (by simp), fun _ => by show isWord ',' = false; decide, .nil, trivial, by simp [Tok.isName],
      .nil, valid _ (by simp), fun _ => by show isWord ',' = false; decide, .nil, trivial, by simp [Tok.isName],
      body⟩

theorem good_problem : ∀ (es : List Entry), (∀ e ∈ es, e.Valid) → ∀ f, Blank f →
    GoodLayout (piecesFrom f es) ['\n'] ∧
      Breaks (layout (piecesFrom ['\n'] es) ['\n'])
  | [], _, _, _ => ⟨.char (by decide) .nil, by show isWord '\n' = false; decide⟩
  | e :: es, h, f, hf => by
      have ih := good_problem es (fun e' he => h e' (List.mem_cons_of_mem e he)) ['\n']
        (.char (by decide) .nil)
      refine ⟨good_pieces (.char (by decide) .nil) (by show isWord '\n' = false; decide) e
        (h e List.mem_cons_self) ih.1 ih.2 hf, ?_⟩
      show isWord '\n' = false; decide

/-- **Reading a printed problem gives the problem back.** -/
theorem parse_print {es : List Entry} (h : ∀ e ∈ es, e.Valid) : parse (print es) = some es := by
  apply parse_layout _ (piecesFrom_snd [] es)
  cases es with
  | nil => exact .nil
  | cons e es => exact (good_problem (e :: es) h [] .nil).1

/-- An executable form of validity. -/
def Tok.validB : Tok → Bool
  | .lower (c :: w) => isLow c && w.all isWord
  | .upper (c :: w) => isUp c && w.all isWord
  | .lower [] | .upper [] => false
  | .dollar w => w.all isWord
  | _ => true

theorem Tok.valid_of_check {t : Tok} (h : t.validB = true) : t.Valid := by
  cases t with
  | lower x =>
    cases x with
    | nil => cases h
    | cons c w =>
      simp only [Tok.validB, Bool.and_eq_true, List.all_eq_true] at h
      exact ⟨c, w, rfl, h.1, h.2⟩
  | upper x =>
    cases x with
    | nil => cases h
    | cons c w =>
      simp only [Tok.validB, Bool.and_eq_true, List.all_eq_true] at h
      exact ⟨c, w, rfl, h.1, h.2⟩
  | dollar x => simpa [Tok.validB, Tok.Valid] using h
  | _ => trivial

theorem parse_print_of_check {es : List Entry} (h : ((problemToks es).all Tok.validB) = true) :
    parse (print es) = some es := by
  apply parse_print
  intro e he t ht
  exact Tok.valid_of_check (List.all_eq_true.mp h t (List.mem_flatMap.mpr ⟨e, he, ht⟩))

/-! ## Saturation reports -/

/-- What a saturation report says. -/
structure Report where
  status : Name
  problem : Name
  clauses : List Entry
  updates : List (List Char)

def splitLines : List Char → List (List Char)
  | [] => [[]]
  | c :: cs =>
      if c = '\n' then [] :: splitLines cs
      else match splitLines cs with
        | [] => [[c]]
        | l :: ls => (c :: l) :: ls

def joinLines (ls : List (List Char)) : List Char := ls.flatMap (· ++ ['\n'])

/-- Remove a prefix. -/
def strip : List Char → List Char → Option (List Char)
  | [], s => some s
  | c :: p, d :: s => if c = d then strip p s else none
  | _ :: _, [] => none

theorem strip_sound : ∀ {p s r : List Char}, strip p s = some r → s = p ++ r
  | [], _, _, h => by cases h; rfl
  | c :: p, [], _, h => by cases h
  | c :: p, d :: s, r, h => by
      unfold strip at h
      split at h
      · next e => rw [e, strip_sound h]; rfl
      · cases h

abbrev markPrefix : List Char := ['%', ' ', 'S', 'Z', 'S', ' ']
abbrev statusPrefix : List Char := ['%', ' ', 'S', 'Z', 'S', ' ', 's', 't', 'a', 't', 'u', 's', ' ']
abbrev startSat : List Char :=
  ['%', ' ', 'S', 'Z', 'S', ' ', 'o', 'u', 't', 'p', 'u', 't', ' ', 's', 't', 'a', 'r', 't', ' ',
   'S', 'a', 't', 'u', 'r', 'a', 't', 'i', 'o', 'n', '.']
abbrev endSat : List Char :=
  ['%', ' ', 'S', 'Z', 'S', ' ', 'o', 'u', 't', 'p', 'u', 't', ' ', 'e', 'n', 'd', ' ',
   'S', 'a', 't', 'u', 'r', 'a', 't', 'i', 'o', 'n', '.']
abbrev updatesName : List Char :=
  ['D', 'e', 'f', 'i', 'n', 'i', 't', 'i', 'o', 'n', 's', ' ', 'a', 'n', 'd', ' ',
   'M', 'o', 'd', 'e', 'l', ' ', 'U', 'p', 'd', 'a', 't', 'e', 's', '.']
abbrev startUpdates : List Char :=
  ['%', ' ', 'S', 'Z', 'S', ' ', 'o', 'u', 't', 'p', 'u', 't', ' ', 's', 't', 'a', 'r', 't', ' '] ++
    updatesName
abbrev endUpdates : List Char :=
  ['%', ' ', 'S', 'Z', 'S', ' ', 'o', 'u', 't', 'p', 'u', 't', ' ', 'e', 'n', 'd', ' '] ++ updatesName

def isMark (l : List Char) : Bool := (strip markPrefix l).isSome
def isRemark (l : List Char) : Bool := (l.isEmpty || l.head? == some '%') && !isMark l

/-- Characters of a problem name in a status line, such as `GRP001-1`. -/
def isNameChar (c : Char) : Bool := isWord c || c == '-' || c == '+' || c == '=' || c == '^' || c == '.'

/-- The status line `% SZS status S for P`. -/
def readStatus (l : List Char) : Option (Name × Name) :=
  match strip statusPrefix l with
  | none => none
  | some r =>
      match strip [' ', 'f', 'o', 'r', ' '] (r.dropWhile isWord) with
      | some q => if q.all isNameChar && !q.isEmpty then some (r.takeWhile isWord, q) else none
      | none => none

/-- Cut a list at the first element equal to `x`. -/
def cut {α : Type} [DecidableEq α] (x : α) : List α → Option (List α × List α)
  | [] => none
  | y :: ys => if y = x then some ([], ys) else (cut x ys).map fun r => (y :: r.1, r.2)

theorem cut_sound {α : Type} [DecidableEq α] {x : α} : ∀ {l a b : List α},
    cut x l = some (a, b) → l = a ++ x :: b ∧ x ∉ a
  | [], _, _, h => by cases h
  | y :: ys, a, b, h => by
      unfold cut at h
      split at h
      · next e => cases h; exact ⟨by rw [e]; rfl, by simp⟩
      · next e =>
        cases hc : cut x ys with
        | none => rw [hc] at h; cases h
        | some r =>
          obtain ⟨a', b'⟩ := r
          rw [hc] at h
          simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
          obtain ⟨rfl, rfl⟩ := h
          obtain ⟨h1, h2⟩ := cut_sound hc
          exact ⟨by rw [h1]; rfl, by simp [h2, Ne.symm e]⟩

/-- Exactly one status line, then one saturation, then one block of definitions and model updates.
All other lines outside the blocks are remarks; markers inside a block are refused. -/
def readReport (s : List Char) : Option Report :=
  match cut startSat (splitLines s) with
  | none => none
  | some (pre, r1) =>
    match cut endSat r1 with
    | some (body, l :: r2) =>
      if l = startUpdates then
        match cut endUpdates r2 with
        | some (updates, post) =>
          match pre.filter fun l => !isRemark l with
          | [st] =>
            match readStatus st, parse (joinLines body) with
            | some (status, problem), some clauses =>
              if (body ++ updates).all (fun l => !isMark l) && post.all isRemark then
                some ⟨status, problem, clauses, updates⟩
              else none
            | _, _ => none
          | _ => none
        | none => none
      else none
    | _ => none

/-- A successful reading determines the shape of the whole text. -/
theorem readReport_sound {s : List Char} {r : Report} (h : readReport s = some r) :
    ∃ pre st body post, splitLines s = pre ++ startSat :: (body ++ endSat :: startUpdates ::
        (r.updates ++ endUpdates :: post)) ∧
      pre.filter (fun l => !isRemark l) = [st] ∧ readStatus st = some (r.status, r.problem) ∧
      parse (joinLines body) = some r.clauses ∧
      (∀ l ∈ body ++ r.updates, isMark l = false) ∧ ∀ l ∈ post, isRemark l = true := by
  unfold readReport at h
  split at h
  · cases h
  · next pre r1 h1 =>
    split at h
    · next body l r2 h2 =>
      split at h
      · next hl =>
        split at h
        · next updates post h3 =>
          split at h
          · next st h4 =>
            split at h
            · next status problem clauses h5 h6 =>
              split at h
              · next h7 =>
                cases h
                simp only [Bool.and_eq_true, List.all_eq_true, Bool.not_eq_true'] at h7
                refine ⟨pre, st, body, post, ?_, h4, h5, h6, h7.1, h7.2⟩
                rw [(cut_sound h1).1, (cut_sound h2).1, hl, (cut_sound h3).1]
              · cases h
            · cases h
          · cases h
        · cases h
      · cases h
    · cases h

#print axioms parse_iff
#print axioms lex_layout
#print axioms parse_print
#print axioms readReport_sound

end Mettapedia.Tools.Formats.SaturatedModels.ClauseText
