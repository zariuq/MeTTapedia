module

public import Mettapedia.GSLT.Compilation.Correctness.ModuleReadings
public import Std.Data.HashSet

/-!
# What a grammar can go on with

A leftmost derivation reads its text from left to right. It replaces the
category that comes next by the items of one of its productions, or it
reads one code. The grammar can go on with a code after a text when some
leftmost derivation reads the text and then the code. Every code of a
sentence is of this kind.

A category that begins with itself has infinitely many leftmost
derivations, so they are not listed. An item is a production begun after
some part of the text, with what is still to come of it. The valid items
of a text are the least set closed under four rules, and they decide what
the grammar can go on with. A worklist computes them, one text position
after the other.

## References

* J. Earley, An efficient context-free parsing algorithm, 1970.
* S. M. Shieber, Y. Schabes and F. C. N. Pereira, Principles and
  implementation of deductive parsing, 1995.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.LanguageDef.ModuleSource.ContextualLexer

open Mettapedia.GSLT.Parsing
open ClassAwareParserPackCorrespondence ParserProfileSemantics PresentationExprSemantics

variable (profile : ParserProfileLayer) (plan : CompiledParserPackPlan)

/-- A terminal reads a code. No code is the end of the text. -/
def reads : TerminalMatcher → Nat → Bool
  | .any, _ => true
  | .eof, _ => false
  | .char d, c => d == c
  | .class name, c => profile.classAccepts? name c == some true

/-- A terminal reads a code by itself, and so does a category of tokens. -/
def takes : PackItem → Nat → Bool
  | .terminal m, c => reads profile m c
  | .nonterminal sort, c =>
    plan.lexical.productions.any fun q => q.resultSort == sort && reads profile q.matcher c

/-! ## Leftmost derivations -/

/-- A leftmost derivation has read the codes `u`, the last of them first,
and `rest` is still to come. -/
inductive Leftmost : List Nat → List PackItem → Prop
  | start : Leftmost [] [.nonterminal plan.lexical.startSort]
  | expand {u : List Nat} {p : CompiledStructuralProduction} {rest : List PackItem} :
      Leftmost u (.nonterminal p.resultSort :: rest) → p ∈ plan.structural →
      Leftmost u (p.items ++ rest)
  | read {u : List Nat} {x : PackItem} {c : Nat} {rest : List PackItem} :
      Leftmost u (x :: rest) → takes profile plan x c = true → Leftmost (c :: u) rest

/-- The grammar can go on with `c` after `u`, whose last code is first. -/
def GoesOn (u : List Nat) (c : Nat) : Prop := ∃ rest, Leftmost profile plan (c :: u) rest

variable {profile plan}

theorem goesOn_iff {u : List Nat} {c : Nat} :
    GoesOn profile plan u c ↔
      ∃ x rest, Leftmost profile plan u (x :: rest) ∧ takes profile plan x c = true := by
  constructor
  · rintro ⟨rest, h⟩
    generalize eq : c :: u = w at h
    induction h with
    | start => cases eq
    | expand _ _ ih => exact ih eq
    | read h t _ => cases eq; exact ⟨_, _, h, t⟩
  · rintro ⟨_, rest, h, t⟩
    exact ⟨rest, h.read t⟩

/-- The codes of a text up to a position, the last of them first. -/
def before (input : List Nat) (i : Nat) : List Nat := (input.take i).reverse

theorem before_succ {input : List Nat} {i c : Nat} (h : input[i]? = some c) :
    before input (i + 1) = c :: before input i := by
  simp [before, List.take_add_one, h]

theorem matched_one {input : List Nat} {m : TerminalMatcher} {i k : Nat} (ordinary : m ≠ .eof)
    (h : TerminalMatchesAt profile input m i k) :
    k = i + 1 ∧ ∃ c, input[i]? = some c ∧ reads profile m c = true := by
  cases h with
  | any lookup => exact ⟨rfl, _, lookup, rfl⟩
  | eof => exact absurd rfl ordinary
  | char lookup => exact ⟨rfl, _, lookup, by simp [reads]⟩
  | classMember lookup evidence => exact ⟨rfl, _, lookup, by simpa [reads, ParserProfileLayer.ClassEvidence] using evidence⟩

/-- No production mentions the end of the text. Only the entry of a parser does. -/
structure Endless (plan : CompiledParserPackPlan) : Prop where
  items : ∀ p ∈ plan.structural, PackItem.terminal .eof ∉ p.items
  tokens : ∀ q ∈ plan.lexical.productions, q.matcher ≠ .eof

theorem endless_of_compilation {literal : String → Option (List Nat)}
    {rules : List LanguageDefSyntaxCompiler.CompiledRule}
    (compiled : compileParserPackPlan? literal profile rules = some plan) : Endless plan := by
  have agreement := ParserPackPlanAgreement.of_compilation compiled
  constructor
  · intro p hp
    obtain ⟨n, h, rfl⟩ := List.getElem_of_mem hp
    let view := agreement.structuralRuleViewAtPosition n
      (agreement.structuralCompilation.sourceValid n h) h
    have ordinary := view.itemCompilation.no_eof
    rwa [← view.items_exact] at ordinary
  · intro q hq
    rw [agreement.lexical_exact, compileLexicalPack_productions] at hq
    obtain ⟨state, _, rfl⟩ := List.mem_map.mp hq
    simp [compileLexicalState]

/-- Reading one tree of a sentence from left to right is part of a leftmost
derivation, and so is reading any beginning of it. -/
theorem passes (endless : Endless plan) {input : List Nat} {sort : String} {i k : Nat} {tree : CST}
    (d : ParserPackDerivesAt profile plan input sort i k tree) :
    ∀ rest, Leftmost profile plan (before input i) (.nonterminal sort :: rest) →
      Leftmost profile plan (before input k) rest ∧
        ∀ q, i ≤ q → q ≤ k → ∃ r, Leftmost profile plan (before input q) r := by
  refine ParserPackDerivesAt.rec
    (motive_1 := fun sort i k _ _ => ∀ rest,
      Leftmost profile plan (before input i) (.nonterminal sort :: rest) →
        Leftmost profile plan (before input k) rest ∧
          ∀ q, i ≤ q → q ≤ k → ∃ r, Leftmost profile plan (before input q) r)
    (motive_2 := fun items i k _ _ => PackItem.terminal .eof ∉ items → ∀ rest,
      Leftmost profile plan (before input i) (items ++ rest) →
        Leftmost profile plan (before input k) rest ∧
          ∀ q, i ≤ q → q ≤ k → ∃ r, Leftmost profile plan (before input q) r)
    ?_ ?_ ?_ ?_ ?_ d <;> clear d
  · intro i k n valid m sort _ _ matcher category _ matched rest h
    obtain ⟨rfl, c, lookup, ok⟩ := matched_one
      (matcher ▸ endless.tokens _ (List.get_mem _ ⟨n, valid⟩)) matched.val
    have next : Leftmost profile plan (before input (i + 1)) rest := by
      rw [before_succ lookup]
      exact h.read (List.any_eq_true.mpr
        ⟨_, List.get_mem _ ⟨n, valid⟩, by rw [category, matcher, ok, beq_self_eq_true, Bool.and_true]⟩)
    refine ⟨next, fun q low high => ?_⟩
    obtain rfl | rfl : q = i ∨ q = i + 1 := by omega
    · exact ⟨_, h⟩
    · exact ⟨_, next⟩
  · intro i k _ n valid sort _ category _ _ ih rest h
    have here := List.get_mem plan.structural ⟨n, valid⟩
    exact ih (endless.items _ here) rest (.expand (category ▸ h) here)
  · intro i _ rest h
    refine ⟨h, fun q low high => ⟨rest, ?_⟩⟩
    obtain rfl : q = i := by omega
    exact h
  · intro m i j items k _ matched _ ih ordinary rest h
    obtain ⟨rfl, c, lookup, ok⟩ := matched_one (by rintro rfl; simp at ordinary) matched
    have next : Leftmost profile plan (before input (i + 1)) (items ++ rest) := by
      rw [before_succ lookup]
      exact h.read ok
    obtain ⟨last, between⟩ := ih (fun e => ordinary (List.mem_cons_of_mem _ e)) rest next
    refine ⟨last, fun q low high => ?_⟩
    obtain rfl | more : q = i ∨ i + 1 ≤ q := by omega
    · exact ⟨_, h⟩
    · exact between q more high
  · intro sort i j tree items k _ _ _ first ih ordinary rest h
    obtain ⟨next, front⟩ := first _ h
    obtain ⟨last, back⟩ := ih (fun e => ordinary (List.mem_cons_of_mem _ e)) rest next
    refine ⟨last, fun q low high => ?_⟩
    rcases Nat.le_total q j with near | far
    · exact front q low near
    · exact back q far high

/-- After every beginning of a sentence the grammar can go on with the code
that follows in it. -/
theorem goesOn_of_sentence (endless : Endless plan) {input : List Nat} {tree : CST}
    (d : Nonempty (ParserPackRootDerives profile plan input tree)) {u v : List Nat} {c : Nat}
    (split : input = u ++ c :: v) : GoesOn profile plan u.reverse c := by
  obtain ⟨d⟩ := d
  obtain ⟨_, between⟩ := passes endless d [] Leftmost.start
  obtain ⟨rest, h⟩ := between (u.length + 1) (Nat.zero_le _) (by subst split; simp)
  refine ⟨rest, ?_⟩
  subst split
  simpa [before, List.take_append, List.take_of_length_le (Nat.le_succ u.length)] using h

/-! ## Valid items -/

/-- A production of `sort`, begun after `origin` codes, of which `rest` is
still to come. The item without a category is the entry. -/
structure Item where
  sort : Option String
  rest : List PackItem
  origin : Nat
  deriving DecidableEq

instance : Hashable Item :=
  ⟨fun x => mixHash (hash x.sort) (mixHash (hash x.rest.length) (hash x.origin))⟩

variable (plan) in
def entry : Item := ⟨none, [.nonterminal plan.lexical.startSort], 0⟩

variable (profile plan) in
/-- The items valid after the codes `u`, the last of them first. -/
inductive Valid : List Nat → Item → Prop
  | start : Valid [] (entry plan)
  | predict {u : List Nat} {A : Option String} {rest : List PackItem} {j : Nat}
      {p : CompiledStructuralProduction} :
      Valid u ⟨A, .nonterminal p.resultSort :: rest, j⟩ → p ∈ plan.structural →
      Valid u ⟨some p.resultSort, p.items, u.length⟩
  | read {u : List Nat} {A : Option String} {x : PackItem} {rest : List PackItem} {j c : Nat} :
      Valid u ⟨A, x :: rest, j⟩ → takes profile plan x c = true → Valid (c :: u) ⟨A, rest, j⟩
  | complete {u v : List Nat} {A : Option String} {B : String} {rest : List PackItem} {j : Nat} :
      v <:+ u → Valid v ⟨A, .nonterminal B :: rest, j⟩ → Valid u ⟨some B, [], v.length⟩ →
      Valid u ⟨A, rest, j⟩

theorem suffix_unique {α : Type} {u v w : List α} (hv : v <:+ u) (hw : w <:+ u)
    (same : v.length = w.length) : v = w :=
  (List.suffix_of_suffix_length_le hv hw same.le).eq_of_length same

/-- What an item says about leftmost derivations: one of them has reached
the category of the item, and each that has reached it can read on to what
is still to come of the item. -/
def Item.Reached (profile : ParserProfileLayer) (plan : CompiledParserPackPlan)
    (u : List Nat) (x : Item) : Prop :=
  match x.sort with
  | none => Leftmost profile plan u x.rest
  | some B => ∃ v, v <:+ u ∧ v.length = x.origin ∧
      (∃ more, Leftmost profile plan v (.nonterminal B :: more)) ∧
      ∀ more, Leftmost profile plan v (.nonterminal B :: more) →
        Leftmost profile plan u (x.rest ++ more)

theorem Item.Reached.leftmost {u : List Nat} {x : Item} (h : x.Reached profile plan u) :
    ∃ more, Leftmost profile plan u (x.rest ++ more) := by
  obtain ⟨_ | B, rest, j⟩ := x
  · exact ⟨[], by simpa [Reached] using h⟩
  · obtain ⟨_, _, _, ⟨more, reached⟩, on⟩ := h
    exact ⟨more, on more reached⟩

theorem Valid.reached {u : List Nat} {x : Item} (h : Valid profile plan u x) :
    x.Reached profile plan u := by
  induction h with
  | start => exact .start
  | @predict u _ _ _ p _ hp ih =>
    obtain ⟨more, h⟩ := ih.leftmost
    exact ⟨u, List.suffix_rfl, rfl, ⟨_, h⟩, fun _ h => h.expand hp⟩
  | @read u A x rest j c _ t ih =>
    cases A with
    | none => exact Leftmost.read ih t
    | some B =>
      obtain ⟨v, inside, len, reached, on⟩ := ih
      exact ⟨v, inside.trans (List.suffix_cons _ _), len, reached, fun more h => (on more h).read t⟩
  | @complete u v A B rest j inside _ _ first last =>
    obtain ⟨w, within, len, _, on⟩ := last
    obtain rfl := suffix_unique within inside len
    cases A with
    | none => exact on rest first
    | some A =>
      obtain ⟨w', inside', len', reached, more⟩ := first
      exact ⟨w', inside'.trans inside, len', reached, fun tail h => on _ (more tail h)⟩

/-- After `v` an item waits for `B`, and `more` comes after it in all. -/
inductive Waits (profile : ParserProfileLayer) (plan : CompiledParserPackPlan) :
    List Nat → String → List PackItem → Prop
  | entry {v : List Nat} {B : String} {rest : List PackItem} {j : Nat} :
      Valid profile plan v ⟨none, .nonterminal B :: rest, j⟩ → Waits profile plan v B rest
  | inside {v w : List Nat} {A B : String} {rest more : List PackItem} :
      w <:+ v → Valid profile plan v ⟨some A, .nonterminal B :: rest, w.length⟩ →
      Waits profile plan w A more → Waits profile plan v B (rest ++ more)

/-- What comes after an item in a leftmost derivation. -/
def Item.Followed (profile : ParserProfileLayer) (plan : CompiledParserPackPlan)
    (u : List Nat) (x : Item) (more : List PackItem) : Prop :=
  match x.sort with
  | none => more = []
  | some B => ∃ v, v <:+ u ∧ v.length = x.origin ∧ Waits profile plan v B more

theorem Item.Followed.waits {u : List Nat} {A : Option String} {B : String} {rest more : List PackItem}
    {j : Nat} (h : Valid profile plan u ⟨A, .nonterminal B :: rest, j⟩)
    (after : Item.Followed profile plan u ⟨A, .nonterminal B :: rest, j⟩ more) :
    Waits profile plan u B (rest ++ more) := by
  cases A with
  | none =>
    obtain rfl : more = [] := after
    simpa using Waits.entry h
  | some A =>
    obtain ⟨v, inside, rfl, outer⟩ := after
    exact .inside inside h outer

/-- When a production is finished, the item that comes next is found in one
of the productions around it. -/
theorem Waits.next {v : List Nat} {B : String} {more : List PackItem} (h : Waits profile plan v B more) :
    ∀ {u : List Nat} {x : PackItem} {tail : List PackItem}, v <:+ u →
      Valid profile plan u ⟨some B, [], v.length⟩ → more = x :: tail →
      ∃ A rest j rem, Valid profile plan u ⟨A, x :: rest, j⟩ ∧ tail = rest ++ rem ∧
        Item.Followed profile plan u ⟨A, rest, j⟩ rem := by
  induction h with
  | entry waiting =>
    rintro u x tail inside finished rfl
    exact ⟨none, tail, _, [], .complete inside waiting finished, by simp, rfl⟩
  | @inside v w A B rest more within waiting outer ih =>
    intro u x tail inside finished eq
    have passed := Valid.complete inside waiting finished
    cases rest with
    | nil => exact ih (within.trans inside) passed (by simpa using eq)
    | cons y rest =>
      obtain ⟨rfl, rfl⟩ := List.cons.inj eq
      exact ⟨some A, rest, _, more, passed, rfl, w, within.trans inside, rfl, outer⟩

theorem Valid.next {u : List Nat} {y : Item} {rem : List PackItem} {x : PackItem} {tail : List PackItem}
    (here : Valid profile plan u y) (after : y.Followed profile plan u rem)
    (eq : y.rest ++ rem = x :: tail) :
    ∃ A rest j rem, Valid profile plan u ⟨A, x :: rest, j⟩ ∧ tail = rest ++ rem ∧
      Item.Followed profile plan u ⟨A, rest, j⟩ rem := by
  obtain ⟨A, items, j⟩ := y
  cases items with
  | cons y rest =>
    obtain ⟨rfl, rfl⟩ := List.cons.inj eq
    exact ⟨A, rest, j, rem, here, rfl, after⟩
  | nil =>
    cases A with
    | none =>
      obtain rfl : rem = [] := after
      cases eq
    | some B =>
      obtain ⟨v, inside, rfl, outer⟩ := after
      exact outer.next inside here (by simpa using eq)

/-- What is still to come in a leftmost derivation is the rest of a valid
item and what comes after that item. -/
theorem Leftmost.followed {u : List Nat} {items : List PackItem} (h : Leftmost profile plan u items) :
    ∃ y : Item, ∃ rem, Valid profile plan u y ∧ items = y.rest ++ rem ∧ y.Followed profile plan u rem := by
  induction h with
  | start => exact ⟨entry plan, [], .start, by simp [entry], rfl⟩
  | @expand u p rest _ hp ih =>
    obtain ⟨y, rem, here, eq, after⟩ := ih
    obtain ⟨A, more, j, rem, here, rfl, after⟩ := here.next after eq.symm
    exact ⟨⟨some p.resultSort, p.items, u.length⟩, more ++ rem, here.predict hp, rfl,
      u, List.suffix_rfl, rfl, Item.Followed.waits here after⟩
  | @read u x c rest _ t ih =>
    obtain ⟨y, rem, here, eq, after⟩ := ih
    obtain ⟨A, more, j, rem, here, rfl, after⟩ := here.next after eq.symm
    refine ⟨⟨A, more, j⟩, rem, here.read t, rfl, ?_⟩
    cases A with
    | none => exact after
    | some B =>
      obtain ⟨v, inside, len, outer⟩ := after
      exact ⟨v, inside.trans (List.suffix_cons _ _), len, outer⟩

/-- The valid items decide what the grammar can go on with. -/
theorem goesOn_iff_valid {u : List Nat} {c : Nat} :
    GoesOn profile plan u c ↔
      ∃ A x rest j, Valid profile plan u ⟨A, x :: rest, j⟩ ∧ takes profile plan x c = true := by
  rw [goesOn_iff]
  constructor
  · rintro ⟨x, _, h, t⟩
    obtain ⟨_, _, here, eq, after⟩ := h.followed
    obtain ⟨A, rest, j, _, here, _⟩ := here.next after eq.symm
    exact ⟨A, x, rest, j, here, t⟩
  · rintro ⟨A, x, rest, j, h, t⟩
    obtain ⟨more, on⟩ := h.reached.leftmost
    exact ⟨x, rest ++ more, on, t⟩

/-! ## Computing the valid items -/

section Closure

variable {α : Type} [DecidableEq α] [Hashable α]

/-- Close a list under consequences. `next found x` lists what follows from
`x` and the elements found so far. Each element is worked on once. -/
def close (next : List α → α → List α) :
    Nat → Std.HashSet α → List α → List α → Option (List α)
  | _, _, found, [] => some found
  | 0, _, _, _ :: _ => none
  | n + 1, seen, found, x :: work =>
    if x ∈ seen then close next n seen found work
    else close next n (seen.insert x) (x :: found) (next (x :: found) x ++ work)

variable {next : List α → α → List α} {n : Nat} {seen : Std.HashSet α} {found work all : List α}

theorem close_sound {P : α → Prop}
    (step : ∀ found x, x ∈ found → (∀ y ∈ found, P y) → ∀ z ∈ next found x, P z)
    (h : close next n seen found work = some all)
    (old : ∀ x ∈ found, P x) (new : ∀ x ∈ work, P x) : ∀ x ∈ all, P x := by
  induction n generalizing seen found work with
  | zero =>
    cases work with
    | nil => simp only [close, Option.some.injEq] at h; exact h ▸ old
    | cons => simp [close] at h
  | succ n ih =>
    cases work with
    | nil => simp only [close, Option.some.injEq] at h; exact h ▸ old
    | cons x work =>
      obtain ⟨here, rest⟩ := List.forall_mem_cons.mp new
      rw [close] at h
      split at h
      · exact ih h old rest
      · have both : ∀ y ∈ x :: found, P y := List.forall_mem_cons.mpr ⟨here, old⟩
        exact ih h both fun y hy => (List.mem_append.mp hy).elim
          (step _ _ List.mem_cons_self both y) (rest y)

/-- The closed list contains the work. Of any two of its elements, the one
found later was worked on when both had been found. -/
theorem close_complete (h : close next n seen found work = some all)
    (same : ∀ x, x ∈ seen ↔ x ∈ found)
    (linked : ∀ x ∈ found, ∀ y ∈ found, ∃ d, x ∈ d ∧ y ∈ d ∧
      ((∀ z ∈ next d x, z ∈ found ∨ z ∈ work) ∨ ∀ z ∈ next d y, z ∈ found ∨ z ∈ work)) :
    (∀ x, x ∈ found ∨ x ∈ work → x ∈ all) ∧
      ∀ x ∈ all, ∀ y ∈ all, ∃ d, x ∈ d ∧ y ∈ d ∧
        ((∀ z ∈ next d x, z ∈ all) ∨ ∀ z ∈ next d y, z ∈ all) := by
  induction n generalizing seen found work with
  | zero =>
    cases work with
    | nil =>
      simp only [close, Option.some.injEq] at h
      subst h
      exact ⟨by simp, by simpa using linked⟩
    | cons => simp [close] at h
  | succ n ih =>
    cases work with
    | nil =>
      simp only [close, Option.some.injEq] at h
      subst h
      exact ⟨by simp, by simpa using linked⟩
    | cons x work =>
      rw [close] at h
      split at h
      · rename_i old
        have here := (same x).mp old
        have drop : ∀ z, z ∈ found ∨ z ∈ x :: work → z ∈ found ∨ z ∈ work := by
          rintro z (h | h)
          · exact .inl h
          · rcases List.mem_cons.mp h with rfl | h
            · exact .inl here
            · exact .inr h
        obtain ⟨inside, closed⟩ := ih h same fun a ha b hb => by
          obtain ⟨d, u, v, w⟩ := linked a ha b hb
          exact ⟨d, u, v, w.imp (fun w z hz => drop z (w z hz)) fun w z hz => drop z (w z hz)⟩
        exact ⟨fun z hz => inside z (drop z hz), closed⟩
      · have move : ∀ z, z ∈ found ∨ z ∈ x :: work →
            z ∈ x :: found ∨ z ∈ next (x :: found) x ++ work := by
          rintro z (h | h)
          · exact .inl (List.mem_cons_of_mem _ h)
          · rcases List.mem_cons.mp h with rfl | h
            · exact .inl List.mem_cons_self
            · exact .inr (List.mem_append_right _ h)
        have fresh : ∀ z ∈ next (x :: found) x, z ∈ x :: found ∨ z ∈ next (x :: found) x ++ work :=
          fun z hz => .inr (List.mem_append_left _ hz)
        obtain ⟨inside, closed⟩ := ih h
          (fun y => by
            rw [Std.HashSet.mem_insert, List.mem_cons, beq_iff_eq, same y]
            exact or_congr_left eq_comm) fun a ha b hb => by
            rcases List.mem_cons.mp ha with rfl | ha'
            · exact ⟨_, List.mem_cons_self, hb, .inl fresh⟩
            rcases List.mem_cons.mp hb with rfl | hb'
            · exact ⟨_, ha, List.mem_cons_self, .inr fresh⟩
            obtain ⟨d, u, v, w⟩ := linked a ha' b hb'
            exact ⟨d, u, v, w.imp (fun w z hz => move z (w z hz)) fun w z hz => move z (w z hz)⟩
        exact ⟨fun z hz => inside z (move z hz), closed⟩

/-- A larger budget gives the same list. -/
theorem close_mono (h : close next n seen found work = some all) {m : Nat} (le : n ≤ m) :
    close next m seen found work = some all := by
  induction n generalizing m seen found work with
  | zero =>
    cases work with
    | nil => cases m <;> simpa [close] using h
    | cons => simp [close] at h
  | succ n ih =>
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' (Nat.one_le_of_lt le)
    cases work with
    | nil => simpa [close] using h
    | cons x work =>
      rw [close] at h ⊢
      split at h <;> rename_i old
      · rw [ite_eq_left old]
        exact ih h (by omega)
      · rw [ite_eq_right old]
        exact ih h (by omega)

/-- If only finitely many elements can follow, some budget is enough. -/
theorem close_finishes {P : α → Prop} (finite : {x | P x}.Finite)
    (step : ∀ found x, x ∈ found → (∀ y ∈ found, P y) → ∀ z ∈ next found x, P z)
    (same : ∀ x, x ∈ seen ↔ x ∈ found) (old : ∀ x ∈ found, P x) (new : ∀ x ∈ work, P x) :
    ∃ n, (close next n seen found work).isSome := by
  induction size : (finite.toFinset \ found.toFinset).card using Nat.strong_induction_on
    generalizing seen found work with
  | _ k smaller =>
    induction work with
    | nil => exact ⟨0, by simp [close]⟩
    | cons x work shorter =>
      obtain ⟨here, rest⟩ := List.forall_mem_cons.mp new
      by_cases known : x ∈ seen
      · obtain ⟨n, h⟩ := shorter rest
        exact ⟨n + 1, by rw [close, ite_eq_left known]; exact h⟩
      · have fresh : x ∈ finite.toFinset \ found.toFinset := by
          simp [here, ← same, known]
        have less : (finite.toFinset \ (x :: found).toFinset).card < k := by
          rw [← size]
          refine Finset.card_lt_card (Finset.ssubset_iff_of_subset ?_ |>.mpr ⟨x, fresh, by simp⟩)
          exact Finset.sdiff_subset_sdiff subset_rfl (by simp)
        have both : ∀ y ∈ x :: found, P y := List.forall_mem_cons.mpr ⟨here, old⟩
        obtain ⟨n, h⟩ := smaller _ less (seen := seen.insert x) (found := x :: found)
          (work := next (x :: found) x ++ work)
          (fun y => by
            rw [Std.HashSet.mem_insert, List.mem_cons, beq_iff_eq, same y]
            exact or_congr_left eq_comm) both
          (fun y hy => (List.mem_append.mp hy).elim
            (step _ _ List.mem_cons_self both y) (rest y)) rfl
        exact ⟨n + 1, by rw [close, ite_eq_right known]; exact h⟩

end Closure

/-- What is still to come of an item once a category has been passed over. -/
def Item.past (B : String) (x : Item) : Option Item :=
  match x.rest with
  | .nonterminal C :: rest => if C = B then some ⟨x.sort, rest, x.origin⟩ else none
  | _ => none

theorem Item.past_iff {B : String} {x y : Item} :
    x.past B = some y ↔ x = ⟨y.sort, .nonterminal B :: y.rest, y.origin⟩ := by
  obtain ⟨A, rest, j⟩ := x
  obtain ⟨A', rest', j'⟩ := y
  rcases rest with _ | ⟨_ | C, rest⟩ <;> simp [past]
  tauto

variable (profile plan) in
/-- What is still to come of an item once a code has been read. -/
def Item.after (c : Nat) (x : Item) : Option Item :=
  match x.rest with
  | [] => none
  | y :: rest => if takes profile plan y c then some ⟨x.sort, rest, x.origin⟩ else none

theorem Item.after_iff {c : Nat} {x y : Item} :
    x.after profile plan c = some y ↔
      ∃ z, x = ⟨y.sort, z :: y.rest, y.origin⟩ ∧ takes profile plan z c = true := by
  obtain ⟨A, rest, j⟩ := x
  obtain ⟨A', rest', j'⟩ := y
  rcases rest with _ | ⟨z, rest⟩ <;> simp [after]
  aesop

/-- The productions of each category. -/
def index (ps : List CompiledStructuralProduction) :
    Std.HashMap String (List CompiledStructuralProduction) :=
  ps.foldr (fun p m => m.insert p.resultSort (p :: m.getD p.resultSort [])) ∅

theorem mem_index {ps : List CompiledStructuralProduction} {p : CompiledStructuralProduction}
    {B : String} : p ∈ (index ps).getD B [] ↔ p ∈ ps ∧ p.resultSort = B := by
  induction ps with
  | nil => simp [index]
  | cons a ps ih =>
    change p ∈ ((index ps).insert a.resultSort (a :: (index ps).getD a.resultSort [])).getD B [] ↔ _
    rw [Std.HashMap.getD_insert]
    split
    · rename_i same
      obtain rfl : a.resultSort = B := by simpa using same
      simp only [List.mem_cons, ih]
      constructor
      · rintro (rfl | h)
        · exact ⟨.inl rfl, rfl⟩
        · exact ⟨.inr h.1, h.2⟩
      · rintro ⟨rfl | h, eq⟩
        · exact .inl rfl
        · exact .inr ⟨h, eq⟩
    · rename_i other
      rw [ih, List.mem_cons]
      refine ⟨fun h => ⟨.inr h.1, h.2⟩, ?_⟩
      rintro ⟨rfl | h, eq⟩
      · exact absurd (by simp [eq]) other
      · exact ⟨h, eq⟩

/-- What follows from an item and the items found so far at the same
position. The valid items of the earlier positions are known. -/
def consequences (rules : Std.HashMap String (List CompiledStructuralProduction))
    (earlier : Array (List Item)) (found : List Item) (x : Item) : List Item :=
  match x.rest, x.sort with
  | .nonterminal B :: rest, A =>
    (rules.getD B []).map (fun p => ⟨some B, p.items, earlier.size⟩) ++
      if ⟨some B, [], earlier.size⟩ ∈ found then [⟨A, rest, x.origin⟩] else []
  | [], some B =>
    (if x.origin = earlier.size then found else earlier[x.origin]?.getD []).filterMap (·.past B)
  | _, _ => []

variable (profile plan) in
/-- The valid items at each earlier position. -/
def Columns (earlier : Array (List Item)) (u : List Nat) : Prop :=
  earlier.size = u.length ∧ ∀ v, v <:+ u → v.length < u.length →
    ∀ x, x ∈ earlier[v.length]?.getD [] ↔ Valid profile plan v x

variable (profile plan) in
/-- The items a position begins with: the entry, or what the last code read. -/
def Begins : List Nat → Item → Prop
  | [], x => x = entry plan
  | c :: u, x => ∃ y, Valid profile plan u y ∧ y.after profile plan c = some x

/-- What follows from valid items is valid. -/
theorem consequences_valid {earlier : Array (List Item)} {u : List Nat}
    (columns : Columns profile plan earlier u) (found : List Item) (x : Item) (here : x ∈ found)
    (valid : ∀ y ∈ found, Valid profile plan u y) :
    ∀ z ∈ consequences (index plan.structural) earlier found x, Valid profile plan u z := by
  obtain ⟨size, column⟩ := columns
  obtain ⟨A, rest, j⟩ := x
  intro z hz
  have mine := valid _ here
  rcases rest with _ | ⟨_ | B, rest⟩
  · cases A with
    | none => simp [consequences] at hz
    | some B =>
      simp only [consequences, List.mem_filterMap, Item.past_iff] at hz
      obtain ⟨y, hy, rfl⟩ := hz
      split at hy
      · rename_i now
        exact .complete List.suffix_rfl (valid _ hy) (by rw [← size, ← now]; exact mine)
      · by_cases earlierThan : j < u.length
        · have inside : u.drop (u.length - j) <:+ u := List.drop_suffix ..
          have len : (u.drop (u.length - j)).length = j := by simp; omega
          have before := (column _ inside (by omega) _).mp (by rw [len]; exact hy)
          exact .complete inside before (by rw [len]; exact mine)
        · rw [Array.getElem?_eq_none (by omega)] at hy
          simp at hy
  · simp [consequences] at hz
  · simp only [consequences, List.mem_append, List.mem_map, mem_index] at hz
    rcases hz with ⟨p, ⟨hp, rfl⟩, rfl⟩ | hz
    · exact size ▸ mine.predict hp
    · split at hz
      · rename_i finished
        obtain rfl := List.mem_singleton.mp hz
        exact .complete List.suffix_rfl mine (size ▸ valid _ finished)
      · simp at hz

theorem Begins.valid {u : List Nat} {x : Item} (h : Begins profile plan u x) :
    Valid profile plan u x := by
  cases u with
  | nil => exact (show x = entry plan from h) ▸ .start
  | cons c u =>
    obtain ⟨_, valid, read⟩ := h
    obtain ⟨_, rfl, t⟩ := Item.after_iff.mp read
    exact valid.read t

/-- The closure of the first items of a position has exactly the valid items. -/
theorem mem_column {earlier : Array (List Item)} {u : List Nat} {first all : List Item} {fuel : Nat}
    (columns : Columns profile plan earlier u) (begins : ∀ x, x ∈ first ↔ Begins profile plan u x)
    (h : close (consequences (index plan.structural) earlier) fuel ∅ [] first = some all) (x : Item) :
    x ∈ all ↔ Valid profile plan u x := by
  constructor
  · exact close_sound (consequences_valid columns) h (by simp) (fun y hy => ((begins y).mp hy).valid) x
  · obtain ⟨size, column⟩ := columns
    obtain ⟨inside, closed⟩ := close_complete h (by simp) (by simp)
    intro valid
    have own : ∀ y ∈ all, ∃ d, y ∈ d ∧
        ∀ z ∈ consequences (index plan.structural) earlier d y, z ∈ all := fun y hy => by
      obtain ⟨d, here, _, h | h⟩ := closed y hy y hy <;> exact ⟨d, here, h⟩
    suffices all' : ∀ w, w = u → x ∈ all from all' u rfl
    intro w eq
    rw [← eq] at valid
    induction valid with
    | start => exact inside _ (.inr ((begins _).mpr (eq ▸ rfl)))
    | @predict w A rest j p _ hp ih =>
      obtain ⟨d, _, next⟩ := own _ (ih eq)
      refine next _ ?_
      simp only [consequences, List.mem_append, List.mem_map, mem_index]
      exact .inl ⟨p, ⟨hp, rfl⟩, by rw [size, eq]⟩
    | @read w A y rest j c valid t _ =>
      refine inside _ (.inr ((begins _).mpr (eq ▸ ⟨_, valid, Item.after_iff.mpr ⟨y, rfl, t⟩⟩)))
    | @complete w v A B rest j within waiting _ ihw ihf =>
      subst eq
      have finished := ihf rfl
      rcases Nat.lt_or_ge v.length w.length with shorter | whole
      · obtain ⟨d, _, next⟩ := own _ finished
        refine next _ ?_
        simp only [consequences, List.mem_filterMap, Item.past_iff]
        rw [ite_eq_right (by omega)]
        exact ⟨_, (column v within shorter _).mpr waiting, rfl⟩
      · obtain rfl := within.eq_of_length_le whole
        obtain ⟨d, here, there, next | next⟩ := closed _ (ihw rfl) _ finished
        · refine next _ ?_
          simp only [consequences, List.mem_append]
          rw [ite_eq_left (by rwa [size])]
          exact .inr List.mem_cons_self
        · refine next _ ?_
          simp only [consequences, List.mem_filterMap, Item.past_iff]
          rw [ite_eq_left size.symm]
          exact ⟨_, here, rfl⟩

variable (plan) in
/-- The bodies of the entry and of all productions. -/
def bodies : List (List PackItem) :=
  (entry plan).rest :: plan.structural.map (·.items)

theorem Valid.bounded {u : List Nat} {x : Item} (h : Valid profile plan u x) :
    x.sort ∈ none :: plan.structural.map (some ·.resultSort) ∧
      (∃ b ∈ bodies plan, x.rest <:+ b) ∧ x.origin ≤ u.length := by
  induction h with
  | start => exact ⟨by simp [entry], ⟨_, List.mem_cons_self, List.suffix_rfl⟩, Nat.zero_le _⟩
  | predict _ hp _ =>
    exact ⟨List.mem_cons_of_mem _ (List.mem_map_of_mem hp),
      ⟨_, List.mem_cons_of_mem _ (List.mem_map_of_mem hp), List.suffix_rfl⟩, Nat.le_refl _⟩
  | read _ _ ih =>
    obtain ⟨sort, ⟨b, hb, inside⟩, le⟩ := ih
    exact ⟨sort, ⟨b, hb, (List.suffix_cons _ _).trans inside⟩, Nat.le_succ_of_le le⟩
  | complete within _ _ ih _ =>
    obtain ⟨sort, ⟨b, hb, inside⟩, le⟩ := ih
    exact ⟨sort, ⟨b, hb, (List.suffix_cons _ _).trans inside⟩, le.trans within.length_le⟩

/-- A text has finitely many valid items, also where it has infinitely many
leftmost derivations. -/
theorem finite_valid (u : List Nat) : {x | Valid profile plan u x}.Finite := by
  let sorts := none :: plan.structural.map (some ·.resultSort)
  let rests := (bodies plan).flatMap List.tails
  refine (((List.finite_toSet sorts).prod ((List.finite_toSet rests).prod
    (Set.finite_le_nat u.length))).image fun (A, rest, j) => Item.mk A rest j).subset ?_
  rintro ⟨A, rest, j⟩ h
  obtain ⟨sort, ⟨b, hb, inside⟩, le⟩ := Valid.bounded h
  exact ⟨(A, rest, j), ⟨sort, List.mem_flatMap.mpr ⟨b, hb, (List.mem_tails ..).mpr inside⟩, le⟩, rfl⟩

theorem column_finishes {earlier : Array (List Item)} {u : List Nat} {first : List Item}
    (columns : Columns profile plan earlier u) (begins : ∀ x, x ∈ first ↔ Begins profile plan u x) :
    ∃ n, (close (consequences (index plan.structural) earlier) n ∅ [] first).isSome :=
  close_finishes (finite_valid u) (consequences_valid columns) (by simp) (by simp)
    fun x hx => ((begins x).mp hx).valid

theorem Columns.push {earlier : Array (List Item)} {u : List Nat} {all : List Item}
    (columns : Columns profile plan earlier u) (last : ∀ x, x ∈ all ↔ Valid profile plan u x) (c : Nat) :
    Columns profile plan (earlier.push all) (c :: u) := by
  obtain ⟨size, column⟩ := columns
  refine ⟨by simp [size], fun v inside shorter x => ?_⟩
  have within : v <:+ u := (List.suffix_cons_iff.mp inside).resolve_left (by rintro rfl; omega)
  rcases Nat.lt_or_ge v.length u.length with before | whole
  · rw [Array.getElem?_push_lt (by omega)]
    simpa [size, before] using column v within before x
  · obtain rfl := within.eq_of_length_le whole
    rw [← size, Array.getElem?_push_size]
    exact last x

variable (profile plan) in
/-- Whether some item reads the code next. -/
def goesOn (items : List Item) (c : Nat) : Bool :=
  items.any fun x => (x.after profile plan c).isSome

theorem goesOn_eq_true {items : List Item} {u : List Nat} {c : Nat}
    (exact' : ∀ x, x ∈ items ↔ Valid profile plan u x) :
    goesOn profile plan items c = true ↔ GoesOn profile plan u c := by
  rw [goesOn_iff_valid]
  simp only [goesOn, List.any_eq_true, Option.isSome_iff_exists, Item.after_iff, exact']
  constructor
  · rintro ⟨_, valid, y, z, rfl, t⟩
    exact ⟨y.sort, z, y.rest, y.origin, valid, t⟩
  · rintro ⟨A, z, rest, j, valid, t⟩
    exact ⟨_, valid, ⟨A, rest, j⟩, z, rfl, t⟩

end Mettapedia.GSLT.LanguageDef.ModuleSource.ContextualLexer
