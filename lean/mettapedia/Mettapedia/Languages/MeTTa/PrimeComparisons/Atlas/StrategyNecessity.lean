module

public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.SourceLanguage.ExampleComposition

/-!
# What two uses of an operand require, and what they do not

Requirements on how an operand is used twice, on the constraint-multiset-rewriting MeTTa surface, for
the selector program `(use mode (color))` with `(color)` revised to any bag of values
`(superpose v₁ … vₙ)` (`outcomesOf`):

* **the uses agree** (`KeepsUses`): for every bag, every answer of every run pairs one value with
  itself;
* **an off-diagonal pair** (`OffDiagonal`): for some bag, some run answers a pair of two different
  values;
* **the uses draw as a product** (`DrawsProduct`): for every bag, every run answers exactly the product
  bag, each pair of values once.

What holds, on every run and for every bag:

* by need and by value the uses agree, by name they do not (`keepsUses_iff`);
* only by name is a pair off the diagonal (`offDiagonal_iff`), and only by name do the uses draw as a
  product (`drawsProduct_iff`);
* an off-diagonal pair is not independence: the anti-correlated bag of `(Pair 1 2)` and `(Pair 2 1)`
  has one and is the product of no bag (`offDiagonal_not_product`);
* for this one program shape, no strategy gives both agreeing uses and an off-diagonal pair, and two
  strategies do (`no_single_strategy`, `shape_needs_two_strategies`).

What does not follow: **programmable strategy selection is not derived from these requirements.** A
fixed strict evaluator with explicit sequencing meets both with two programs, for every program, supply,
initial spaces and bag (`fixed_strict_meets_both`). `(let $x (superpose vs) (Pair $x $x))` answers
exactly the diagonal (`ExampleComposition.dup_outcomes`), and
`(let $x (superpose vs) (let $y (superpose vs) (Pair $x $y)))` exactly the product
(`ExampleComposition.nested_outcomes`). Dependent elimination needs an equality witness where it is
applied, which the first program supplies; it does not need every use in the language to agree.

**Late input alone does not force suspensions.** One higher-order client may have to answer either way
depending on an input that arrives late. On this surface that client is ordinary code: the equations of
`use` dispatch on the mode as data, the operand is passed as code (`run`), and sharing is a pending cell
(`delay`, `force`). With the mode chosen at run time, `(let $m (superpose Share Fresh) (use $m (color)))`
answers the diagonal plus the product (`ExampleLiveRevision.let_bag`), and so does the run-time choice
between the two modes for every operand without names that yields its values
(`ExampleComposition.both_outcomes_any`). For a frozen finite bag, however, a tabulation of outcomes
serves as well: a strict program with no suspension answers the same product plus diagonal
(`frozen_both`). One value does not serve: a client given only the operand's value finds every use
agreeing, for every operand (`ExampleLiveRevision.value_keeps_uses_equal`).

**What does force a suspension is a live intervention after capture.** By need, a revision of the
operand before its first use is seen in full and one after it is not (`ExampleComposition.need_resume_before`,
`ExampleComposition.need_resume_after`); a value captured at the call sees no later revision
(`ExampleComposition.value_resume_after`); by name, a revision between the uses reaches the second
(`ExampleComposition.name_resume_between`). A tabulation captured before the revision answers the old
values. This is a boundary of the selector example family, not a further shared requirement.

**Which finite answers the compositional fragment gives.** For every operand whose copies yield their
values under both interfaces (`ExampleComposition.strategies_exact`), by need and by value every answer
pairs a value with itself, and by name the number of answers is a square (`fragment_answers`). So the
anti-correlated bag of `(Pair 1 2)` and `(Pair 2 1)` is the answer of no such operand under any of the
three (`antiBag_not_realized`). Both hold by the scoped interface alone, in every program carrying the
selector, so for operands that call other definitions too (`fragment_answers_scoped`,
`antiBag_not_realized_scoped`). By name, between the uses, the answers reveal the revision: two revisions
giving the same answers yield the same values, counted with multiplicity (`name_between_reveals`). At
pauses reached by explicit runs, by value every revision gives the same answers while by name the
answers determine the revision's values (`reached_stable_or_revealing`).
Operands that read a space lie outside the fragment
(`ExampleComposition.read_not_yields`, `ExampleComposition.read_not_scopedYields`). Indexed by the world,
reads are exact when no alternative writes what they read, and the diagonal and the product stay apart:
`(let $x (match seen $y $y) (Pair $x $x))` answers one pair per row and two reads named apart answer
every pair of rows (`ExampleComposition.readTwin_outcomes`, `ExampleComposition.readProd_outcomes`,
`ExampleComposition.readTwin_ne_readProd`). A write beside a read leaves no world-indexed prediction
(`ExampleComposition.writeBeside_no_world`).
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.MeTTa.PrimeComparisons.Atlas.StrategyNecessity

open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.SourceLanguage
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.SourceLanguage.ExampleLiveRevision
open Elaboration Toolkit

/-- The three strategies the selector program offers. -/
inductive Strategy
  | need
  | name
  | value
  deriving DecidableEq

/-- The mode value selecting a strategy. -/
def Strategy.mode : Strategy → String
  | .need => "Share"
  | .name => "Fresh"
  | .value => "Value"

/-- The outcomes of the selector for a strategy and a bag of values. -/
def outcomesOf (s : Strategy) (vs : List MClosed) : Set (Multiset (Set MClosed)) :=
  SharedWorld.Outcomes D (Pat (bagBody vs)) supply (start s.mode)

/-- **The uses agree**: for every bag, every answer of every run pairs one value with itself. -/
def KeepsUses (s : Strategy) : Prop := ∀ vs, ∀ A ∈ outcomesOf s vs, UsesEqual A

/-- **An off-diagonal pair**: for some bag, some run answers a pair of two different values. This is
not independence (`offDiagonal_not_product`). -/
def OffDiagonal (s : Strategy) : Prop :=
  ∃ vs, ∃ A ∈ outcomesOf s vs, ∃ g h, g ≠ h ∧ pairOf g h ∈ A

/-- **The uses draw as a product**: for every bag, every run answers exactly the product bag, each pair
of values once. -/
def DrawsProduct (s : Strategy) : Prop := ∀ vs, outcomesOf s vs = {prodBag vs vs}

theorem one_ne_two : cnum 1 ≠ cnum 2 := by
  intro same
  simp only [cnum] at same
  injection same with _ _ op _
  injection op with values
  exact absurd values (by decide)

/-- By name, `(superpose 1 2)` answers `(Pair 1 2)`. -/
theorem name_offDiagonal : OffDiagonal .name := by
  refine ⟨[cnum 1, cnum 2], prodBag [cnum 1, cnum 2] [cnum 1, cnum 2], ?_, cnum 1, cnum 2, one_ne_two, ?_⟩
  · show prodBag [cnum 1, cnum 2] [cnum 1, cnum 2] ∈ SharedWorld.Outcomes D (Pat (bagBody [cnum 1, cnum 2]))
      supply (start "Fresh")
    rw [fresh_bag]
    exact Set.mem_singleton _
  · exact mem_prodBag.mpr ⟨cnum 1, by simp, cnum 2, by simp, rfl⟩

theorem agreeing_never_offDiagonal {s : Strategy} (keeps : KeepsUses s) : ¬ OffDiagonal s := by
  rintro ⟨vs, A, outcome, g, h, different, member⟩
  obtain ⟨a, same⟩ := keeps vs A outcome _ member
  obtain ⟨first, second⟩ := pairOf_inj same
  exact different (first.trans second.symm)

theorem need_keeps : KeepsUses .need := fun vs => (uses_equal_by_strategy vs).1

theorem value_keeps : KeepsUses .value := fun vs => (uses_equal_by_strategy vs).2.1

theorem name_breaks : ¬ KeepsUses .name := by
  intro keeps
  exact agreeing_never_offDiagonal keeps name_offDiagonal

/-- **Which strategies keep the uses equal**: exactly need and value. -/
theorem keepsUses_iff (s : Strategy) : KeepsUses s ↔ s ≠ .name := by
  cases s with
  | need => exact ⟨fun _ => by decide, fun _ => need_keeps⟩
  | name => exact ⟨fun keeps => absurd keeps name_breaks, fun h => absurd rfl h⟩
  | value => exact ⟨fun _ => by decide, fun _ => value_keeps⟩

/-- **Which strategies answer an off-diagonal pair**: exactly name. -/
theorem offDiagonal_iff (s : Strategy) : OffDiagonal s ↔ s = .name := by
  cases s with
  | need => exact ⟨fun off => absurd off (agreeing_never_offDiagonal need_keeps), fun h => by cases h⟩
  | name => exact ⟨fun _ => rfl, fun _ => name_offDiagonal⟩
  | value => exact ⟨fun off => absurd off (agreeing_never_offDiagonal value_keeps), fun h => by cases h⟩

/-! ## Product draws, and why an off-diagonal pair is not one -/

theorem card_rowBag (g : MClosed) : ∀ ws : List MClosed, Multiset.card (rowBag g ws) = ws.length
  | [] => rfl
  | h :: rest => by
      simp only [rowBag, Multiset.card_add, Multiset.card_singleton, card_rowBag g rest, List.length_cons]
      omega

theorem card_prodBag (vs : List MClosed) : ∀ ws : List MClosed,
    Multiset.card (prodBag vs ws) = ws.length * vs.length
  | [] => by simp [prodBag]
  | g :: rest => by
      simp only [prodBag, Multiset.card_add, card_rowBag, card_prodBag vs rest, List.length_cons]
      ring

theorem card_diagBag : ∀ vs : List MClosed, Multiset.card (diagBag vs) = vs.length
  | [] => rfl
  | g :: rest => by
      simp only [diagBag, Multiset.card_add, Multiset.card_singleton, card_diagBag rest, List.length_cons]
      omega

/-- No square is two. -/
theorem square_ne_two (n : ℕ) : n * n ≠ 2 := by
  intro h
  rcases Nat.lt_or_ge n 2 with small | large
  · interval_cases n <;> simp at h
  · have : 2 * 2 ≤ n * n := Nat.mul_le_mul large large
    omega

/-- **An off-diagonal pair is not independence**: the anti-correlated bag of `(Pair 1 2)` and
`(Pair 2 1)` has an off-diagonal pair and is the product of no bag. -/
theorem offDiagonal_not_product :
    ∃ A : Multiset (Set MClosed), (∃ g h, g ≠ h ∧ pairOf g h ∈ A) ∧ ∀ vs, A ≠ prodBag vs vs := by
  refine ⟨{pairOf (cnum 1) (cnum 2), pairOf (cnum 2) (cnum 1)}, ⟨cnum 1, cnum 2, one_ne_two, by simp⟩, ?_⟩
  intro vs same
  have counted := congrArg Multiset.card same
  rw [card_prodBag] at counted
  simp at counted
  exact square_ne_two vs.length counted.symm

theorem diag_ne_prod : diagBag [cnum 1, cnum 2] ≠ prodBag [cnum 1, cnum 2] [cnum 1, cnum 2] := by
  intro same
  have counted := congrArg Multiset.card same
  rw [card_diagBag, card_prodBag] at counted
  simp at counted

theorem name_drawsProduct : DrawsProduct .name := fun vs => fresh_bag vs

/-- **Which strategies draw as a product**: exactly name. -/
theorem drawsProduct_iff (s : Strategy) : DrawsProduct s ↔ s = .name := by
  cases s with
  | need =>
      refine ⟨fun product => absurd ?_ diag_ne_prod, fun h => by cases h⟩
      have both := product [cnum 1, cnum 2]
      rw [show outcomesOf .need [cnum 1, cnum 2] = {diagBag [cnum 1, cnum 2]} from share_bag _] at both
      exact Set.singleton_eq_singleton_iff.mp both
  | name => exact ⟨fun _ => rfl, fun _ => name_drawsProduct⟩
  | value =>
      refine ⟨fun product => absurd ?_ diag_ne_prod, fun h => by cases h⟩
      have both := product [cnum 1, cnum 2]
      rw [show outcomesOf .value [cnum 1, cnum 2] = {diagBag [cnum 1, cnum 2]} from value_bag _] at both
      exact Set.singleton_eq_singleton_iff.mp both

/-! ## One program shape needs two strategies; a language does not -/

/-- **For this one program shape, no strategy gives agreeing uses and an off-diagonal pair.** -/
theorem no_single_strategy : ¬ ∃ s, KeepsUses s ∧ OffDiagonal s := by
  rintro ⟨s, keeps, off⟩
  exact agreeing_never_offDiagonal keeps off

/-- Each requirement is met by some strategy. -/
theorem each_met : (∃ s, KeepsUses s) ∧ ∃ s, OffDiagonal s :=
  ⟨⟨.need, need_keeps⟩, ⟨.name, name_offDiagonal⟩⟩

/-- **For the selector's one program shape, meeting both requirements needs two of its strategies.**
This concerns the shape `(use mode (color))` alone: other programs meet both under one strategy
(`fixed_strict_meets_both`). -/
theorem shape_needs_two_strategies :
    (∀ s : Strategy, ¬ (KeepsUses s ∧ OffDiagonal s)) ∧
      ∃ s t : Strategy, s ≠ t ∧ KeepsUses s ∧ OffDiagonal t :=
  ⟨fun s both => no_single_strategy ⟨s, both⟩, ⟨.need, .name, by decide, need_keeps, name_offDiagonal⟩⟩

/-- **A fixed strict evaluator meets both requirements with two programs**, for every program,
supply, initial spaces and bag, with no strategy to select: binding the bag once and using the name
twice answers exactly the diagonal, and binding it twice answers exactly the product. So programmable
strategy selection does not follow from requiring agreeing uses and product draws. -/
theorem fixed_strict_meets_both {Q : Program mkeys [] () MTy} {supply : ℕ → MClosed} (vs : List MClosed)
    (spaces : MClosed → Multiset (Row mkeys [] ())) :
    SharedWorld.Outcomes D Q supply (Config.initial spaces (ExampleComposition.dupQuery vs)) = {diagBag vs} ∧
      SharedWorld.Outcomes D Q supply (Config.initial spaces (ExampleComposition.nested vs vs)) =
        {prodBag vs vs} :=
  ⟨ExampleComposition.dup_outcomes vs spaces, ExampleComposition.nested_outcomes vs vs spaces⟩

/-- **For a frozen bag, a tabulation serves**: the strict program choosing at run time between binding
the bag twice and binding it once answers exactly the product plus the diagonal, for every program,
supply and initial spaces, with no suspension. -/
theorem frozen_both {Q : Program mkeys [] () MTy} {supply : ℕ → MClosed} (vs : List MClosed)
    (spaces : MClosed → Multiset (Row mkeys [] ())) :
    SharedWorld.Outcomes D Q supply
        (Config.initial spaces (.choice (ExampleComposition.nested vs vs) (ExampleComposition.dupQuery vs))) =
      {prodBag vs vs + diagBag vs} :=
  ExampleComposition.choice_outcomes_any (R := 2 * vs.length + 2 * vs.length + 7)
    ⟨ExampleComposition.nestedSystem vs vs, _, le_refl _, Or.inl ExampleComposition.RootPos.start⟩
    ⟨ExampleComposition.dupQuerySystem vs, _, by omega, Or.inl ExampleComposition.DupRoot.start⟩ spaces

/-! ## Which finite answers the compositional fragment gives, and which revisions it reveals -/

section Fragment

open ExampleComposition

/-- **The answers of every operand of the compositional fragment**: if every copy of `(color)` yields
`vals` under both interfaces, as every operand built from bags, returned data, failure, let, choice and
writes by the closure laws does, then by need and by value every answer pairs a value with itself, and by
name the number of answers is a square. -/
theorem fragment_answers {supply : ℕ → MClosed} {S : Set (List ℕ)} (outsideS : ∀ s ∈ S, s ∉ shareSites)
    (outsideV : ∀ s ∈ S, s ∉ valueSites) (outsideF : ∀ s ∈ S, s ∉ freshSites) {body : Comp mkeys [] () MTy}
    {vals : List MClosed} {R R' : ℕ}
    (once : ∀ c, Yields (Q := Pat body) (supply := supply) S (body.inst (copyAt mkeys c)) vals R)
    (twice : ∀ c, ScopedYields (Q := Pat body) (supply := supply) S (body.inst (copyAt mkeys c)) vals R' (c + 1)) :
    (∀ A ∈ SharedWorld.Outcomes D (Pat body) supply (start "Share"), UsesEqual A) ∧
      (∀ A ∈ SharedWorld.Outcomes D (Pat body) supply (start "Value"), UsesEqual A) ∧
      ∀ A ∈ SharedWorld.Outcomes D (Pat body) supply (start "Fresh"), ∃ n, Multiset.card A = n * n := by
  obtain ⟨need, value, name⟩ := strategies_exact outsideS outsideV outsideF once twice
  refine ⟨fun A member => ?_, fun A member => ?_, fun A member => ?_⟩
  · rw [need, Set.mem_singleton_iff] at member
    subst member
    exact diagBag_usesEqual vals
  · rw [value, Set.mem_singleton_iff] at member
    subst member
    exact diagBag_usesEqual vals
  · rw [name, Set.mem_singleton_iff] at member
    subst member
    exact ⟨vals.length, card_prodBag vals vals⟩

/-- The anti-correlated bag of `(Pair 1 2)` and `(Pair 2 1)`. -/
def antiBag : Multiset (Set MClosed) := {pairOf (cnum 1) (cnum 2), pairOf (cnum 2) (cnum 1)}

/-- **A finite answer that no operand of the fragment realizes**: the anti-correlated bag is the answer
of no operand of the compositional fragment under any of the three strategies. By need and by value its
uses disagree; by name it has two answers, and two is not a square. -/
theorem antiBag_not_realized {supply : ℕ → MClosed} {S : Set (List ℕ)} (outsideS : ∀ s ∈ S, s ∉ shareSites)
    (outsideV : ∀ s ∈ S, s ∉ valueSites) (outsideF : ∀ s ∈ S, s ∉ freshSites) {body : Comp mkeys [] () MTy}
    {vals : List MClosed} {R R' : ℕ}
    (once : ∀ c, Yields (Q := Pat body) (supply := supply) S (body.inst (copyAt mkeys c)) vals R)
    (twice : ∀ c, ScopedYields (Q := Pat body) (supply := supply) S (body.inst (copyAt mkeys c)) vals R' (c + 1)) :
    antiBag ∉ SharedWorld.Outcomes D (Pat body) supply (start "Share") ∧
      antiBag ∉ SharedWorld.Outcomes D (Pat body) supply (start "Value") ∧
      antiBag ∉ SharedWorld.Outcomes D (Pat body) supply (start "Fresh") := by
  obtain ⟨need, value, name⟩ := fragment_answers outsideS outsideV outsideF once twice
  have disagree : ¬ UsesEqual antiBag := by
    intro equal
    obtain ⟨g, same⟩ := equal (pairOf (cnum 1) (cnum 2)) (by simp [antiBag])
    obtain ⟨first, second⟩ := pairOf_inj same
    exact one_ne_two (first.trans second.symm)
  refine ⟨fun member => disagree (need _ member), fun member => disagree (value _ member), fun member => ?_⟩
  obtain ⟨n, counted⟩ := name _ member
  exact square_ne_two n (by simpa [antiBag] using counted.symm)

/-- **The answers of every operand that yields with scopes, in every program carrying the selector**:
by need and by value every answer pairs a value with itself, and by name the number of answers is a
square. This covers operands that call other definitions, with or without an argument. -/
theorem fragment_answers_scoped {Q : Program mkeys [] () MTy} {supply : ℕ → MClosed} {S : Set (List ℕ)}
    (outsideS : ∀ s ∈ S, s ∉ shareSites) (outsideV : ∀ s ∈ S, s ∉ valueSites) (outsideF : ∀ s ∈ S, s ∉ freshSites)
    {body : Comp mkeys [] () MTy} (hQ : SelectorProgram Q body) {vals : List MClosed} {R : ℕ}
    (yields : ∀ c, ScopedYields (Q := Q) (supply := supply) S (body.inst (copyAt mkeys c)) vals R (c + 1)) :
    (∀ A ∈ SharedWorld.Outcomes D Q supply (start "Share"), UsesEqual A) ∧
      (∀ A ∈ SharedWorld.Outcomes D Q supply (start "Value"), UsesEqual A) ∧
      ∀ A ∈ SharedWorld.Outcomes D Q supply (start "Fresh"), ∃ n, Multiset.card A = n * n := by
  obtain ⟨need, value, name⟩ := strategies_scoped_in outsideS outsideV outsideF hQ yields
  refine ⟨fun A member => ?_, fun A member => ?_, fun A member => ?_⟩
  · rw [need, Set.mem_singleton_iff] at member
    subst member
    exact diagBag_usesEqual vals
  · rw [value, Set.mem_singleton_iff] at member
    subst member
    exact diagBag_usesEqual vals
  · rw [name, Set.mem_singleton_iff] at member
    subst member
    exact ⟨vals.length, card_prodBag vals vals⟩

/-- **The anti-correlated bag is realized by no operand that yields with scopes**, in any program carrying
the selector, under any of the three strategies. -/
theorem antiBag_not_realized_scoped {Q : Program mkeys [] () MTy} {supply : ℕ → MClosed} {S : Set (List ℕ)}
    (outsideS : ∀ s ∈ S, s ∉ shareSites) (outsideV : ∀ s ∈ S, s ∉ valueSites) (outsideF : ∀ s ∈ S, s ∉ freshSites)
    {body : Comp mkeys [] () MTy} (hQ : SelectorProgram Q body) {vals : List MClosed} {R : ℕ}
    (yields : ∀ c, ScopedYields (Q := Q) (supply := supply) S (body.inst (copyAt mkeys c)) vals R (c + 1)) :
    antiBag ∉ SharedWorld.Outcomes D Q supply (start "Share") ∧
      antiBag ∉ SharedWorld.Outcomes D Q supply (start "Value") ∧
      antiBag ∉ SharedWorld.Outcomes D Q supply (start "Fresh") := by
  obtain ⟨need, value, name⟩ := fragment_answers_scoped outsideS outsideV outsideF hQ yields
  have disagree : ¬ UsesEqual antiBag := by
    intro equal
    obtain ⟨g, same⟩ := equal (pairOf (cnum 1) (cnum 2)) (by simp [antiBag])
    obtain ⟨first, second⟩ := pairOf_inj same
    exact one_ne_two (first.trans second.symm)
  refine ⟨fun member => disagree (need _ member), fun member => disagree (value _ member), fun member => ?_⟩
  obtain ⟨n, counted⟩ := name _ member
  exact square_ne_two n (by simpa [antiBag] using counted.symm)

theorem rowBag_coe (g : MClosed) : ∀ ws : List MClosed, rowBag g ws = ((ws : Multiset MClosed).map (pairOf g))
  | [] => rfl
  | h :: rest => by
      rw [rowBag, rowBag_coe g rest, ← Multiset.cons_coe, Multiset.map_cons, Multiset.singleton_add]

/-- **By name, between the uses, the answers reveal the revision**: paused once the first use returned,
two revisions whose copies yield with scopes give the same answers only if they yield the same values,
counted with multiplicity. By need, once the cell is filled, no revision changes the answers
(`ExampleComposition.need_resume_after`). -/
theorem name_between_reveals {supply : ℕ → MClosed} {S : Set (List ℕ)} (outside : ∀ s ∈ S, s ∉ freshSites)
    {body₁ body₂ : Comp mkeys [] () MTy} {vals₁ vals₂ : List MClosed} {R₁ R₂ : ℕ}
    (yields₁ : ∀ c, ScopedYields (Q := Pat body₁) (supply := supply) S (body₁.inst (copyAt mkeys c)) vals₁ R₁ (c + 1))
    (yields₂ : ∀ c, ScopedYields (Q := Pat body₂) (supply := supply) S (body₂.inst (copyAt mkeys c)) vals₂ R₂ (c + 1))
    {c : ℕ} {L₁ : List (Constraint mkeys [] ())} {t₁ : MData} {g₁ : MClosed} {f₁ : ℕ}
    (first : FirstS S c L₁ t₁ g₁ f₁) (w : World mkeys [] ()) (reached : f₁ ≤ w.scope)
    {dead : Multiset (Branch mkeys [] () MTy)} (deadAll : ∀ b ∈ dead, ¬ Solvable b.store)
    (same : SharedWorld.Outcomes D (Pat body₁) supply ⟨w, ⟨headF c ++ L₁, .value t₁, [frameAFAt c], []⟩ ::ₘ dead⟩ =
      SharedWorld.Outcomes D (Pat body₂) supply ⟨w, ⟨headF c ++ L₁, .value t₁, [frameAFAt c], []⟩ ::ₘ dead⟩) :
    (vals₁ : Multiset MClosed) = vals₂ := by
  rw [name_resume_between_scoped outside yields₁ first w reached deadAll,
    name_resume_between_scoped outside yields₂ first w reached deadAll, Set.singleton_eq_singleton_iff,
    rowBag_coe, rowBag_coe] at same
  exact Multiset.map_injective (fun h h' equal => (pairOf_inj equal).2) same

/-- **Stable or revealing, at reached pauses**: once a run of `(use Value (color))` under
`(color)` = `(superpose (g₁))` has bound its value, every revision of `(color)` gives the same answers;
once a run of `(use Fresh (color))` under `(color)` = `(let $z (superpose (g₁)) $z)` has returned its
first use, revisions binding two names give the same answers only if they yield the same values, counted
with multiplicity. Both pauses are reached by explicit runs from the start. -/
theorem reached_stable_or_revealing {supply : ℕ → MClosed} (g₁ : MClosed) :
    (∀ body₁ body₂ : Comp mkeys [] () MTy,
      SharedWorld.Outcomes D (Pat body₁) supply ⟨⟨3, 0, sp⟩, pausedValue g₁ ::ₘ deadValuePause (bagBody [g₁])⟩ =
        SharedWorld.Outcomes D (Pat body₂) supply ⟨⟨3, 0, sp⟩, pausedValue g₁ ::ₘ deadValuePause (bagBody [g₁])⟩) ∧
      ∀ vs₁ ws₁ vs₂ ws₂ : List MClosed,
        SharedWorld.Outcomes D (Pat (twoOperand vs₁ ws₁)) supply
            ⟨⟨3, 0, sp⟩, pausedFirst g₁ ::ₘ deadPause (letOperand [g₁])⟩ =
          SharedWorld.Outcomes D (Pat (twoOperand vs₂ ws₂)) supply
            ⟨⟨3, 0, sp⟩, pausedFirst g₁ ::ₘ deadPause (letOperand [g₁])⟩ →
        ((twoValues vs₁ ws₁ : List MClosed) : Multiset MClosed) = twoValues vs₂ ws₂ := by
  refine ⟨fun body₁ body₂ => by
    rw [(value_revised_reached (supply := supply) g₁ body₁).2, (value_revised_reached (supply := supply) g₁ body₂).2],
    fun vs₁ ws₁ vs₂ ws₂ same => ?_⟩
  rw [(name_revised_two_reached (supply := supply) g₁ vs₁ ws₁).2, (name_revised_two_reached (supply := supply) g₁ vs₂ ws₂).2,
    Set.singleton_eq_singleton_iff, rowBag_coe, rowBag_coe] at same
  exact Multiset.map_injective (fun h h' equal => (pairOf_inj equal).2) same

end Fragment

end Mettapedia.Languages.MeTTa.PrimeComparisons.Atlas.StrategyNecessity
