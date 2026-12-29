module

public import Mettapedia.Logic.Relation.KeyedWaves
public import Mettapedia.Logic.Relation.MultisetInterleaving
public import Mettapedia.Logic.Relation.RankedRewriting
public import Mettapedia.OSLF.NativeTypes.GeneratedLogic.Substitution

/-!
# Which generated observations survive an independent schedule?

A terminal observation asks about a completed state. The test there can
be any closed generated formula. The selected steps can be normalized
first under the local interchange hypotheses. This also preserves the
existence of an infinite run, with no fairness or finite branching
assumption. An intermediate diamond need not be preserved.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.OSLF.NativeTypes.GeneratedLogic.Scheduling

open _root_.Relation
open Mettapedia.Logic.Relation
open IndependentNormalization
open StrategyNeed (Terminates results)

universe u v
variable {X : Type u} {Event : Type v}

/-- All steps of the language, without a restriction on their labels. -/
def moves (S : NativeStructure X) (x y : X) : Prop := S.step x .any y

/-- Some completed result satisfies the test. -/
def mayFinish (test : Formula 0) : Formula 0 :=
  .mu (.or (.and (test.rename Fin.elim0) (.necessarily .any .bot)) (.possibly .any (.var 0)))

/-- Every completed result satisfies the test. This allows divergence. -/
def allResults (test : Formula 0) : Formula 0 := (mayFinish test.dual).dual

/-- All executions are finite. -/
def terminates : Formula 0 := .mu (.necessarily .any (.var 0))

/-- Some execution is infinite. -/
def diverges : Formula 0 := .nu (.possibly .any (.var 0))

variable (S : NativeStructure X)

private theorem test_iff (test : Formula 0) (set : Set X) (x : X) :
    S.sat (Env.closed.extend set) (test.rename (Fin.elim0 : Fin 0 → Fin 1)) x ↔
      S.sat Env.closed test x := by
  rw [S.sat_rename]
  have same : (fun i : Fin 0 => (Env.closed.extend set) (Fin.elim0 i)) = Env.closed :=
    funext fun i => i.elim0
  rw [same]

theorem mayFinish_iff (test : Formula 0) (x : X) :
    S.sat Env.closed (mayFinish test) x ↔ ∃ y ∈ results (moves S) x, S.sat Env.closed test y := by
  simp only [mayFinish, NativeStructure.sat]
  constructor
  · intro least
    apply least {p | ∃ y ∈ results (moves S) p, S.sat Env.closed test y}
    rintro p (⟨good, stop⟩ | ⟨q, edge, tail⟩)
    · exact ⟨p, ⟨.refl, stop⟩, (test_iff S test _ p).mp good⟩
    · change ∃ y ∈ results (moves S) q, S.sat Env.closed test y at tail
      obtain ⟨y, ⟨steps, stop⟩, good⟩ := tail
      exact ⟨y, ⟨.head edge steps, stop⟩, good⟩
  · rintro ⟨y, ⟨steps, stop⟩, good⟩ set closed
    induction steps using ReflTransGen.head_induction_on with
    | refl => exact closed _ (.inl ⟨(test_iff S test set y).mpr good, stop⟩)
    | head edge _ ih => exact closed _ (.inr ⟨_, edge, ih⟩)

theorem allResults_iff (test : Formula 0) (x : X) :
    S.sat Env.closed (allResults test) x ↔ ∀ y ∈ results (moves S) x, S.sat Env.closed test y := by
  simp only [allResults, NativeStructure.sat_dual_closed, mayFinish_iff, not_exists,
    not_and, not_not]

theorem terminates_iff (x : X) :
    S.sat Env.closed terminates x ↔ Terminates (moves S) x := by
  simp only [terminates, NativeStructure.sat]
  constructor
  · intro least
    exact least {p | Terminates (moves S) p} fun p next => Acc.intro p next
  · intro finite set closed
    unfold Terminates at finite
    induction finite with
    | intro p _ ih => exact closed p ih

theorem diverges_iff (x : X) :
    S.sat Env.closed diverges x ↔ ¬ Terminates (moves S) x := by
  change S.sat _ terminates.dual x ↔ _
  rw [NativeStructure.sat_dual_closed, terminates_iff]

variable {A : X → X → Prop} {B : X → Event → X → Prop} {x s : X}

/-- A mixed program can expose the same completed results by first
running any normalizing prefix of its independent rules, then exploring
only the residual rules. Tests are read in the original language. -/
theorem outcome_iff (semantics : moves S = joint A B) (h : Independent A B)
    (done : IsNormalFormOf A x s) (test : Formula 0) :
    S.sat Env.closed (mayFinish test) x ↔ ∃ y ∈ results (residual B) s, S.sat Env.closed test y := by
  rw [mayFinish_iff, semantics, (h.observations done).1]

theorem universal_outcome_iff (semantics : moves S = joint A B) (h : Independent A B)
    (done : IsNormalFormOf A x s) (test : Formula 0) :
    S.sat Env.closed (allResults test) x ↔ ∀ y ∈ results (residual B) s, S.sat Env.closed test y := by
  rw [allResults_iff, semantics, (h.observations done).1]

theorem infinite_run_iff (semantics : moves S = joint A B) (h : Independent A B)
    (done : IsNormalFormOf A x s) :
    S.sat Env.closed diverges x ↔ ¬ Terminates (residual B) s := by
  rw [diverges_iff, semantics, (h.observations done).2.2]

section Product

variable {Atom State : Type*} [DecidableEq Atom] {Rank : Type*} [Preorder Rank] [WellFoundedLT Rank]
  {out : Atom → Option (Finset Atom)} {R : State → State → Prop}
  (desk : NativeStructure (Finset Atom × State))

open RankedRewriting.Unary

/-- On a separate set component, collisions can shorten an execution.
A rank and a single consumed element still determine the terminal set.
The independent remainder may branch, race or diverge. -/
theorem set_outcome (rank : Atom → Rank) (drops : ∀ ⦃x y⦄, Child out x y → rank y < rank x)
    (semantics : moves desk = Prod.GameAdd (Step out) R)
    (start : Finset Atom) (state : State) :
    ∃ final : Finset Atom, leaves out start = ↑final ∧
      (∀ test, desk.sat Env.closed (mayFinish test) (start, state) ↔
        ∃ y ∈ results R state, desk.sat Env.closed test (final, y)) ∧
      (Cyclic (moves desk) (start,state) ↔ Cyclic R state) ∧
      (desk.sat Env.closed diverges (start,state) ↔ ¬ Terminates R state) := by
  obtain ⟨final, unique, leavesEq⟩ := unique_result rank drops start
  obtain ⟨ends, cycles, finiteIff⟩ :=
    IndependentProduct.one_side (S := R) (y := state) (finite rank drops start) unique
  refine ⟨final, leavesEq, ?_, ?_, ?_⟩
  · intro test
    rw [mayFinish_iff, semantics, ends]
    constructor
    · rintro ⟨_, ⟨y, result, rfl⟩, holds⟩
      exact ⟨y, result, holds⟩
    · rintro ⟨y, result, holds⟩
      exact ⟨_, ⟨y, result, rfl⟩, holds⟩
  · rw [semantics]
    exact cycles
  · rw [diverges_iff, semantics, finiteIff]

end Product

section Keys

open KeyedInterleaving

variable {Key : Type*} {Cell : Key → Type*}
  (bank : NativeStructure (∀ i, Cell i))
  {proposal : ∀ i, (∀ j, Cell j) → Cell i → Prop}
  (selectedKeys : Key → Prop) [DecidablePred selectedKeys]

/-- Local enabledness allows the results of distinct keys to be
combined freely. The final test sees the reassembled
store, including correlations between different keys. -/
theorem keyed_outcome (semantics : moves bank = update proposal) (locality : Local proposal)
    (start : ∀ i, Cell i) {final : ∀ i : Subtype selectedKeys, Cell i.val}
    (finite : Terminates (Step (part (fibre proposal) selectedKeys))
      (separate (fibre proposal) selectedKeys start).1)
    (unique : results (Step (part (fibre proposal) selectedKeys))
      (separate (fibre proposal) selectedKeys start).1 = {final}) :
    let split := separate (fibre proposal) selectedKeys
    let others := Step (part (fibre proposal) (fun i => ¬ selectedKeys i))
    (∀ test, bank.sat Env.closed (mayFinish test) start ↔
      ∃ rest ∈ results others (split start).2,
        bank.sat Env.closed test (split.symm (final, rest))) ∧
    (Cyclic (moves bank) start ↔ Cyclic others (split start).2) ∧
    (bank.sat Env.closed diverges start ↔ ¬ Terminates others (split start).2) := by
  intro split others
  obtain ⟨answers, cycles, terms⟩ := selected (fibre proposal) selectedKeys start finite unique
  have factor : moves bank = Step (fibre proposal) := semantics.trans (update_eq locality)
  refine ⟨?_, ?_, ?_⟩
  · intro test
    rw [mayFinish_iff, factor]
    constructor
    · rintro ⟨value, result, holds⟩
      obtain ⟨first, last⟩ := (answers value).mp result
      refine ⟨(split value).2, last, ?_⟩
      change (split value).1 = final at first
      rw [← first, Prod.mk.eta, split.symm_apply_apply]
      exact holds
    · rintro ⟨rest, reached, holds⟩
      refine ⟨_, (answers _).mpr ?_, holds⟩
      change (split (split.symm (final, rest))).1 = final ∧
        (split (split.symm (final, rest))).2 ∈ results others (split start).2
      rw [split.apply_symm_apply]
      exact ⟨rfl, reached⟩
  · rw [factor]
    exact cycles
  · rw [diverges_iff, factor, terms]

/-- A single completed schedule of parallel workers suffices under the
local diamond law. Workers may take different numbers of internal
steps. Postconditions are interpreted on the complete original store.
The remaining keys keep all their nondeterminism, including cycles. -/
theorem parallel_outcomes (semantics : moves bank = update proposal) (locality : Local proposal)
    (start : ∀ i, Cell i) {final : ∀ i : Subtype selectedKeys, Cell i.val}
    (diamonds : ∀ i, OneStepDiamond (part (fibre proposal) selectedKeys i))
    (schedule : ReflTransGen (Wave (part (fibre proposal) selectedKeys))
      (separate (fibre proposal) selectedKeys start).1 final)
    (stopped : ∀ i, IsNormal (part (fibre proposal) selectedKeys i) (final i)) :
    let split := separate (fibre proposal) selectedKeys
    let others := Step (part (fibre proposal) (fun i => ¬ selectedKeys i))
    (∀ test, bank.sat Env.closed (mayFinish test) start ↔
      ∃ rest ∈ results others (split start).2,
        bank.sat Env.closed test (split.symm (final, rest))) ∧
    (∀ test, bank.sat Env.closed (allResults test) start ↔
      ∀ rest ∈ results others (split start).2,
        bank.sat Env.closed test (split.symm (final, rest))) ∧
    (Cyclic (moves bank) start ↔ Cyclic others (split start).2) ∧
    (bank.sat Env.closed diverges start ↔ ¬ Terminates others (split start).2) := by
  let workers := all_waves (part (fibre proposal) selectedKeys)
  obtain ⟨single, finite, _⟩ := workers.unique_of_completed diamonds
    ⟨schedule, workers.normal.mpr (KeyedInterleaving.normal_iff.mpr stopped)⟩
  rw [workers.outcomes] at single
  obtain ⟨possible, rest⟩ := keyed_outcome bank selectedKeys semantics locality start
    (workers.terminates.mp finite) single
  refine ⟨possible, ?_, rest⟩
  intro test
  simp only [allResults, NativeStructure.sat_dual_closed, possible, not_exists,
    not_and, not_not]

end Keys

section Occurrences

open MultisetInterleaving

variable {Item : Type*} (store : NativeStructure (Multiset Item))
    {out : Item → Multiset Item → Prop} (reactions : Reactions Item Event)

/-- One take per independent firing permits separate input piles even
when several workers return indistinguishable atoms. The residual
observations are made after recombination, so a gate selecting any
one of their replies still admits every eligible winner. -/
theorem occurrence_outcomes
    (semantics : moves store = joint (Step out) reactions.fires)
    (determined : ∀ ⦃x a b⦄, out x a → out x b → a = b)
    (compatible : Reactions.Compatible out reactions)
    {piles answers : List (Multiset Item)}
    (jobs : List.Forall₂ (fun u v => v ∈ results (Step out) u) piles answers) :
    let remaining := residual reactions.fires
    (∀ test, store.sat Env.closed (mayFinish test) piles.sum ↔
      ∃ last ∈ results remaining answers.sum, store.sat Env.closed test last) ∧
    (∀ test, store.sat Env.closed (allResults test) piles.sum ↔
      ∀ last ∈ results remaining answers.sum, store.sat Env.closed test last) ∧
    (Cyclic (moves store) piles.sum ↔ Cyclic remaining answers.sum) ∧
    (store.sat Env.closed diverges piles.sum ↔ ¬ Terminates remaining answers.sum) := by
  obtain ⟨endpoints, cycles, terms⟩ := reactions.resume out determined compatible jobs
  refine ⟨fun test => ?_, fun test => ?_, ?_, ?_⟩
  · rw [mayFinish_iff, semantics, endpoints]
  · rw [allResults_iff, semantics, endpoints]
  · rw [semantics]
    exact cycles
  · rw [diverges_iff, semantics, terms]

end Occurrences

end Mettapedia.OSLF.NativeTypes.GeneratedLogic.Scheduling
