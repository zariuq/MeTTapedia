module

public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.ScheduleExpansion
public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.ScheduleChoiceHistory

/-!
# Transport of natural questions and separation of their answers

The large eliminator observes the predecessor and the zero case.
Translation therefore separates all small-policy literals as well.
The same reasoning excludes a proposition as the type of the
selector in arithmetic with either policy.
-/

@[expose] public section

set_option autoImplicit false
set_option maxRecDepth 32768
set_option smartUnfolding false
set_option Elab.async false

namespace Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource

open Mettapedia.GSLT.Compilation.Correctness
open CodedDerivations (Places)
open Mettapedia.Languages.Lean.Spec
open _root_.Lean (Name)
open SelectedSpine (Host)

namespace BranchSchedule

noncomputable section

open TypeGeneration (ShapeLaws Identifies Proposition)
open ReadbackTerms (Entered)
open InversionTransfer (natSmallTranslate)
open NatLitArith (litE natE)

variable {xs : List Command} {U i j : Nat} {large : Bool} {Γ : List LocalDecl} {x y T : Expr}
    {P : Name → Prop} {N : Type} [DecidableEq N] {D : Index N} {f : Key → N}
    (good : ordered [] xs = true) (used : Entry.standard .natural ∈ published xs)
include good used

theorem enlarge_question {K : Type} [DecidableEq K] {E : Index K} {g : Key → K}
    (M : Places N) (assigned : Labels D f xs) (L : Places K) (other : Labels E g xs)
    (coherent : SpineConditions false xs U) (F : Host N) (G : Host K)
    (input : Question M D f false xs U x y T F) :
    Question L E g true xs U (natSmallTranslate x) (natSmallTranslate y) (natSmallTranslate T) G :=
  question_of_comparison L E other true good G
    (enlarge good used ((question M D assigned false good coherent _ _ _ F).mp input))

theorem literals (laws : ShapeLaws (finalTheory true xs) U .safe P)
    (ctx : Entered .introduced U P (finalTheory large xs) .safe Γ)
    (comparison : Revision.Derives (finalTheory large xs) U .safe Γ (litE i) (litE j) T) :
    i = j := by
  cases large with
  | true => exact literal_result good used laws ctx comparison
  | false =>
    have shift := (expansion good used).interprets.morphism U
    exact literal_result good used laws (TypeGeneration.translated shift ctx)
      (enlarge good used comparison)

theorem not_identified (laws : ShapeLaws (finalTheory true xs) U .safe P)
    (ctx : Entered .introduced U P (finalTheory large xs) .safe Γ) :
    ¬ Identifies (finalTheory large xs) U .safe Γ natE := by
  intro single
  have basis := (installed large good used).basis (U := U) (s := .safe) (Γ := Γ)
  exact Nat.zero_ne_one (literals good used laws ctx (single (basis.numeral 0) (basis.numeral 1)))

variable (support : published xs ⊆ fourTopics)
include support

theorem four_literals (M : Places N) (assigned : Labels D f xs) (large : Bool)
    (U i j : Nat) (F : Host N) : Question M D f large xs U (litE i) (litE j) natE F ↔ i = j := by
  rw [question M D assigned large good (four_conditions support good large U)]
  have laws := (four_inversion support good true U (exportedNames xs)).1
  refine ⟨literals good used laws .initial,?_⟩
  rintro rfl
  exact (installed large good used).basis.numeral i

theorem four_selector {R yes no op c : Expr} {a b d : Bool}
    (ctx : Entered .introduced U P (finalTheory large xs) .safe Γ)
    (table : ConditionalRounds.Table (finalTheory large xs) U .safe Γ R yes no op c a b d) :
    ¬ Proposition (finalTheory large xs) U .safe Γ R ∧
      CommonCalls.Operations (finalTheory large xs) U .safe Γ R op c := by
  have separate := not_identified good used (four_inversion support good true U P).1 ctx
  refine ⟨?_,table.support.resolve_right separate⟩
  intro small
  have laws := (four_inversion support good large U P).1
  exact separate (laws.selector (generation large good) ctx (equivalence_only large good).proof_records
    small (table.ff.symm.trans table.ff) table.first table.second)

end
end BranchSchedule
end Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource
