module

public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.DivisionMethod
public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.HalvingsMethod
public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.ShortcutMethod
public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.EuclidMethod
public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.HalvesMethod
public meta import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.Text
import all Init.Data.Repr
import all Lean.Level

/-!
# Simultaneous induction including all arithmetic workers

An arithmetic call can use a method justified by conversions.
Those conversions may themselves use arithmetic. The repeated-
subtraction and bounded-rounds premises introduce two more
judgments in this induction. At each inference only the evidence
for its own preceding premises is used.
-/

@[expose] public section

set_option autoImplicit false
set_option maxRecDepth 32768
set_option Elab.async false
set_option smartUnfolding false

namespace Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource

open Mettapedia.GSLT.LanguageDef.ModuleSource hiding Expr Theory
open Mettapedia.GSLT.LanguageDef.Parametric
open Mettapedia.GSLT.Compilation.Correctness
open Mettapedia.GSLT.Compilation.Correctness.JudgmentsWithProofs
open Mettapedia.OSLF.Binding
open FamilyFormation
open Articles (Judged)
open GuardedPremises (Query)
open Files (Names Issued)
open Ordinary (From)
open CoreReadback (Book)
open ValueWords (reading)
open ValueNumbers (Family)
open CodedDerivations
open scoped UnseenValues
open scoped Mettapedia.GSLT.Compilation.Correctness.CodedDerivations.Values

namespace ValueOperations

noncomputable section

variable {N : Type} {U other : Nat} {R : Book N U} {i : N}

abbrev direct := methodSites ++ ShortcutReading.sites ++ HalvingsReading.sites

theorem all_methods : Focus.Covers (judgment% "computes")
    (direct ++ LoopJudgments.sites ++ EuclidReading.sites ++ HalvesReading.sites) [] (fun _ => false) :=
  ⟨by kernel_reflexivity,by simp⟩

theorem all_subtractions : Focus.Covers (judgment% "takes") RepetitionReading.sites [] (fun _ => false) :=
  ⟨by kernel_reflexivity,by simp⟩

theorem all_rounds : Focus.Covers (judgment% "rounds") RoundsReading.sites [] (fun _ => false) :=
  ⟨by kernel_reflexivity,by simp⟩

abbrev All (R : Book N U) (other : Nat) (i : N) (q : Query Judged (Names N)) :=
  Evidence R other i q ∧ Takes R other i q ∧ Rounds R other i q

variable (ok : Family R i) (coherent : Coherent R) (C : GuardedPremises.Interpretation (Names N))
    (regular : R.Steps C ordinarySites (reading R other))

include ok coherent in
theorem direct_steps : Steps R other i C direct :=
  ((methodSteps ok (.spines coherent.stable) C).append (shortcut ok coherent.stable C)).append
    (halvings ok coherent.stable C)

include ok coherent regular

set_option maxHeartbeats 1500000 in
theorem all_closed : (pageOf logicText).Closed (Names N) (All R other i) := by
  have old := (closedOf_split _ C (ofClaims_of_fits fits_logic) _).mp
    (((pageOf logicText).closed_logic (Names N) C _).mpr R.closed)
  refine ((pageOf logicText).closed_logic _ C _).mp
    ((closedOf_split _ C (ofClaims_of_fits fits_logic) _).mpr
      ⟨fun mem => ⟨⟨⟨old.hypothesis mem,R.under_assumptions mem⟩,given mem⟩,takes_given mem,rounds_given mem⟩,?_⟩)
  intro s Γ _ σ θ facts ps
  have source := old.rule s Γ trivial σ θ facts (fun a mem => by
    obtain ⟨q,rfl⟩ := ofClaims_of_fits fits_logic s a mem
    exact (ps _ mem).1.1.1)
  refine ⟨?_,?_,?_⟩
  · by_cases target : ((pageOf logicText).conclusion s).head.index = .inl (judgment% "eq")
    · rcases comparisons.cases s target with chosen | impossible
      · unfold part at chosen
        rw [List.filterMap_append,List.mem_append] at chosen
        rcases chosen with ordinary | call
        · refine ⟨regular _ ordinary Γ σ θ facts ?_,unrelated _ ?_⟩
          · intro a mem
            obtain ⟨_,rfl⟩ := ofClaims_of_fits fits_logic s a mem
            exact (ps _ mem).1.1
          · change ((pageOf logicText).conclusion s).head.index ≠ _
            rw [target]
            nofun
        · refine operationSteps ok C _ call Γ σ θ facts ?_
          intro a mem
          obtain ⟨_,rfl⟩ := ofClaims_of_fits fits_logic s a mem
          exact (ps _ mem).1
      · cases impossible
    by_cases method : ((pageOf logicText).conclusion s).head.index = .inl (judgment% "computes")
    · rcases all_methods.cases s method with chosen | impossible
      · unfold part at chosen
        rw [List.filterMap_append,List.filterMap_append,List.filterMap_append,
          List.mem_append,List.mem_append,List.mem_append] at chosen
        rcases chosen with ((basic | divisionCase) | euclidCase) | digitCase
        · refine direct_steps ok coherent C _ basic Γ σ θ facts ?_
          intro a mem
          obtain ⟨_,rfl⟩ := ofClaims_of_fits fits_logic s a mem
          exact (ps _ mem).1
        · refine (division ok C _ divisionCase Γ σ θ facts ?_).1
          intro a mem
          obtain ⟨_,rfl⟩ := ofClaims_of_fits fits_logic s a mem
          exact ⟨(ps _ mem).1,(ps _ mem).2.1⟩
        · refine (euclid ok C _ euclidCase Γ σ θ facts ?_).1
          intro a mem
          obtain ⟨_,rfl⟩ := ofClaims_of_fits fits_logic s a mem
          exact ⟨(ps _ mem).1,(ps _ mem).2.2⟩
        · refine (halves ok coherent C _ digitCase Γ σ θ facts ?_).1
          intro a mem
          obtain ⟨_,rfl⟩ := ofClaims_of_fits fits_logic s a mem
          exact ⟨(ps _ mem).1,(ps _ mem).2.2⟩
      · cases impossible
    · exact ⟨⟨source,R.elsewhere _ target⟩,unrelated _ method⟩
  · by_cases take : ((pageOf logicText).conclusion s).head.index = .inl (judgment% "takes")
    · rcases all_subtractions.cases s take with chosen | impossible
      · refine (repetition ok coherent.stable C _ chosen Γ σ θ facts ?_).2
        intro a mem
        obtain ⟨_,rfl⟩ := ofClaims_of_fits fits_logic s a mem
        exact ⟨(ps _ mem).1,(ps _ mem).2.1⟩
      · cases impossible
    · exact takes_elsewhere _ take
  · by_cases rounds : ((pageOf logicText).conclusion s).head.index = .inl (judgment% "rounds")
    · rcases all_rounds.cases s rounds with chosen | impossible
      · refine (rounds_rule ok coherent C _ chosen Γ σ θ facts ?_).2
        intro a mem
        obtain ⟨_,rfl⟩ := ofClaims_of_fits fits_logic s a mem
        exact ⟨(ps _ mem).1,(ps _ mem).2.2⟩
      · cases impossible
    · exact rounds_elsewhere _ rounds

theorem all_evidence {q : Query Judged (Names N)} (seen : From (Issued R.old) q) :
    All R other i q := by
  refine seen _ (all_closed ok coherent C regular) ?_
  intro ps goal law all
  refine ⟨⟨⟨(pageOf logicText).derivesBy_holds _ _ law (fun a mem => (all a mem).1.1.1),
    R.elsewhere goal ?_⟩,unrelated _ ?_⟩,takes_elsewhere _ ?_,rounds_elsewhere _ ?_⟩
  all_goals
    rcases law with test | line
    · cases test; nofun
    · cases line with
      | line _ hit => obtain ⟨_,_,rfl⟩ := hit; nofun

theorem all_functions : Directory R other i := by
  intro Ω hs h op fn seen
  exact (all_evidence ok coherent C regular seen).1.2 _ _ _ rfl

theorem all_arithmetic : R.Steps C CoreReadback.arithmetic (reading R other) :=
  arithmetic ok C (all_functions ok coherent C regular)

end
end ValueOperations
end Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource
