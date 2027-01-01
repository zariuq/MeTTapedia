module

public import Mettapedia.GSLT.Compilation.EvaluationRootSteps
public import Mettapedia.GSLT.Control.EvaluationMust

/-! # Universal eventual values of the emitted root evaluator

The observer matches a final machine wrapper carrying an accepted object.
Returning passes through an administrative state and every contraction has
a ready phase. The emitted step characterization excludes an alternative
administrative exit, including on an unsuccessful branch.

The target in this comparison is the generated table with fixed
request inputs. The source machine retains its declared reduction.
-/

@[expose] public section

set_option autoImplicit false
namespace Mettapedia.GSLT.Compilation.EvaluationMachineLowering.RootExecution
open Mettapedia.OSLF.MeTTaIL.Syntax
open Mettapedia.OSLF.MeTTaIL.ReferenceStep.Fixed (Step)
open Mettapedia.OSLF.MeTTaIL.Engine (RelationEnv)
open Mettapedia.GSLT.Control (Declaration)
open Mettapedia.GSLT.Control.AuthoredEvaluation (Machine SourceStep Report sourceReport)
open Mettapedia.GSLT.InevitableObservation (Inevitable)

def valueReport (accept : Pattern → Bool) : Report → Bool
  | .value v => accept v
  | _ => false

def doneValue (n : Layout) (sort : String) (accept : Pattern → Bool) (out : Pattern) : Prop :=
  ∃ v, out = value n sort v ∧ accept v = true

private theorem published_value (m : Machine) (env : RelationEnv) (accept : Pattern → Bool) (t : Pattern) :
    (sourceReport env m.language m.spec t).any (valueReport accept) = true ↔
      m.spec.declaration.isValue t = true ∧ accept t = true := by
  cases h : m.spec.declaration.isValue t with
  | true => simp [sourceReport,Declaration.decompose,h,valueReport]
  | false =>
    simp only [sourceReport,Declaration.decompose,h,Bool.false_eq_true,↓reduceDIte]
    cases m.spec.declaration.focusOf () t h with
    | blocked => simp [Declaration.Focus.decomposition,valueReport]
    | redex =>
      simp only [Declaration.Focus.decomposition]
      split <;> simp [valueReport]

private theorem single_before {X : Type} {step : X → X → Prop} {hit : X → Prop} {s t : X}
    (exactly : ∀ u, step s u ↔ u = t) (after : Inevitable step hit t) : Inevitable step hit s :=
  .progress ⟨t,(exactly t).mpr rfl⟩ (fun u e => (exactly u).mp e ▸ after)

section
variable {m : Machine} {n : Layout} {target : LanguageDef.Source} {sort : String}
variable (checked : check m n target sort = true) (guestEnv targetEnv : RelationEnv) (accept : Pattern → Bool)
include checked guestEnv

private theorem value_run {t : Pattern} (ground : Ground (alphabet m.language sort) t)
    (yes : m.spec.declaration.isValue t = true) (ok : accept t = true) :
    Inevitable (Step targetEnv target) (doneValue n sort accept) (load n sort t) := by
  have move := step_iff checked guestEnv targetEnv ground (p := .eval) trivial
  have ret := step_iff checked guestEnv targetEnv ground (p := .returning) yes
  change Inevitable _ _ (wire n sort .eval t)
  apply single_before (t := wire n sort .returning t)
  · intro u; rw [move]; constructor
    · rintro ⟨_,_,rfl,hop⟩
      cases hop with
      | result => rfl
      | ready no => simp [yes] at no
    · rintro rfl; exact ⟨_,_,rfl,.result yes⟩
  apply single_before (t := wire n sort .done t)
  · intro u; rw [ret]; constructor
    · rintro ⟨_,_,rfl,hop⟩; cases hop; rfl
    · rintro rfl; exact ⟨_,_,rfl,.halt⟩
  exact .hit ⟨t,rfl,ok⟩

private theorem realize {t : Pattern} (ground : Ground (alphabet m.language sort) t)
    (wins : Inevitable (SourceStep guestEnv m.language m.spec)
      (fun x => m.spec.declaration.isValue x = true ∧ accept x = true) t) :
    Inevitable (Step targetEnv target) (doneValue n sort accept) (load n sort t) := by
  induction wins with
  | hit h => exact value_run checked guestEnv targetEnv accept ground h.1 h.2
  | @progress s live _ ih =>
    obtain ⟨v,source⟩ := live
    have nonvalue := ((source_step_iff (check_parts checked).1 guestEnv).mp source).1
    have move := step_iff checked guestEnv targetEnv ground (p := .eval) trivial
    change Inevitable _ _ (wire n sort .eval s)
    apply single_before (t := wire n sort .reduce s)
    · intro u; rw [move]; constructor
      · rintro ⟨_,_,rfl,hop⟩
        cases hop with
        | result yes => simp [yes] at nonvalue
        | ready => rfl
      · rintro rfl; exact ⟨_,_,rfl,.ready nonvalue⟩
    have reduce := step_iff checked guestEnv targetEnv ground (p := .reduce) nonvalue
    apply Inevitable.progress ⟨_,(reduce _).mpr ⟨.eval,v,rfl,.contract source⟩⟩
    intro w fire
    obtain ⟨p,u,rfl,hop⟩ := (reduce w).mp fire
    cases hop with
    | contract step => exact ih u step (source_preserves checked guestEnv ground step)

private theorem reflect {w : Pattern} (wins : Inevitable (Step targetEnv target) (doneValue n sort accept) w) :
    ∀ p t, Ground (alphabet m.language sort) t → Licensed m p t → w = wire n sort p t →
      Inevitable (SourceStep guestEnv m.language m.spec)
        (fun x => m.spec.declaration.isValue x = true ∧ accept x = true) t := by
  induction wins with
  | @hit w observed =>
    rintro p t _ valid rfl
    obtain ⟨v,e,ok⟩ := observed
    obtain ⟨rfl,rfl⟩ := (wire_inj n sort (q := .done)).mp e
    exact .hit ⟨valid,ok⟩
  | @progress w live _ ih =>
    rintro p t tree valid rfl
    obtain ⟨z,first⟩ := live
    obtain ⟨q,u,eq,hop⟩ := (step_iff checked guestEnv targetEnv tree valid z).mp first
    cases hop with
    | ready no => exact ih z first .reduce _ tree no eq
    | result yes => exact ih z first .returning _ tree yes eq
    | halt => exact ih z first .done _ tree valid eq
    | contract step =>
      refine .progress ⟨u,step⟩ ?_
      intro y sy
      have move := (step_iff checked guestEnv targetEnv tree (p := .reduce) valid _).mpr
        ⟨.eval,y,rfl,.contract sy⟩
      exact ih _ move .eval y (source_preserves checked guestEnv tree sy) trivial rfl

/-- All maximal *physical* runs reach a matching final wrapper exactly
when all maximal settled executions publish the corresponding value.
The check is on the concrete emitted language and accepts the root-only
constructor fragment. The observer never matches a value inside a frame. -/
theorem physical_value_must {t : Pattern} (ground : Ground (alphabet m.language sort) t) :
    Inevitable (Step targetEnv target) (doneValue n sort accept) (load n sort t) ↔
      Mettapedia.GSLT.Control.AuthoredEvaluation.Must.EveryRun m guestEnv (valueReport accept) t := by
  rw [Mettapedia.GSLT.Control.AuthoredEvaluation.Must.source_iff]
  have observed : (fun x => (sourceReport guestEnv m.language m.spec x).any (valueReport accept) = true) =
      fun x => m.spec.declaration.isValue x = true ∧ accept x = true :=
    funext fun _ => propext (published_value ..)
  rw [observed]
  exact ⟨fun win => reflect checked guestEnv targetEnv accept win .eval t ground trivial rfl,
    realize checked guestEnv targetEnv accept ground⟩

/-- The finite settled worklist and the universal observation of the emitted
machine agree whenever the worklist has reached a decision. Their two
execution budgets count different operations. -/
theorem decided_value_must {t : Pattern} (ground : Ground (alphabet m.language sort) t) (rounds : Nat)
    (finished : Mettapedia.GSLT.Control.AuthoredEvaluation.Must.query m guestEnv (valueReport accept) rounds t ≠ .pending) :
    Mettapedia.GSLT.Control.AuthoredEvaluation.Must.query m guestEnv (valueReport accept) rounds t = .yes ↔
      Inevitable (Step targetEnv target) (doneValue n sort accept) (load n sort t) :=
  (Mettapedia.GSLT.Control.AuthoredEvaluation.Must.query_decided m guestEnv (valueReport accept) t rounds finished).trans
    (physical_value_must checked guestEnv targetEnv accept ground).symm

end
end Mettapedia.GSLT.Compilation.EvaluationMachineLowering.RootExecution
