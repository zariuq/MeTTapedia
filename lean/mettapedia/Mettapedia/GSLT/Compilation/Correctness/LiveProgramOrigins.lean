module

public import Mettapedia.GSLT.Compilation.Correctness.LiveScheduleControls
public import Mettapedia.GSLT.Compilation.Correctness.OrderedInterpretationChoices

/-!
# A successful queue cannot recover its interpretation

The two legal interpretations use the two original guards in different
orders. They give exactly the same queue and the same typed proof trees.
The chosen origins cannot be recovered from those data, even when the
whole log of that queue and the same proposed conversion ledger are
available. Keeping the checked interpretation resolves the ambiguity.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.AuthoredStages.Derived.Ordered.ConvertedJobs

open Native.Copying.Converting (jobs Submission one_run)
open Native.Copying.Converting renaming pair → pairPrograms, issue → issuePath
open Native.Converted (client server)
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.FrameContinuation.Controls
  (X entry)

set_option maxHeartbeats 600000 in
theorem same_jobs : jobs before original path = jobs before original flipped := by
  have event (e : Arrow) (part : e ∈ path.entries) :
      (exchange e).phase.send (original.call before) =
        e.phase.send (original.call before) := by
    rw [call]
    simp only [path,route,List.mem_cons,List.not_mem_nil,or_false] at part
    rcases part with rfl | rfl <;> rfl
  have ports (e : Arrow) (part : e ∈ path.entries) :
      (exchange e).phase.image.ports ((exchange e).phase.selected before original.proof).ports =
        e.phase.image.ports (e.phase.selected before original.proof).ports := by
    simp only [path,route,List.mem_cons,List.not_mem_nil,or_false] at part
    rcases part with rfl | rfl <;>
      simp only [exchange,original,request,child,Native.Copying.Phase.selected,
        Native.Copying.Phase.select,Native.Copying.Phase.receipt,Native.Copying.Phase.records,
        ordinal.1,ordinal.2.1] <;> rfl
  simp only [jobs,flipped,List.map_map]
  apply congrArg (List.cons _)
  apply List.map_congr_left
  intro e part
  simp only [Function.comp_apply,event e part,ports e part]

abbrev library := pairPrograms client old.definition server new.definition

theorem same_run :
    ∃ n : ℕ, ∀ m ≥ n, ∃ logs : List (Live.Packet library),
      logs.map Live.observations = jobs before original path ∧
      logs.map Live.observations = jobs before original flipped ∧
      (∀ log ∈ logs, log.depth = m) ∧
      Live.execute library X entry.frame (1 : ℕ) logs := by
  obtain ⟨n,h⟩ := one_run X entry.frame (1 : ℕ) admitted_flip (fun _ => rfl) (fun _ => rfl)
  refine ⟨n,fun m le => ?_⟩
  obtain ⟨logs,order,levels,done⟩ := h m le
  refine ⟨logs,order.trans same_jobs.symm,order,?_,done⟩
  intro p hp
  have dep : Live.depthAt library p.index m = m := by cases p.index <;> rfl
  exact (levels p hp).2.trans dep

/-- No function of this common run, ledger and list of typed trees
can reconstruct both origin lists. -/
theorem origins_lost (d : Submission)
    (recover : List (Live.Packet library) → Submission →
      List (TypedConversion.Tree (sites new.entry).Site) → report) :
    ∃ logs, Live.execute library X entry.frame (1 : ℕ) logs ∧
      logs.map Live.observations = jobs before original path ∧
      logs.map Live.observations = jobs before original flipped ∧
      (recover logs d ((issuePath before original path d).records.map (·.proof)) ≠
        issuePath before original path d ∨
       recover logs d ((issuePath before original flipped d).records.map (·.proof)) ≠
        issuePath before original flipped d) := by
  obtain ⟨n,h⟩ := same_run
  obtain ⟨logs,first,second,_,done⟩ := h n le_rfl
  refine ⟨logs,done,first,second,?_⟩
  rw [equal_typed_trees d d]
  by_cases eq : recover logs d ((issuePath before original flipped d).records.map (·.proof)) =
      issuePath before original path d
  · exact Or.inr (fun m => distinguished d d (eq.symm.trans m))
  · exact Or.inl eq


open Native.Copying.Converting (targets cuts Accepted certify check deferComparisons)

theorem identical_targets :
    targets (sites old.entry) (sites new.entry) original flipped =
      targets (sites old.entry) (sites new.entry) original path := by
  have eq := congrArg (fun js => js.tail.flatMap (fun x : Live.Requirement Bool => x.ports.equalities))
    same_jobs
  simp only [jobs,List.tail_cons,List.flatMap_map] at eq
  exact eq.symm

theorem identical_cuts :
    cuts (sites old.entry) (sites new.entry) original flipped =
      cuts (sites old.entry) (sites new.entry) original path := by
  unfold cuts
  erw [identical_calls]
  rfl

theorem identical_checks (d : Submission) :
    certify client (sites old.entry) server (sites new.entry) original flipped d =
      certify client (sites old.entry) server (sites new.entry) original path d := by
  unfold certify
  erw [identical_cuts,identical_targets,identical_inside]

/-- The ambiguity persists with an actual, shared verified ledger. -/
theorem shared_ledger :
    Native.Copying.Converting.submit client (sites old.entry) server (sites new.entry)
      original question path selectedProof 0 ∧
    (∃ n, Native.Copying.Converting.submit client (sites old.entry) server (sites new.entry)
      original question flipped selectedProof n) ∧
    issuePath before original path selectedProof ≠ issuePath before original flipped selectedProof := by
  refine ⟨certificate_checks.1,?_,distinguished _ _⟩
  have pre : Accepted client (sites old.entry) server (sites new.entry)
      ⊤ ⊤ original question flipped :=
    admitted_flip.more (fun _ _ _ => trivial) (fun _ _ _ => trivial)
  obtain ⟨n,ready⟩ := (Native.Copying.Converting.accepted_iff
    deferComparisons deferComparisons original question flipped).mpr pre
  refine ⟨n,?_⟩
  rw [Native.Copying.Converting.submit,Bool.and_eq_true,identical_checks]
  exact ⟨ready,(Bool.and_eq_true _ _).mp both_proved.1 |>.2⟩

end Mettapedia.GSLT.Compilation.Correctness.AuthoredStages.Derived.Ordered.ConvertedJobs
