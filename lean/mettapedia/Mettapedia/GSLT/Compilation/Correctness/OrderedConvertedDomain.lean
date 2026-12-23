module

public import Mettapedia.GSLT.Compilation.Correctness.OrderedConvertedRecords

/-!
# Exact dynamic obligations of the installed converted job

The proof requires the D reply, the conversion to Wrap(C) and the
conversion Pending = Resume. The second equation cannot be replaced
by availability of both independent contractions. Choosing the first
guard twice also fails, even though its receiving events agree.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.AuthoredStages.Derived.Ordered.ConvertedJobs

open Mettapedia.OSLF.MeTTaIL Syntax Match ReferenceStep
open Engine (RelationEnv)

open Native.Copying (Phase)
open Native.Copying.Converting (Accepted)
open Native.Converted (a b c d obj client server rival law)
open Native.Receipts (index)
open TypedConversion renaming Tree → Receipt
open AuthoredCompilation (Declaration)
open ModuleGrammar

open Native.Copying.Converting (Satisfies inside changes)
open ConversionReads (Ports)
open RelationReads (Available)

variable (env : RelationEnv) (X : Setoid Pattern)

theorem boundaries :
    Satisfies X (changes (path.term original.start) (path.term original.finish)
      (path.erase.steps (original.call before))) ↔ X.r pending resume := by
  rw [steps]
  change Satisfies X (changes start stop [one,two]) ↔ _
  rw [positions.2.2.2]
  simp [Satisfies]

theorem internal_iff :
    Satisfies X (inside before path.erase original.proof).equalities ↔ X.r d c := by
  rw [internal]
  simp [Satisfies,internalPairs]

theorem selected_iff :
    (∀ e ∈ path.entries,
      (e.phase.image.ports (e.phase.selected before original.proof).ports).available env new.definition X)
      ↔ [d] ∈ env.tuples "recorded" [c] ∧ X.r d c := by
  unfold path route
  simp only [List.forall_mem_cons,retained.1,retained.2]
  simp [copied,single,Ports.available,answer,Available,Engine.builtinRelationTuples,
    ConversionReads.Accepts,conversions]

theorem required :
    Checked env X ↔ [d] ∈ env.tuples "recorded" [c] ∧ X.r d c ∧ X.r pending resume := by
  have source := (accepted.support.mp accepted).1
  unfold Checked
  rw [accepted.support,and_iff_right source,boundaries,internal_iff,selected_iff]
  exact ⟨fun h => ⟨h.2.2.1,h.2.1,h.1⟩,fun h => ⟨h.2.2,h.2.1,h.1,h.2.1⟩⟩

theorem deployed : Checked env (equivalentSetoid env new.definition) ↔
    [d] ∈ env.tuples "recorded" [c] :=
  (required env _).trans (and_iff_left ⟨reply env,transition env⟩)

theorem no_bridge :
    ¬Checked server (Setoid.ker (Native.Converted.collapse c d)) ∧
    (Setoid.ker (Native.Converted.collapse c d)).r d c := by
  rw [required]
  refine ⟨fun h => ?_,?_⟩
  · exact (by decide +kernel : Native.Converted.collapse c d pending ≠
      Native.Converted.collapse c d resume) h.2.2
  · change Native.Converted.collapse c d d = Native.Converted.collapse c d c
    decide +kernel

theorem rejected : ¬ Checked rival (equivalentSetoid rival new.definition) := by
  rw [deployed]
  decide +kernel

theorem no_origin :
    ¬ Accepted client (sites old.entry) env (sites new.entry)
      (equivalentSetoid client old.definition) X original question (route choices 0) := by
  intro valid
  have ok := valid.2.2.2.2.2.1.1
  change (inside before (route choices 0).erase original.proof).covered = true at ok
  rw [no_cover] at ok
  contradiction

#print axioms required
#print axioms deployed
#print axioms no_bridge
#print axioms rejected
#print axioms no_origin

end Mettapedia.GSLT.Compilation.Correctness.AuthoredStages.Derived.Ordered.ConvertedJobs
