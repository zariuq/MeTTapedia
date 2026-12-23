module

public import Mettapedia.GSLT.Compilation.Correctness.VerifiedAssignmentsPremises

/-!
# Branch occurrences and the enclosing binder

Replay the list of premises at each branch in order. The source
visits the same query twice. Body uses the captured S and the
returned U in the telescope extended by the single local T.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.AuthoredStages.Derived.Ordered.Split.OpenJob.Verified

open Mettapedia.OSLF.MeTTaIL Syntax Match ReferenceStep
open Mettapedia.GSLT.LanguageDef WellSorted
open Mettapedia.OSLF.MeTTaIL.ContextSubstitution (Assignment)
open Batch.Phase (direct front back)

open Engine (RelationEnv)
open VerifiedAssignments (CheckedPort CheckedPorts)
open TypedOccurrences (Formation Demand)

variable {Γ Δ : List TypeExpr} {u : Pattern}

theorem branch_ports (l : Leg) (a : Typed Γ u) :
    Panel (env l) Γ (frame l) (row l).locals (initial l u) (rule l).premises
      (row l).premises (step l u :: guards l u) (initial l u) := by
  obtain ⟨first,second,early,late⟩ := read_queries u
  have kept := branch_fields l a
  cases l
  · exact CheckedPorts.more (leaf_request .source a) kept
      (CheckedPorts.more (fresh_request .source u) kept
        (CheckedPorts.more (query_read first rfl) kept
          (CheckedPorts.more (query_read second rfl) kept (final_fields .source u))))
  · exact CheckedPorts.more (leaf_request .early a) kept
      (CheckedPorts.more (fresh_request .early u) kept
        (CheckedPorts.more (query_read early rfl) kept (final_fields .early u)))
  · exact CheckedPorts.more (leaf_request .late a) kept
      (CheckedPorts.more (query_read late rfl) kept (final_fields .late u))

theorem run_branch (l : Leg) (a : Typed Γ u) : Run (env l) Γ (branch l u) := by
  obtain ⟨start,finish⟩ := branch_typed (Γ := Γ) (p := u) l
  refine fire (i := rootIndex l) (form := row l) (r := rule l)
    (x := (branch l u).start) (y := (branch l u).finish)
    (by cases l <;> decide) (by cases l <;> rfl) (declared l).1
    (start.mpr a) ?_ (branch_fields l a) (branch_ports l a) (reduced l u) (finish.mpr a)
  rw [matched]
  exact List.mem_cons_self

theorem under_box {E : RelationEnv} {c : Call}
    (start : Typed (T::Γ) c.start) (finish : Typed (T::Γ) c.finish)
    (h : Run E (T::Γ) c) : Run E Γ (Batch.enclosed c) := by
  refine fire (i := 0) (form := bindingSite) (r := body.written)
    (x := body.wrap c.start) (y := body.wrap c.finish)
    (bs := BindingField.initial c.start) (final := BindingField.final c.start c.finish)
    (ws := [BindingField.answer c.start c.finish c.proof]) (by decide)
    rfl (declared .source).2.2.2 (group.mpr start) ?_ ?_ ?_
    (body.reduct c.start c.finish) (group.mpr finish)
  · rw [body.head];exact List.mem_cons_self
  · exact Fields.put rfl start (Fields.vacant rfl Fields.nil)
  · refine CheckedPorts.more (mid := BindingField.final c.start c.finish)
      (CheckedPort.invoke (s := .fvar "S") (t := .fvar "U")
        (x := c.start) (y := c.finish) (w := c.proof) (ms := BindingField.output c.finish)
        rfl (.ordinary _ _ _ _ _ List.nil_suffix) body.depth.symm
        (body.request c.start c.finish) h ?_ (BindingField.Schema.resolved c.start c.finish))
      (Fields.put rfl start (Fields.put rfl finish Fields.nil))
      (CheckedPorts.stop
        (.supplied (by intro eq; cases eq) (.supplied (by intro eq; cases eq) .nil)))
    rw [body.depth,body.matched]
    exact List.mem_cons_self

theorem run_box (l : Leg) (a : Typed (T::Γ) u) : Run (env l) Γ (box l u) :=
  under_box ((branch_typed l).1.mpr a) ((branch_typed l).2.mpr a) (run_branch l a)

#print axioms run_branch
#print axioms under_box
#print axioms run_box

end Mettapedia.GSLT.Compilation.Correctness.AuthoredStages.Derived.Ordered.Split.OpenJob.Verified
