module

public import Mettapedia.GSLT.Compilation.Correctness.OrderedConvertedChecks

/-!
# The installed equations justify the concrete conversion test

The three selected equalities are actual forward instances of the
authored equations. Their kernel relations are contained in the
respective generated theories. Thus the finite replay justifies
the computations in those theories without assuming decidability
of their general conversion relation.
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

abbrev original := request choices b
abbrev path := route choices 1

theorem lower (env : RelationEnv) : (equivalentSetoid env old.definition).r b a := by
  have used : EquationClosure.Instance .schematic env old.definition
      (equivalentSetoid env old.definition) clientLaw .forward 0 b a := by
    unfold EquationClosure.Instance
    dsimp only
    rw [ite_eq_left (by decide +kernel)]
    exact ⟨rfl,[],List.mem_cons_self,[],_,.equationalNil _,rfl⟩
  rw [← equivalent_fixed]
  exact .rel _ _ (.apply .hole (.inr ⟨clientLaw,by rw [checks.1];exact List.mem_cons_self,
    .forward,0,used⟩))

theorem reply (env : RelationEnv) : (equivalentSetoid env new.definition).r d c := by
  have used : EquationClosure.Instance .schematic env new.definition
      (equivalentSetoid env new.definition) replyLaw .forward 0 d c := by
    unfold EquationClosure.Instance
    dsimp only
    rw [ite_eq_left (by decide +kernel)]
    exact ⟨rfl,[],List.mem_cons_self,[],_,.equationalNil _,rfl⟩
  rw [← equivalent_fixed]
  exact .rel _ _ (.apply .hole (.inr ⟨replyLaw,by rw [checks.2.1];exact List.mem_cons_self,
    .forward,0,used⟩))

theorem transition (env : RelationEnv) : (equivalentSetoid env new.definition).r pending resume := by
  have used : EquationClosure.Instance .schematic env new.definition
      (equivalentSetoid env new.definition) join .forward 0 pending resume := by
    unfold EquationClosure.Instance
    dsimp only
    rw [ite_eq_left (by decide +kernel)]
    exact ⟨rfl,[],List.mem_cons_self,[],_,.equationalNil _,rfl⟩
  rw [← equivalent_fixed]
  exact .rel _ _ (.apply .hole (.inr ⟨join,by rw [checks.2.1];exact List.mem_cons_of_mem _ List.mem_cons_self,
    .forward,0,used⟩))

theorem sound_collapse (env : RelationEnv) (s t : Pattern)
    (h : (Setoid.ker (Native.Converted.collapse a b)).r s t) :
    (equivalentSetoid env old.definition).r s t := by
  let X := equivalentSetoid env old.definition
  have same (u : Pattern) : X.r u (Native.Converted.collapse a b u) := by
    unfold Native.Converted.collapse
    split
    · subst u; exact lower env
    · exact X.iseqv.refl _
  have eq : Native.Converted.collapse a b s = Native.Converted.collapse a b t := h
  exact X.iseqv.trans (same s) (by rw [eq];exact X.iseqv.symm (same t))

theorem sound_normalize (env : RelationEnv) (s t : Pattern)
    (h : (Setoid.ker normalize).r s t) : (equivalentSetoid env new.definition).r s t := by
  let X := equivalentSetoid env new.definition
  have same (u : Pattern) : X.r u (normalize u) := by
    unfold normalize
    split
    · subst u; exact transition env
    · split
      · subst u; exact reply env
      · exact X.iseqv.refl _
  have eq : normalize s = normalize t := h
  exact X.iseqv.trans (same s) (by rw [eq];exact X.iseqv.symm (same t))

abbrev Checked (env : RelationEnv) (X : Setoid Pattern) :=
  Accepted client (sites old.entry) env (sites new.entry)
    (equivalentSetoid client old.definition) X original question path

theorem accepted : Checked server (equivalentSetoid server new.definition) := by
  have finite := (Native.Copying.Converting.replay client (sites old.entry)
    server (sites new.entry) (Native.Converted.test a b) verify original question path).sound
    0 confirmed.1
  exact finite.more (sound_collapse client) (sound_normalize server)

theorem eventual (hints next : List Pattern) :
    ∃ n, (Native.Copying.Converting.replay client (sites old.entry) server (sites new.entry)
      (TypedConversion.conditional client old.definition hints)
      (TypedConversion.conditional server new.definition next)
      original question path).run n :=
  (Native.Copying.Converting.accepted_iff ..).mpr accepted

#print axioms transition
#print axioms accepted
#print axioms eventual

end Mettapedia.GSLT.Compilation.Correctness.AuthoredStages.Derived.Ordered.ConvertedJobs
