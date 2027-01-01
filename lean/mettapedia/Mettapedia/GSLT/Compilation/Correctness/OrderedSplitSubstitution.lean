module

public import Mettapedia.GSLT.Compilation.Correctness.OrderedSplitDomain
public import Mettapedia.GSLT.Compilation.Correctness.OrderedScopedBook

/-!
# A single installed proof with a local and an ambient variable

The schematic argument is Pair(^0,^1) beneath Box. Every assignment
retains the local ^0, lifts its ambient argument once and uses that
same value throughout the rule, the result records, the slow child
and both copies at Pair. The input application is prepared before
any assignment is chosen.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.AuthoredStages.Derived.Ordered.Split.OpenJob

open Mettapedia.OSLF.MeTTaIL Syntax Match ReferenceStep
open Engine (RelationEnv)

open Native (Image Layout Schedule)

open Native (Mark)
open Substitution (liftBVars liftBVars_zero)
open Batch.Phase (direct front back)

open ContextSubstitution (Assignment)
open Native.Scoped (prepare Application)

def argument := Pattern.apply "Pair" [.bvar 0,.bvar 1]
def inside := branch .source argument
def outside := box .source argument

def table : LanguageDef.Source := { LanguageDef.Source.empty "SplitRequests" with rewrites := book }

set_option maxHeartbeats 2500000 in
theorem accepted :
    (prepare 1 chosen table table inside).isSome ∧
    (prepare 1 chosen table table outside).isSome := by
  decide +kernel

def job := (prepare 1 chosen table table inside).get accepted.1
def wrapped := (prepare 1 chosen table table outside).get accepted.2

theorem prepared :
    prepare 1 chosen entry.language entry.language inside = some job ∧
    prepare 1 chosen entry.language entry.language outside = some wrapped := by
  have eq : entry.language.rewrites = table.rewrites := rules
  rw [Native.Scoped.prepare_book eq eq,Native.Scoped.prepare_book eq eq]
  exact ⟨(Option.some_get _).symm,(Option.some_get _).symm⟩

def fill (σ : Assignment) := Pattern.apply "Pair" [.bvar 0,liftBVars 0 1 (σ 0)]

set_option maxHeartbeats 2500000 in
theorem assigned (σ : Assignment) :
    job.specialize σ = branch .source (fill σ) ∧ wrapped.specialize σ = box .source (fill σ) :=
  by
    refine ⟨rfl,?_⟩
    change Call.mk 0
      (ContextSubstitution.substitute (ContextSubstitution.lift 0 σ) outside.start)
      ((Native.Scoped.Change.assign σ).proof wrapped.proof).erase
      (ContextSubstitution.substitute (ContextSubstitution.lift 0 σ) outside.finish) = _
    rw [ContextSubstitution.lift_zero]
    rfl

theorem domain (σ : Assignment) :
    Schedule.accepts .rows chosen Batch.source entry.language Batch.target entry.language
      (wrapped.specialize σ) ↔ Stable (fill σ) := by
  rw [(assigned σ).2,Schedule.accepts_iff]
  exact box_sent

theorem scope {m : Nat} (σ : Context 1 m) :
    let a := (Native.Scoped.Change.assign σ.val).act wrapped
    a.scoped m ∧
    ∀ d ∈ chosen.phases,
      ((Native.Scoped.Change.send d).act a).scoped m ∧
      d.send (box .source (fill σ.val)) =
        ((Native.Scoped.Change.send d).act wrapped).specialize (d.image.plan.term ∘ σ.val) := by
  obtain ⟨yes,all⟩ := Native.Scoped.prepared prepared.2 σ
  rw [(assigned σ.val).2] at all
  exact ⟨(Native.Scoped.prepare_iff.mp yes).2.1,all⟩

theorem exact_steps (σ : Assignment) :
    chosen.steps (wrapped.specialize σ) =
      [box .early (applyEarly (fill σ)),box .late (applyLate (fill σ))] := by
  rw [(assigned σ).2]
  exact congrArg₂ List.cons (first_box _) (congrArg (fun x => [x]) (last_box _))

#print axioms prepared
#print axioms assigned
#print axioms domain
#print axioms scope

end Mettapedia.GSLT.Compilation.Correctness.AuthoredStages.Derived.Ordered.Split.OpenJob
