module

public import Mettapedia.Languages.MeTTa.Relay.LeanAssembly

/-! # Reusing a dependent application after a theory edit

Mathematical dependencies and publication dependencies have different
lifetimes. A finite list of positive observations transports the root
judgment between theories. Publication also depends on the current
question, its invitation and the workers' reads, including absences. -/

@[expose] public section
set_option autoImplicit false

namespace Mettapedia.Languages.MeTTa.Relay.LeanAssembly

open Mettapedia.GSLT.ProofPlans
open Mettapedia.Logic.TierZero.Certification.Systems.LeanConversion
open Mettapedia.OSLF.Framework.FiniteModels
open Mettapedia.Languages.Lean.Spec Revision
open Mettapedia.Machines SpaceService NativeStoreScopes NativeStoreTransactions
open ProofPublication

universe u v
variable {I : Type u} {V : I → Type v} {t later : Theory} {U : Nat}
  {Γ : List LocalDecl} {s : Lean.DefinitionSafety} {team : List (Draft V)} {xs : ∀ i, V i}

/-- A term port and a level port obey the same coherence condition.
The other ports can be arbitrarily dependent on that choice. -/
theorem conflict {a b : Draft V} {i : I} {x y : V i} (ha : a ∈ team) (hb : b ∈ team)
    (left : a i = some x) (right : b i = some y) (different : x ≠ y) :
    ¬ ∃ values, Assignment team values := by
  rintro ⟨_,ok⟩
  exact different (ok.compatible ha hb i x y left right)

/-- Require an answer from the expanded comparison, even if the whole
question could be answered from the ambient judgment. -/
def Answer (t : Theory) (U : Nat) (s : Lean.DefinitionSafety) (Γ : List LocalDecl)
    (x y T : Expr) : Prop :=
  let m := (Permissions.operations t U s Γ).model
  T ∈ (eval m (stateValuation m) [Value.term x,Value.term y] program).types

theorem Answer.common {x y T : Expr} {rules : List Equation} {depth : Nat}
    (laws : ∀ df ∈ rules, t.equations df)
    (ok : Conversion.ask t rules ⟨U,s,Γ,x,y,T⟩ depth = .ok ()) : Answer t U s Γ x y T :=
  (branches _ x y T).mpr (.inl (Permissions.Parts.checked laws ok))

theorem Answer.typed {x y T : Expr} (yes : Answer t U s Γ x y T) :
    Derives t U s Γ x y T :=
  Permissions.licensed t U s Γ (Relation.ReflTransGen.single starts) yes

namespace Plan

variable (p : Plan V)

/-- The target statement is fixed by the plan. Each intermediate type
can change through a comparison at a sort. -/
def Assembled (t : Theory) (U : Nat) (s : Lean.DefinitionSafety) (Γ : List LocalDecl)
    (team : List (Draft V)) (xs : ∀ i, V i) : Prop :=
  Assignment team xs ∧ ∃ A, Answer t U s Γ (p.head xs) (p.head xs) A ∧
    ApplicationSpine (Answer t U s Γ) A (p.arguments xs) (p.arguments xs) p.expected

theorem revised (ok : p.Assembled t U s Γ team xs) :
    Derives t U s Γ (p.term xs) (p.term xs) p.expected := by
  obtain ⟨_,_,head,args⟩ := ok
  exact Permissions.application t U s Γ head.typed (args.map fun h => h.typed)

/-- A recheck uses the later equation table and the visibility and
permissions of the later history, even across a non-monotone edit. -/
def Reusable (t : Theory) (U : Nat) (s : Lean.DefinitionSafety) (Γ : List LocalDecl)
    (xs : ∀ i, V i) (facts : List Evidence.Need) : Prop :=
  ∀ (later : Theory) (es : List Equation), Evidence.SameProfile t later →
    Core.Complete later es → Evidence.validate later es s facts = true →
    Derives later U s Γ (p.term xs) (p.term xs) p.expected

theorem prepare {es : List Equation} (complete : Core.Complete t es)
    (ok : p.Assembled t U s Γ team xs) :
    ∃ facts, Evidence.validate t es s facts = true ∧ p.Reusable t U s Γ xs facts :=
  Conversion.finite_transport (q := ⟨U,s,Γ,p.term xs,p.term xs,p.expected⟩) complete (p.revised ok)

/-- A lost projection permission invalidates any reuse that cites it.
The same reasoning applies to a changed declaration or withdrawn equation. -/
theorem invalidated {es : List Equation} {facts : List Evidence.Need} {need : Evidence.Need}
    (complete : Core.Complete later es) (used : need ∈ facts)
    (lost : ¬ Evidence.Holds later s need) :
    Evidence.validate later es s facts = false := by
  cases h : Evidence.validate later es s facts with
  | false => rfl
  | true => exact (lost ((Evidence.validate_iff complete).mp h need used)).elim

/-- Protect the question itself and its authorization, as well as the
drafts. Reordering contributors is permitted. An unreviewed change of
their joint assignment cannot silently reuse the old proof. -/
theorem republish (workers : List (Worker (Draft V)))
    (question : Worker (Option (Plan V × Theory)))
    {base live next : Store} {writes : List Scope} {changes : List Mutation}
    {facts : List Evidence.Need} {es : List Equation} {policy : AxiomPolicy}
    (invited : (review question.2 base).answer = some (p,later))
    (ok : p.Reusable t U s Γ xs facts) (assigned : Assignment team xs)
    (arrivals : team.Perm (readTeam workers base))
    (same : Evidence.SameProfile t later) (complete : Core.Complete later es)
    (valid : Evidence.validate later es s facts = true)
    (history : History policy later)
    (commit : commitViews live base (scopes workers base ++ footprint question.2 base)
      writes changes = .ok next) :
    (ReadOnlyQuery.run (memory live) question.1).answer = some (p,later) ∧
    Assignment (fresh workers live) xs ∧
    TypedDefEq true later.guard later.visible later.equations U s Γ
      (p.term xs) (p.term xs) p.expected := by
  have invitation := committed_review question.2
    (fun _ h => List.mem_append_right _ h) commit
  have agreed : fresh workers live = readTeam workers base := by
    apply List.map_congr_left
    intro job mem
    exact congrArg ReadOnlyQuery.Observation.answer (committed_review job.2
      (fun _ h => List.mem_append_left _ (List.mem_flatMap.mpr ⟨job,mem,h⟩)) commit)
  exact ⟨(congrArg ReadOnlyQuery.Observation.answer invitation).trans invited,
    agreed.symm ▸ assigned.move arrivals, history.typed (ok later es same complete valid)⟩

end Plan
end Mettapedia.Languages.MeTTa.Relay.LeanAssembly
