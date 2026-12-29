module

public import Mettapedia.Machines.BindingTreeImages
public import Mettapedia.Languages.ProcessCalculi.GuardedMultisetRewriting.SharedTerms.Shifts

/-!
# Specializing substitution to the shape of an open term

Preparation uses only the binding tree. A closed subtree is kept as
one reference. A variable outside the current scope records which
argument to read and how far to lift it. Each field retains its
binding depth, including fields that introduce several binders.

Exact support is a property of the syntactic image. Evaluating that
image may discard arguments or have effects of its own.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Machines.Delayed.BindingTrees.Plans

open Mettapedia.GSLT.LanguageDef.SignatureIndexedABT
open Mettapedia.Languages.ProcessCalculi.GuardedMultisetRewriting.Thinnings.ContextualPatterns
open Mettapedia.Languages.ProcessCalculi.GuardedMultisetRewriting.SharedTerms
  (freeAt fieldsFreeAt lift_injective supportedAt_iff)

variable {H : Type}

mutual
  inductive Plan (H : Type) where
    | keep (term : Term H)
    | argument (slot depth : Nat)
    | rebuild (head : H) (children : Parts H)

  inductive Parts (H : Type) where
    | nil
    | cons (bound : Nat) (next : Plan H) (rest : Parts H)
end

mutual
  def prepare (d : Nat) : Term H → Plan H
    | .idx i => if i < d then .keep (.idx i) else .argument (i-d) d
    | .node h fs =>
      if Term.Fields.supportedAt d fs then .keep (.node h fs) else .rebuild h (prepareFields d fs)

  def prepareFields (d : Nat) : Fields H → Parts H
    | .nil => .nil
    | .cons n body rest => .cons n (prepare (d+n) body) (prepareFields d rest)
end

mutual
  def run (σ : Nat → Term H) : Plan H → Term H
    | .keep t => t
    | .argument i d => Term.lift 0 d (σ i)
    | .rebuild h ps => .node h (runFields σ ps)

  def runFields (σ : Nat → Term H) : Parts H → Fields H
    | .nil => .nil
    | .cons n p ps => .cons n (run σ p) (runFields σ ps)
end

mutual
  theorem correct (σ : Nat → Term H) (d : Nat) : ∀ t : Term H,
      run σ (prepare d t) = Term.substituteMany (underBinders d σ) t
    | .idx i => by
      rw [prepare,Term.substituteMany_idx,underBinders_eq]
      split <;> rfl
    | .node h fs => by
      rw [prepare]
      split
      · next closed =>
        rw [run, Term.substituteMany_congr_scoped (τ := Term.idx)
          (by intro i lt; rw [underBinders_eq,ite_eq_left lt]) _
          (show Term.supportedAt d (.node h fs) = true from closed),Term.substituteMany_ids]
      · rw [run,substitute_node,fields_correct σ d fs]

  theorem fields_correct (σ : Nat → Term H) (d : Nat) : ∀ fs : Fields H,
      runFields σ (prepareFields d fs) = substituteFields (underBinders d σ) fs
    | .nil => rfl
    | .cons n t more => by
      rw [prepareFields,runFields,substitute_fields_cons,Abstraction.under_add,
        correct σ (d+n) t,fields_correct σ d more]
end

/-- The order expected by the outer interface is outermost first.
An index beyond the argument array is lowered by the array length. -/
theorem readback (args : Array (Term H)) (t : Term H) :
    run (slots args.toList.reverse) (prepare 0 t) = fill args.toList.reverse 0 t :=
  correct _ _ _

mutual
  def requests : Plan H → List Nat
    | .keep _ => []
    | .argument i _ => [i]
    | .rebuild _ ps => fieldRequests ps
  def fieldRequests : Parts H → List Nat
    | .nil => []
    | .cons _ p ps => requests p ++ fieldRequests ps
end

mutual
  theorem support (d i : Nat) : ∀ t : Term H,
      i ∈ requests (prepare d t) ↔ freeAt t (i+d) = true
    | .idx j => by
      rw [prepare]
      split
      · rw [requests,freeAt,decide_eq_true_eq]
        exact iff_of_false List.not_mem_nil (by omega)
      · rw [requests,List.mem_singleton,freeAt,decide_eq_true_eq]
        omega
    | .node h fs => by
      rw [prepare]
      split
      · next closed =>
        have bound := (supportedAt_iff d (.node h fs)).mp closed (i+d)
        rw [requests]
        exact iff_of_false (List.not_mem_nil) (fun seen => (Nat.not_lt.mpr (Nat.le_add_left _ _)) (bound seen))
      · rw [requests,field_support d i fs,freeAt]

  theorem field_support (d i : Nat) : ∀ fs : Fields H,
      i ∈ fieldRequests (prepareFields d fs) ↔ fieldsFreeAt fs (i+d) = true
    | .nil => by simp [prepareFields,fieldRequests,fieldsFreeAt]
    | .cons n t more => by
      rw [prepareFields,fieldRequests,List.mem_append,support (d+n) i t,field_support d i more,
        fieldsFreeAt,Bool.or_eq_true,Nat.add_assoc]
end

mutual
  theorem equal (σ τ : Nat → Term H) : ∀ p : Plan H,
      run σ p = run τ p ↔ ∀ i ∈ requests p, σ i = τ i
    | .keep _ => by simp [run,requests]
    | .argument i d => by
      simp only [run,requests,List.mem_singleton,forall_eq]
      exact ⟨lift_injective _ _ _ _,congrArg (Term.lift 0 d)⟩
    | .rebuild h ps => by simp only [run,requests,Term.node.injEq,true_and,fields_equal σ τ ps]

  theorem fields_equal (σ τ : Nat → Term H) : ∀ ps : Parts H,
      runFields σ ps = runFields τ ps ↔ ∀ i ∈ fieldRequests ps, σ i = τ i
    | .nil => by simp [runFields,fieldRequests]
    | .cons n p rest => by
      rw [runFields,runFields,Fields.cons.injEq,fieldRequests,List.forall_mem_append,
        equal σ τ p,fields_equal σ τ rest]
      simp
end

/-- This gives both preservation and reflection. In particular a
changed argument in the support always changes the syntactic image. -/
theorem reuse_iff (ρ σ : List (Term H)) (d : Nat) (t : Term H) :
    fill ρ d t = fill σ d t ↔
      ∀ i, freeAt t (i+d) = true → slots ρ i = slots σ i := by
  rw [fill,fill,← correct,← correct,equal]
  simp only [support]

end Mettapedia.Machines.Delayed.BindingTrees.Plans
