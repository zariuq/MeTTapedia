module

public import Mettapedia.Machines.DelayedBindingTrees
public import Mettapedia.Machines.DelayedCollection
public import Mettapedia.Machines.SupportWord

/-!
# Slot support for arbitrary binding-tree signatures

Every field carries its own binder depth. These declarations govern
readback even when a constructor is inert during evaluation. Hence the
support used to trim closures must inspect such fields too.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Machines.Delayed.BindingTrees

open Mettapedia.GSLT.LanguageDef.SignatureIndexedABT
open ScopedApplication
open Mettapedia.Languages.ProcessCalculi.GuardedMultisetRewriting.Thinnings.ContextualPatterns
open Mettapedia.Machines.SparseOccupancy (Word)
open Mettapedia.Machines.SupportWord

variable {H : Type}

mutual
def uses (i : Nat) : Term H → Bool
  | .idx j => i == j
  | .node _ fields => usesFields i fields

def usesFields (i : Nat) : Fields H → Bool
  | .nil => false
  | .cons d e more => uses (i+d) e || usesFields i more
end

mutual
theorem agree (σ τ : Nat → Term H) : ∀ t : Term H,
    (∀ i, uses i t → σ i = τ i) → Term.substituteMany σ t = Term.substituteMany τ t
  | .idx j,h => by
    rw [Term.substituteMany_idx,Term.substituteMany_idx]
    exact h j (by simp [uses])
  | .node head fs,h => by
    rw [substitute_node,substitute_node,agreeFields σ τ fs h]

theorem agreeFields (σ τ : Nat → Term H) : ∀ fields : Fields H,
    (∀ i, usesFields i fields → σ i = τ i) →
    substituteFields σ fields = substituteFields τ fields
  | .nil,_ => rfl
  | .cons d e more,h => by
    rw [substitute_fields_cons,substitute_fields_cons]
    have same : ∀ i, uses i e → underBinders d σ i = underBinders d τ i := by
      intro i hit
      rw [underBinders_eq,underBinders_eq]
      split
      · rfl
      · rw [h (i-d) (by simp [usesFields,show i-d+d = i by omega,hit])]
    rw [agree _ _ e same,agreeFields _ _ more (fun i used => h i (by simp [usesFields,used]))]
end

/- A word can summarize support without assuming a fixed signature
or treating a field's scoped operands as a flattened sequence. -/
variable (lane : Lane Nat)
mutual
def word (k : Nat) : Term H → Word
  | .idx i => if i < k then 0 else bit (lane (i-k))
  | .node _ fs => wordFields k fs

def wordFields (k : Nat) : Fields H → Word
  | .nil => 0
  | .cons d e more => word (k+d) e ||| wordFields k more
end

mutual
theorem covered (k : Nat) : ∀ t : Term H,
    Covers lane (fun i => uses (k+i) t) (word lane k t)
  | .idx j => by
    intro i hit
    rw [uses,beq_iff_eq] at hit
    rw [word,ite_eq_right (by omega),show j-k=i by omega]
    exact bit_own _
  | .node _ fs => coveredFields k fs

theorem coveredFields (k : Nat) : ∀ fs : Fields H,
    Covers lane (fun i => usesFields (k+i) fs) (wordFields lane k fs)
  | .nil => fun _ h => nomatch h
  | .cons d e more => by
    intro i hit
    rw [usesFields,Bool.or_eq_true,show k+i+d=k+d+i by omega] at hit
    exact (covered (k+d) e).union (coveredFields k more) i hit
end

variable {t : Term H} {modified : Word} {σ τ : Nat → Term H}

theorem reuse (tracked : Covers lane (fun i => σ i ≠ τ i) modified)
    (miss : separated (word lane 0 t) modified) :
    Term.substituteMany σ t = Term.substituteMany τ t := by
  apply agree
  intro i hit
  by_contra changed
  exact disjoint (covered lane 0 t) tracked miss i (by simpa using hit) changed

def Signature.support [SizeOf H] (S : Signature H) : Support S.language where
  reads t i := uses i t
  var := by
    intro e i shape
    change S.inspect e = _ at shape
    cases e with
    | idx => cases shape; simp [uses]
    | node => rw [inspect,asView.eq_def] at shape;split at shape <;> contradiction
  fn := by
    intro e f a i shape read
    change S.inspect e = _ at shape
    cases e with
    | idx => contradiction
    | node =>
      rw [inspect,asView.eq_def] at shape
      split at shape <;> cases shape
      simp [uses,usesFields,read]
  arg := by
    intro e f a i shape read
    change S.inspect e = _ at shape
    cases e with
    | idx => contradiction
    | node =>
      rw [inspect,asView.eq_def] at shape
      split at shape <;> cases shape
      simp [uses,usesFields,read]
  binder := by
    intro e b i shape read
    change S.inspect e = _ at shape
    cases e with
    | idx => contradiction
    | node =>
      rw [inspect,asView.eq_def] at shape
      split at shape <;> cases shape
      simp [uses,usesFields,read]
  value := by
    intro e v b i shape read
    change S.inspect e = _ at shape
    cases e with
    | idx => contradiction
    | node =>
      rw [inspect,asView.eq_def] at shape
      split at shape <;> cases shape
      simp [uses,usesFields,read]
  body := by
    intro e v b i shape read
    change S.inspect e = _ at shape
    cases e with
    | idx => contradiction
    | node =>
      rw [inspect,asView.eq_def] at shape
      split at shape <;> cases shape
      simp [uses,usesFields,read]
  fill := by
    intro e xs ys size same
    change fill xs 0 e = fill ys 0 e
    rw [fill,fill,underBinders_zero,underBinders_zero]
    exact agree _ _ e fun i hit => by simp [slots,size,same i hit]

end Mettapedia.Machines.Delayed.BindingTrees
