module

public import Mettapedia.GSLT.Compilation.Correctness.OrderedCopyPrograms
public import Mettapedia.GSLT.Compilation.Correctness.OrderedOpenSchedules

/-!
# Capture-avoiding substitution and multiple uses of one premise

The copy action moves the original fields at their recorded depths.
Copies in a phase are made from exactly the same specialized proof,
and substitution commutes with the full ordered expansion.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.AuthoredStages.Derived.Ordered.Native.Copying.Phase

open Mettapedia.OSLF.MeTTaIL Syntax Match ReferenceStep
open Engine (RelationEnv)

open Native.Scoped (Proof Application Change allWithin)
open ContextSubstitution (Assignment)

variable (d : Phase)

def change := Change.send (Layout.full d.image)

mutual
def scopedTree : Proof → Proof
  | .rule i bs ws => .rule (d.image.plan.site i) (d.change.fields bs)
      (scopedTrees (d.copies i) 0 ws)
  | .base z => .base (d.change.fields z)
  | .step child y ms z => .step (scopedTree child) (d.change.field y)
      (d.change.fields ms) (d.change.fields z)
  | .group ws => .group (scopedTrees Order.once 0 ws)

def scopedTrees (k : Order.Counts) : Nat → List Proof → List Proof
  | _,[] => []
  | j,w :: ws => List.replicate (k j) (scopedTree w) ++ scopedTrees k (j+1) ws
end

def scope (t : Application) : Application :=
  ⟨t.depth,d.image.plan.term t.start,d.scopedTree t.proof,d.image.plan.term t.finish⟩

theorem repeated (x : Proof) (xs : List Proof) (n : Nat) :
    Scoped.eraseList (List.replicate n x ++ xs) =
      List.replicate n x.erase ++ Scoped.eraseList xs := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [List.replicate_succ,List.cons_append,Scoped.eraseList,ih,List.replicate_succ,
      List.cons_append]

mutual
theorem erased : ∀ w, (d.scopedTree w).erase = d.tree w.erase
  | .rule .. => by
    simp only [scopedTree,tree,Proof.erase,change,Change.fields_erase,erasedList]
    rfl
  | .base .. => by
    simp only [scopedTree,tree,Proof.erase,change,Change.fields_erase]
    rfl
  | .step .. => by
    simp only [scopedTree,tree,Proof.erase,change,Change.fields_erase,erased]
    rfl
  | .group .. => by simp only [scopedTree,tree,Proof.erase,erasedList]

theorem erasedList : ∀ k j ws,
    Scoped.eraseList (d.scopedTrees k j ws) = d.trees k j (Scoped.eraseList ws)
  | _,_,[] => rfl
  | k,j,w :: ws => by
    rw [scopedTrees,Scoped.eraseList,trees,repeated,erased,erasedList]
end

theorem scope_erase (t : Application) : (d.scope t).erase = d.send t.erase := by
  simp only [scope,Application.erase,send,erased]

variable (σ : Assignment)

def assigned := Change.assign (d.image.plan.term ∘ σ)

theorem fields (bs : Scoped.Fields) :
    d.change.fields ((Change.assign σ).fields bs) = (d.assigned σ).fields (d.change.fields bs) := by
  rw [← Change.fields_comp,change,Change.natural,Change.fields_comp]
  rfl

theorem over_list (xs : List Proof) (j : Nat) :
    (Change.assign σ).proofs (fun _ => true) j xs = xs.map (Change.assign σ).proof := by
  induction xs generalizing j with
  | nil => rfl
  | cons w ws ih => rw [Change.proofs,ih,List.map_cons,ite_eq_left rfl]

mutual
theorem natural : ∀ w, d.scopedTree ((Change.assign σ).proof w) =
    (d.assigned σ).proof (d.scopedTree w)
  | .rule i bs ws => by
    change d.scopedTree (.rule i ((Change.assign σ).fields bs)
      ((Change.assign σ).proofs (fun _ => true) 0 ws)) = _
    rw [scopedTree,fields,over_list,scopedTree,Change.proof,naturalList]
    exact congrArg (Proof.rule _ _) (over_list _ _ _).symm
  | .base .. => by rw [Change.proof,scopedTree,scopedTree,Change.proof,fields]
  | .step w y ms z => by
    rw [Change.proof,scopedTree,scopedTree,Change.proof,fields,fields,natural]
    have eq : d.change.field ((Change.assign σ).field y) =
        (d.assigned σ).field (d.change.field y) :=
      congrArg (Scoped.Term.mk y.depth) (d.image.binder σ y.depth y.value)
    rw [eq]
  | .group ws => by
    rw [Change.proof,scopedTree,scopedTree,Change.proof,over_list,naturalList]
    exact congrArg Proof.group (over_list _ _ _).symm

theorem naturalList : ∀ k j ws, d.scopedTrees k j (ws.map (Change.assign σ).proof) =
    (d.scopedTrees k j ws).map (d.assigned σ).proof
  | _,_,[] => rfl
  | k,j,w :: ws => by
    rw [List.map_cons,scopedTrees,scopedTrees,List.map_append,List.map_replicate,natural,naturalList]
end

theorem commute (t : Application) :
    d.scope ((Change.assign σ).act t) = (d.assigned σ).act (d.scope t) := by
  simp only [scope,Change.act,natural]
  exact congrArg₂ (fun x y => Application.mk t.depth x ((d.assigned σ).proof
    (d.scopedTree t.proof)) y) (d.image.binder σ _ _) (d.image.binder σ _ _)

theorem specialize (t : Application) :
    d.send (t.specialize σ) = (d.scope t).specialize (d.image.plan.term ∘ σ) := by
  rw [Application.specialize,← scope_erase,commute];rfl

theorem scope_repeat {n : Nat} {w : Proof} {ws : List Proof} (head : w.scoped n)
    (tail : allWithin n ws) (count : Nat) :
    allWithin n (List.replicate count w ++ ws) := by
  induction count with
  | zero => exact tail
  | succ k ih => rw [List.replicate_succ,List.cons_append,allWithin,head,ih];rfl

mutual
theorem scoped_preserved {n : Nat} : ∀ w : Proof, w.scoped n → (d.scopedTree w).scoped n
  | .rule ..,ok => by
    simp only [Proof.scoped,scopedTree,Bool.and_eq_true] at ok ⊢
    exact ⟨(Change.interpretation _).within ok.1,all_preserved _ _ _ ok.2⟩
  | .base ..,ok => (Change.interpretation (Layout.full d.image)).within ok
  | .step ..,ok => by
    simp only [Proof.scoped,scopedTree,Bool.and_eq_true] at ok ⊢
    exact ⟨⟨⟨scoped_preserved _ ok.1.1.1,d.image.plan.natural.scopedAt ok.1.1.2⟩,
      (Change.interpretation _).within ok.1.2⟩,(Change.interpretation _).within ok.2⟩
  | .group ..,ok => all_preserved _ _ _ ok

theorem all_preserved {n : Nat} : ∀ k j ws,
    allWithin n ws → allWithin n (d.scopedTrees k j ws)
  | _,_,[],_ => rfl
  | k,j,w :: ws,ok => by
    rw [allWithin,Bool.and_eq_true] at ok
    rw [scopedTrees]
    exact scope_repeat (scoped_preserved _ ok.1) (all_preserved _ _ _ ok.2) _
end

theorem scoped_application {n m : Nat} {t : Application} (ok : t.scoped n) (σ : Context n m) :
    ((d.assigned σ.val).act (d.scope t)).scoped m := by
  rw [← commute]
  have h := (Change.assignment σ).act ok
  simp only [Application.scoped,scope,Bool.and_eq_true] at h ⊢
  exact ⟨⟨d.image.plan.natural.scopedAt h.1.1,d.scoped_preserved _ h.1.2⟩,
    d.image.plan.natural.scopedAt h.2⟩

#print axioms scoped_application
#print axioms scope_erase
#print axioms natural
#print axioms specialize

end Mettapedia.GSLT.Compilation.Correctness.AuthoredStages.Derived.Ordered.Native.Copying.Phase
