module

public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.BranchDeclarations

/-!
# Every branch supplies exactly the required index

In the domain of a child, the argument is the newly introduced
label. At the end of the constructor the index refers back across
all the children. A single lookup suffices in both cases, however
many times the constructor branches.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource

open Mettapedia.Languages.Lean
open Spec
open Revision (Theory)
open IndexInference (arguments fields)

namespace MutualBranches

variable {g : Graph} {i j : Nat} {js : List Nat} {Γ : List Expr} {A : Expr} {ds : List LocalDecl}

theorem lookup (hit : LocalTyLookup ds i A) : localTy? ds i = some A := by
  induction hit with
  | zeroC | zeroL => rfl
  | succ _ ih => rw [localTy?,ih]; rfl

theorem label_at (before : List Expr) (k : Nat) (tail : List Expr) :
    LocalTyLookup ((before ++ .bvar k :: tail).map LocalDecl.cdecl) before.length
      (.bvar (before.length+1+k)) := by
  have found := (LocalTyLookup.zeroC (ty := .bvar k) (Γ := tail.map LocalDecl.cdecl)).prepend
    (before.map LocalDecl.cdecl)
  rw [List.length_map,Nat.zero_add,Expr.lift,Expr.lift_bvar,Expr.liftN_bvar,ite_eq_right (Nat.not_lt_zero _),
    Nat.add_comm _ before.length,Nat.add_comm k 1,← Nat.add_assoc] at found
  rw [List.map_append,List.map_cons]
  exact found

theorem index (t : Theory) {k : Nat} (hit : LocalTyLookup (Γ.map LocalDecl.cdecl) i (.bvar k)) :
    arguments t 1 1 Γ [.bvar i] (Expr.liftTel k 0 indices) = true := by
  simp only [arguments,Expr.liftTel,Expr.liftN_bvar,ite_eq_right (Nat.not_lt_zero _),
    Nat.zero_add,RevisedInference.available,infer,lookup hit,decide_true,Expr.instTel,Bool.and_true]

theorem children_checked (t : Theory) (levels : Levels) (i k : Nat) (Γ : List Expr)
    (inside : ∀ j ∈ js, j < g.size) :
    fields t (group g levels) 1 k Γ (children g.key levels i k js) = true := by
  induction js generalizing k Γ with
  | nil => rfl
  | cons j js ih =>
    obtain ⟨first,rest⟩ := List.forall_mem_cons.mp inside
    rw [children,fields,Bool.and_eq_true]
    refine ⟨?_,ih _ _ rest⟩
    change arguments t 1 1 (.bvar k::Γ) [.bvar 0]
      (Expr.liftTel (k+1) 0 ((group g levels).indicesOf j)) = _
    rw [(formers levels first).2.2]
    apply index
    rw [Nat.add_comm k 1]
    exact label_at [] k Γ

theorem terminal (t : Theory) (fs : List Spec.Field) :
    arguments t 1 1 (((fs.map Spec.Field.type).reverse ++ [.bvar 0]) ++ parameters.reverse)
      [.bvar fs.length] (Expr.liftTel (fs.length+1) 0 indices) = true := by
  rw [List.append_assoc,List.singleton_append]
  apply index
  have found := label_at (fs.map Spec.Field.type).reverse 0 parameters.reverse
  rw [List.length_reverse,List.length_map,Nat.add_zero] at found
  exact found

theorem all_indices (g : Graph) (levels : Levels) (t : Theory) :
    IndexInference.whole t (group g levels) 1 = true := by
  rw [IndexInference.whole,List.all_eq_true]
  rintro ⟨i,c⟩ present
  obtain ⟨inside,rfl | rfl⟩ := row_iff.mp present
  · rw [IndexInference.row,(formers levels inside).2.2]
    exact Bool.and_eq_true_iff.mpr ⟨rfl,terminal _ []⟩
  · rw [IndexInference.row,(formers levels inside).2.2,Bool.and_eq_true]
    refine ⟨?_,?_⟩
    · exact Bool.and_eq_true_iff.mpr ⟨rfl,children_checked _ levels i 1 _ (g.bounded i inside)⟩
    · have final := terminal (FamilyAssignment.headers t (group g levels)) (children g.key levels i 1 (g.edges i))
      rw [child_count] at final
      rw [branch,List.map_cons,List.reverse_cons,List.length_cons,child_count]
      exact final

end MutualBranches
end Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource
