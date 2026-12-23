module

public import Mettapedia.Languages.Lean.Spec.ProductMapping

/-!
# The type at a field's family address

The family variables form a consecutive interval of the context.
Looking up the i-th family must cross exactly the other family
slots and all earlier fields. Once those slots have been replaced,
their lift disappears and just the earlier fields remain.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.Lean.Spec.ProductFormation

open Lean4Lean (VLevel)
open _root_.Lean (Name)

variable {E F : Env} {eqs more : Equation → Prop} {U V i : Nat} {Γ Δ : List LocalDecl}
    {d : LocalDecl} {u : VLevel} {e x y A B C D : Expr} {ls : List VLevel}

open Expr

variable {decl : InductDecl} {source before : List Expr}
    {terms : List Expr} {m : VLevel}

theorem uniqueLookup (first : LocalTyLookup Γ i A) (second : LocalTyLookup Γ i B) : A = B := by
  induction first generalizing B with
  | zeroC | zeroL => cases second;rfl
  | succ _ ih =>
    cases second with
    | succ earlier => exact congrArg Expr.lift (ih earlier)

theorem shift_telescope (k n : Nat) (as : List Expr) (m : VLevel) :
    (forallTel as (.sort m)).liftN n k =
      forallTel (liftTel n k as) (.sort m) := by
  induction as generalizing k with
  | nil => rfl
  | cons _ _ ih => rw [forallTel_cons,liftN,liftTel_cons,forallTel_cons,ih]

theorem Layout.typeOf (read : Layout decl ls source before) (bound : i < decl.ntypes)
    (row : LocalTyLookup (source.map .cdecl) (before.length + (decl.ntypes-1-i)) A) :
    ∃ m, A.instL ls = forallTel (liftTel (before.length + decl.ntypes) 0 (decl.indicesOf i))
      (.sort m) := by
  have mapped := row.instL ls
  have same : (source.map LocalDecl.cdecl).map (LocalDecl.instL ls) =
      (before ++ locals decl ++ decl.params.reverse).map LocalDecl.cdecl := by
    rw [← read.rows,List.map_map,List.map_map]
    rfl
  rw [same,List.append_assoc,List.map_append] at mapped
  have size : i < decl.types.length := bound
  have index : (parameters decl)[decl.ntypes-1-i]? = some (signature decl.types[i]) := by
    rw [parameters,List.getElem?_map,List.getElem?_reverse (by
      simp only [InductDecl.ntypes];omega)]
    rw [show decl.types.length - 1 - (decl.ntypes - 1 - i) = i by
      simp only [InductDecl.ntypes];omega]
    rw [List.getElem?_eq_getElem size,Option.map_some]
  have seen := (lookup (base := decl.params.reverse) index).prepend (before.map LocalDecl.cdecl)
  have length : (parameters decl).length = decl.ntypes := by
    simp [parameters,InductDecl.ntypes]
  rw [length,List.length_map,Nat.add_comm _ before.length,
    liftN_liftN_merge _ decl.ntypes before.length 0 0 (Nat.le_refl _) (Nat.zero_le _),
    Nat.add_comm decl.ntypes before.length] at seen
  have alone := uniqueLookup mapped seen
  refine ⟨decl.types[i].level,?_⟩
  rw [alone,signature,shift_telescope,InductDecl.indicesOf,List.getElem?_eq_getElem size]

theorem Layout.restoredType (read : Layout decl ls source before) (bound : i < decl.ntypes)
    (row : LocalTyLookup (source.map .cdecl) (before.length + (decl.ntypes-1-i)) A) :
    ∃ m, recoverAt decl ls before.length A =
      forallTel (liftTel before.length 0 (decl.indicesOf i)) (.sort m) := by
  obtain ⟨l,same⟩ := read.typeOf bound row
  have through (terms : List Expr) (k : Nat) :
      (forallTel terms (.sort l)).substAll (values decl) 0 k =
        forallTel (domains (values decl) k terms) (.sort l) := by
    induction terms generalizing k with
    | nil => rfl
    | cons _ _ ih => rw [forallTel_cons,substAll,domains,forallTel_cons,ih]
  refine ⟨l,?_⟩
  have cancel := fill_indices decl before.length 0 (decl.indicesOf i)
  rw [Nat.add_zero] at cancel
  rw [recoverAt,same,through,cancel]

end Mettapedia.Languages.Lean.Spec.ProductFormation
