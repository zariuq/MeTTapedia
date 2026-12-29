module

public import Mettapedia.Languages.Lean.Spec.OrdinaryProducts
public import Mettapedia.Languages.Lean.Spec.ProductPositions

/-!
# Discharging local type formers before declaration

The type of a later public family is lifted across the variables of
earlier families. Removing one of those variables by typed substitution
recovers precisely the telescope with one fewer lift. A witness for
the common universe can supply all earlier families, regardless of the
numbers or dependencies of their indices.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.Lean.Spec.FamilyDomains

open Lean4Lean (VLevel)
open Expr
open Revision (Theory Derives familyJ)
open ProductFormation (signature)
open _root_.Lean (DefinitionSafety)

def staged : Nat → List InductiveType → List Expr
  | _, [] => []
  | k, ty::rest => (signature ty).liftN k :: staged (k+1) rest

def Uniform (U : Nat) (v : VLevel) (ts : List InductiveType) :=
  ∀ ty ∈ ts, ty.level.WF U ∧ ty.level ≈ v

variable {t : Theory} {s : DefinitionSafety} {U i : Nat} {u v : VLevel}
    {Γ Δ base xs ys : List Expr} {arg A B : Expr} {ts : List InductiveType}

theorem shift (ts : List InductiveType) (k n : Nat) (le : k ≤ n) :
    liftTel 1 k (staged n ts) = staged (n+1) ts := by
  induction ts generalizing k n with
  | nil => rfl
  | cons ty ts ih =>
    rw [staged,staged,liftTel_cons,liftN_liftN_merge _ _ _ _ _ (Nat.zero_le _) (by omega)]
    exact congrArg (List.cons _) (ih _ _ (Nat.succ_le_succ le))

theorem split (J : Block.Judgment) :
    J.TelWF U Γ (xs ++ ys) ↔ J.TelWF U Γ xs ∧ J.TelWF U (xs.reverse ++ Γ) ys := by
  induction xs generalizing Γ with
  | nil => simp [Block.Judgment.TelWF]
  | cons x xs ih =>
    rw [List.cons_append,Block.Judgment.TelWF,Block.Judgment.TelWF,ih,
      List.reverse_cons,List.append_assoc,List.singleton_append,and_assoc]

theorem close (domains : (familyJ t s).TelWF U Γ xs)
    (tail : (familyJ t s).IsType U (xs.reverse ++ Γ) B) :
    (familyJ t s).IsType U Γ (forallTel xs B) := by
  induction xs generalizing Γ with
  | nil => exact tail
  | cons x xs ih =>
    rw [List.reverse_cons,List.append_assoc,List.singleton_append] at tail
    obtain ⟨⟨a,dom⟩,rest⟩ := domains
    obtain ⟨b,body⟩ := ih rest tail
    exact ⟨.imax a b,Derives.forallEDF dom body⟩

/-- Substitution through an arbitrary number of later binders. -/
theorem remove (closed : EnvClosed t.visible t.equations)
    (typed : (familyJ t s).HasType U base arg A)
    (position : InstCtx (base.map .cdecl) (.cdecl A) arg i (Γ.map .cdecl) (Δ.map .cdecl))
    (domains : (familyJ t s).TelWF U Γ (liftTel 1 i xs)) :
    (familyJ t s).TelWF U Δ xs := by
  induction xs generalizing Γ Δ i with
  | nil => trivial
  | cons x xs ih =>
    obtain ⟨⟨a,dom⟩,rest⟩ := domains
    have head := Derives.supply (d := .cdecl A) (base := base.map .cdecl) (a := arg) closed typed dom position
    rw [inst_lift_self] at head
    have step := position.succ (d := .cdecl (x.liftN 1 i))
    rw [LocalDecl.inst,inst_lift_self] at step
    exact ⟨⟨a,head⟩,ih (Γ := x.liftN 1 i :: Γ) (Δ := x :: Δ) step rest⟩

/-- Constant functions on the indices give a family in their result
universe. The domains may depend on the earlier indices. -/
theorem family (closed : EnvClosed t.visible t.equations)
    (value : (familyJ t s).HasType U Γ arg (.sort u))
    (domains : (familyJ t s).TelWF U Γ xs) :
    ∃ f, (familyJ t s).HasType U Γ f (forallTel xs (.sort u)) := by
  induction xs generalizing Γ arg with
  | nil => exact ⟨_,value⟩
  | cons x xs ih =>
    obtain ⟨⟨_,dom⟩,rest⟩ := domains
    have shifted : (familyJ t s).HasType U (x::Γ) arg.lift (.sort u) :=
      Derives.weak closed (.cdecl x) value
    obtain ⟨f,body⟩ := ih shifted rest
    exact ⟨.lam x f,Derives.lamDF dom body⟩

/-- A single type in the common universe suffices. -/
def InhabitedSort (t : Theory) (s : DefinitionSafety) (U : Nat) (Γ : List Expr) (v : VLevel) :=
  ∃ e, (familyJ t s).HasType U Γ e (.sort v)

theorem discharge (context : OrdinaryProducts.Ready t)
    (good : v.WF U) (same : Uniform U v ts)
    (seed : 1 < ts.length → InhabitedSort t .safe U Γ v)
    (checked : (familyJ t .safe).TelWF U Γ (staged 0 ts)) :
    ∀ ty ∈ ts, (familyJ t .safe).IsType U Γ (signature ty) ∧
      (familyJ t .safe).TelWF U Γ ty.indices := by
  induction ts with
  | nil => intro _ h; cases h
  | cons ty ts ih =>
    rw [staged,liftN_zero,Block.Judgment.TelWF] at checked
    rw [Uniform,List.forall_mem_cons] at same
    have indices := (RevisionProducts.telescope context.closed context.products
      (ds := ty.indices) (B := .sort ty.level) checked.1.choose_spec).1
    rw [List.forall_mem_cons]
    refine ⟨⟨checked.1,indices⟩,?_⟩
    by_cases empty : ts = []
    · subst ts; intro _ h; cases h
    obtain ⟨e,inhabits⟩ := seed (by simp [List.length_pos_iff,empty])
    have converted : (familyJ t .safe).HasType U Γ e (.sort ty.level) :=
      Derives.defeqDF (.sortDF good same.1.1 (VLevel.equiv_def.mpr fun ρ => (VLevel.equiv_def.mp same.1.2 ρ).symm)) inhabits
    obtain ⟨f,filled⟩ := family context.closed converted indices
    apply ih same.2 (fun _ => ⟨e,inhabits⟩)
    apply remove (base := Γ) (Γ := signature ty :: Γ) (A := signature ty) (i := 0)
      context.closed filled .zero
    rw [shift ts 0 0 (Nat.le_refl _)]
    exact checked.2


theorem InhabitedSort.convert (fromLevel : u.WF U) (toLevel : v.WF U) (same : u ≈ v)
    (value : InhabitedSort t s U Γ u) : InhabitedSort t s U Γ v := by
  obtain ⟨e,typed⟩ := value
  exact ⟨e,Derives.defeqDF (.sortDF fromLevel toLevel same) typed⟩

/-- An empty proposition supplies an element of the sort Prop.
Its proof is never requested. -/
theorem proposition (t : Theory) (s : DefinitionSafety) (U : Nat) (Γ : List Expr) :
    InhabitedSort t s U Γ .zero := by
  have level : VLevel.imax (.succ .zero) .zero ≈ .zero := VLevel.imax_zero
  apply InhabitedSort.convert (U := U) (v := .zero) (u := .imax (.succ .zero) .zero) ⟨trivial,trivial⟩ trivial level
  exact ⟨falseExpr,Derives.forallEDF (u := .succ .zero) (v := .zero)
    (A := .sort .zero) (A' := .sort .zero) (body := .bvar 0) (body' := .bvar 0)
    (.sortDF trivial trivial (by rfl)) (.bvar .zeroC)⟩

theorem successor (wf : u.WF U) : InhabitedSort t s U Γ (.succ u) :=
  ⟨.sort u,Derives.sortDF wf wf (by rfl)⟩

theorem parameter (atIndex : Γ[i]? = some (.sort v)) : InhabitedSort t s U Γ v := by
  refine ⟨.bvar i,Derives.bvar ?_⟩
  induction Γ generalizing i with
  | nil => cases atIndex
  | cons _ Γ ih =>
    cases i with
    | zero => cases Option.some.inj atIndex; exact .zeroC
    | succ i => exact .succ (ih (i := i) atIndex)

end Mettapedia.Languages.Lean.Spec.FamilyDomains
