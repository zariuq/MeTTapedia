module

public import Mettapedia.OSLF.Syntax.BindingSignature

/-!
# A dependently sorted theory: length-indexed vectors and irrelevant propositions

The signature, as a second-order generalized algebraic theory:

* a sort `Ix` with `zero`, `succ` and `plus`, and the equations `plus zero j = j` and
  `plus (succ i) j = succ (plus i j)`;
* a sort `Ty` with `vec : Ix → Ty`, a proposition `P : Ty` and `arrow : Ty → Ty → Ty`;
* a sort `Tm A` indexed by a term `A : Ty`, whose variables can be bound, with
  `lam : (Tm A → Tm B) → Tm (arrow A B)`, `app : Tm (arrow A B) → Tm A → Tm B` and
  `zeros : (i : Ix) → Tm (vec i)`, whose sort reads its argument;
* equations at a sort: beta at every `Tm B`, and proof irrelevance at every proposition. `P` is a
  proposition, and so is `arrow A B` when `B` is.

`Ix` and `Ty` have simple sorts, so their raw syntax is already formed. Terms are raw terms of a
binding signature with one sort, in which the abstraction binds its one argument natively. The
index of `zeros` is data of its operator: its position is dependent, so its congruence is a law,
never a frame. Formation (`HasTy`) reads the conversion of types (`TyConv`) through its
conversion rule, and the conversion of types reads the conversion of indices (`IxConv`).

Renaming and substitution preserve formation (`HasTy.renamed`, `HasTy.substituted`), so beta
preserves it (`HasTy.instantiate`).
-/

set_option autoImplicit false

@[expose] public section

namespace Mettapedia.GSLT.LanguageDef.FormationFibred.IndexedVectors

open Mettapedia.OSLF.Binding

/-! ## Indices and types: simple sorts -/

/-- Index terms. -/
inductive Ix
  | zero
  | succ (i : Ix)
  | plus (i j : Ix)
  deriving DecidableEq

/-- Types. -/
inductive Ty
  | vec (i : Ix)
  | prop
  | arrow (A B : Ty)
  deriving DecidableEq

/-- **Conversion of indices**: the two equations of `plus`, closed under the index formers. -/
inductive IxConv : Ix → Ix → Prop
  | plusZero (j : Ix) : IxConv (.plus .zero j) j
  | plusSucc (i j : Ix) : IxConv (.plus (.succ i) j) (.succ (.plus i j))
  | succ {i i' : Ix} : IxConv i i' → IxConv (.succ i) (.succ i')
  | plusL {i i' : Ix} (j : Ix) : IxConv i i' → IxConv (.plus i j) (.plus i' j)
  | plusR (i : Ix) {j j' : Ix} : IxConv j j' → IxConv (.plus i j) (.plus i j')
  | refl (i : Ix) : IxConv i i
  | symm {i i' : Ix} : IxConv i i' → IxConv i' i
  | trans {i i' i'' : Ix} : IxConv i i' → IxConv i' i'' → IxConv i i''

/-- **Conversion of types**: it reads the conversion of indices. -/
inductive TyConv : Ty → Ty → Prop
  | vec {i i' : Ix} : IxConv i i' → TyConv (.vec i) (.vec i')
  | arrowL {A A' : Ty} (B : Ty) : TyConv A A' → TyConv (.arrow A B) (.arrow A' B)
  | arrowR (A : Ty) {B B' : Ty} : TyConv B B' → TyConv (.arrow A B) (.arrow A B')
  | refl (A : Ty) : TyConv A A
  | symm {A B : Ty} : TyConv A B → TyConv B A
  | trans {A B C : Ty} : TyConv A B → TyConv B C → TyConv A C

/-- **Propositions**: `P`, and an arrow into a proposition. -/
inductive IsProp : Ty → Prop
  | prop : IsProp .prop
  | arrow (A : Ty) {B : Ty} : IsProp B → IsProp (.arrow A B)

/-! ## Raw terms: one sort, with the abstraction's binder native -/

/-- Term operators. -/
inductive TmOp : Unit → Type
  | lam : TmOp ()
  | app : TmOp ()
  | zeros (i : Ix) : TmOp ()

/-- The raw term signature: the abstraction binds one variable in its argument. -/
abbrev sig : Signature where
  Srt := Unit
  Op := TmOp
  arity := fun {_} o => match o with
    | .lam => [([()], ())]
    | .app => [([], ()), ([], ())]
    | .zeros _ => []

/-- `λ. b`, binding the outermost variable of `b`. -/
def lamT {Δ : Ctx sig} (b : Term sig (() :: Δ) ()) : Term sig Δ () :=
  .op (S := sig) TmOp.lam (.cons b .nil : Args sig [([()], ())] Δ)

/-- `f u`. -/
def appT {Δ : Ctx sig} (f u : Term sig Δ ()) : Term sig Δ () :=
  .op (S := sig) TmOp.app (.cons f (.cons u .nil) : Args sig [([], ()), ([], ())] Δ)

/-- `zeros i`. -/
def zerosT {Δ : Ctx sig} (i : Ix) : Term sig Δ () :=
  .op (S := sig) (TmOp.zeros i) (.nil : Args sig [] Δ)

/-- A typing context: the types of the bound variables, innermost first. -/
abbrev Cx : Type := List Ty

/-- The raw scope of a typing context. -/
abbrev scope (Γ : Cx) : Ctx sig := Γ.map fun _ => ()

/-- Raw terms in the scope of a typing context. -/
abbrev Raw (Γ : Cx) : Type := Term sig (scope Γ) ()

/-- The type of a variable. -/
def typeOf : (Γ : Cx) → Var (scope Γ) () → Ty
  | [], v => nomatch v
  | A :: _, .zero => A
  | _ :: Γ, .succ v => typeOf Γ v

/-! ## Formation -/

/-- **Formation**, `Γ ⊢ t : A`. The conversion rule reads the conversion of types. -/
inductive HasTy : (Γ : Cx) → Raw Γ → Ty → Prop
  | var {Γ : Cx} (v : Var (scope Γ) ()) : HasTy Γ (.var v) (typeOf Γ v)
  | lam {Γ : Cx} {A B : Ty} {b : Raw (A :: Γ)} :
      HasTy (A :: Γ) b B → HasTy Γ (lamT b) (.arrow A B)
  | app {Γ : Cx} {A B : Ty} {f u : Raw Γ} :
      HasTy Γ f (.arrow A B) → HasTy Γ u A → HasTy Γ (appT f u) B
  | zeros {Γ : Cx} (i : Ix) : HasTy Γ (zerosT i) (.vec i)
  | conv {Γ : Cx} {A B : Ty} {t : Raw Γ} : HasTy Γ t A → TyConv A B → HasTy Γ t B

/-! ## Renaming and substitution preserve formation -/

/-- A renaming that keeps the type of every variable. -/
def RenamesTypes (Γ Δ : Cx) (ρ : Ren sig (scope Γ) (scope Δ)) : Prop :=
  ∀ v : Var (scope Γ) (), typeOf Δ (ρ () v) = typeOf Γ v

theorem RenamesTypes.lift {Γ Δ : Cx} {ρ : Ren sig (scope Γ) (scope Δ)}
    (h : RenamesTypes Γ Δ ρ) (A : Ty) :
    RenamesTypes (A :: Γ) (A :: Δ) (liftRen ρ [()]) := by
  intro v
  cases v with
  | zero => rfl
  | succ w => exact h w

theorem HasTy.renamed {Γ : Cx} {t : Raw Γ} {A : Ty} (h : HasTy Γ t A) :
    ∀ {Δ : Cx} {ρ : Ren sig (scope Γ) (scope Δ)}, RenamesTypes Γ Δ ρ →
      HasTy Δ (rename ρ t) A := by
  induction h with
  | var v =>
      intro Δ ρ hρ
      have typed := HasTy.var (Γ := Δ) (ρ () v)
      rw [hρ v] at typed
      exact typed
  | lam _ ih =>
      intro Δ ρ hρ
      exact HasTy.lam (ih (hρ.lift _))
  | app _ _ ihf ihu =>
      intro Δ ρ hρ
      exact HasTy.app (ihf hρ) (ihu hρ)
  | zeros i =>
      intro Δ ρ hρ
      exact HasTy.zeros i
  | conv _ c ih =>
      intro Δ ρ hρ
      exact HasTy.conv (ih hρ) c

/-- **Weakening.** -/
theorem HasTy.weakened {Γ : Cx} {t : Raw Γ} {A : Ty} (h : HasTy Γ t A) (B : Ty) :
    HasTy (B :: Γ) (weaken t) A :=
  h.renamed (Δ := B :: Γ) (ρ := fun _ v => .succ v) (fun _ => rfl)

/-- A substitution that sends every variable to a term of its type. -/
def SubstitutesTypes (Γ Δ : Cx) (σ : Sub sig (scope Γ) (scope Δ)) : Prop :=
  ∀ v : Var (scope Γ) (), HasTy Δ (σ () v) (typeOf Γ v)

theorem SubstitutesTypes.lift {Γ Δ : Cx} {σ : Sub sig (scope Γ) (scope Δ)}
    (h : SubstitutesTypes Γ Δ σ) (A : Ty) :
    SubstitutesTypes (A :: Γ) (A :: Δ) (liftSub σ [()]) := by
  intro v
  cases v with
  | zero => exact HasTy.var (Γ := A :: Δ) .zero
  | succ w => exact (h w).weakened A

theorem HasTy.substituted {Γ : Cx} {t : Raw Γ} {A : Ty} (h : HasTy Γ t A) :
    ∀ {Δ : Cx} {σ : Sub sig (scope Γ) (scope Δ)}, SubstitutesTypes Γ Δ σ →
      HasTy Δ (bind σ t) A := by
  induction h with
  | var v =>
      intro Δ σ hσ
      exact hσ v
  | lam _ ih =>
      intro Δ σ hσ
      exact HasTy.lam (ih (hσ.lift _))
  | app _ _ ihf ihu =>
      intro Δ σ hσ
      exact HasTy.app (ihf hσ) (ihu hσ)
  | zeros i =>
      intro Δ σ hσ
      exact HasTy.zeros i
  | conv _ c ih =>
      intro Δ σ hσ
      exact HasTy.conv (ih hσ) c

/-- **Beta preserves formation**: substituting a formed argument for the bound variable. -/
theorem HasTy.instantiate {Γ : Cx} {A B : Ty} {b : Raw (A :: Γ)} {u : Raw Γ}
    (hb : HasTy (A :: Γ) b B) (hu : HasTy Γ u A) : HasTy Γ (inst b u) B := by
  refine hb.substituted (Δ := Γ) (σ := extend u) ?_
  intro v
  cases v with
  | zero => exact hu
  | succ w => exact HasTy.var w

/-- **Inversion for `zeros`**: a type of `zeros i` is convertible to `vec i`. -/
theorem HasTy.zeros_inv {Γ : Cx} {t : Raw Γ} {A : Ty} (h : HasTy Γ t A) {i : Ix}
    (same : t = zerosT i) : TyConv (.vec i) A := by
  induction h with
  | var v => cases same
  | lam _ _ =>
      injection same with _ _ sameOp
      cases sameOp
  | app _ _ _ _ =>
      injection same with _ _ sameOp
      cases sameOp
  | zeros i' =>
      injection same with _ _ sameOp
      injection sameOp with sameIndex
      subst sameIndex
      exact .refl _
  | conv _ c ih => exact (ih same).trans c

/-! ## What types denote up to conversion -/

/-- The length an index denotes. -/
def Ix.length : Ix → Nat
  | .zero => 0
  | .succ i => i.length + 1
  | .plus i j => i.length + j.length

theorem IxConv.length_eq {i i' : Ix} (h : IxConv i i') : i.length = i'.length := by
  induction h with
  | plusZero j => simp [Ix.length]
  | plusSucc i j => simp only [Ix.length]; omega
  | succ _ ih => simp [Ix.length, ih]
  | plusL j _ ih => simp [Ix.length, ih]
  | plusR i _ ih => simp [Ix.length, ih]
  | refl => rfl
  | symm _ ih => exact ih.symm
  | trans _ _ ih ih' => exact ih.trans ih'

/-- The shape of a type, with the length of every index. -/
inductive Shape
  | vec (n : Nat)
  | prop
  | arrow (a b : Shape)
  deriving DecidableEq

/-- The shape a type denotes. -/
def Ty.shape : Ty → Shape
  | .vec i => .vec i.length
  | .prop => .prop
  | .arrow A B => .arrow A.shape B.shape

theorem TyConv.shape_eq {A B : Ty} (h : TyConv A B) : A.shape = B.shape := by
  induction h with
  | vec h => simp [Ty.shape, h.length_eq]
  | arrowL B _ ih => simp [Ty.shape, ih]
  | arrowR A _ ih => simp [Ty.shape, ih]
  | refl => rfl
  | symm _ ih => exact ih.symm
  | trans _ _ ih ih' => exact ih.trans ih'

/-! ## Examples -/

/-- `plus zero zero`. -/
abbrev twoZeros : Ix := .plus .zero .zero

/-- `vec one`. -/
abbrev vecOne : Ty := .vec (.succ .zero)

/-- Positive: `vec (plus zero zero)` and `vec zero` are convertible types. -/
theorem tyConv_vec_twoZeros : TyConv (.vec twoZeros) (.vec .zero) :=
  .vec (.plusZero .zero)

/-- Positive: through the conversion rule, `zeros (plus zero zero)` is formed at `vec zero`. -/
theorem hasTy_zeros_twoZeros : HasTy [] (zerosT twoZeros) (.vec .zero) :=
  .conv (.zeros _) tyConv_vec_twoZeros

/-- Negative: vectors of lengths zero and one have unconvertible types. -/
theorem not_tyConv_vec_zero_one : ¬ TyConv (.vec .zero) vecOne := by
  intro h
  have shapes := h.shape_eq
  simp [Ty.shape, Ix.length] at shapes

/-- Negative: no type is a type of both `zeros zero` and `zeros one`. -/
theorem not_hasTy_zeros_zero_one {Γ : Cx} {A : Ty} (zero : HasTy Γ (zerosT .zero) A)
    (one : HasTy Γ (zerosT (.succ .zero)) A) : False :=
  not_tyConv_vec_zero_one ((zero.zeros_inv rfl).trans (one.zeros_inv rfl).symm)

/-- `λ x. λ y. x` and `λ x. λ y. y`: the two projections. -/
def first : Raw [] := lamT (lamT (.var (.succ .zero)))

def second : Raw [] := lamT (lamT (.var .zero))

/-- `P ⇒ P ⇒ P`. -/
abbrev pairProp : Ty := .arrow .prop (.arrow .prop .prop)

theorem isProp_pairProp : IsProp pairProp := .arrow _ (.arrow _ .prop)

/-- Positive: both projections are proofs of `P ⇒ P ⇒ P`. -/
theorem hasTy_first : HasTy [] first pairProp :=
  .lam (.lam (.var (Γ := [Ty.prop, Ty.prop]) (.succ .zero)))

theorem hasTy_second : HasTy [] second pairProp :=
  .lam (.lam (.var (Γ := [Ty.prop, Ty.prop]) .zero))

/-! ## Axiom audit -/

#print axioms HasTy.instantiate
#print axioms HasTy.zeros_inv
#print axioms not_hasTy_zeros_zero_one
#print axioms hasTy_first

end Mettapedia.GSLT.LanguageDef.FormationFibred.IndexedVectors
