module

public import Mettapedia.Logic.Relation.FibredConversion
public import Mettapedia.GSLT.LanguageDef.FormationFibred.IndexedVectors.Syntax

/-!
# The intrinsic conversion of indexed vectors

The formation-indexed carrier (`Fibre`) has three kinds of sort: indices, types, and terms formed
at a type in a context. Typed frames are the non-dependent argument positions (`Frame`): the
index formers, `vec` from indices to types, the arrow, both sides of an application, and the body
of an abstraction, whose hole lies in the context the binder extends. Every frame plugs only a
formed term, so none needs a guard, and the misuse of an abstraction on an ill-formed argument
cannot be written.

The laws (`Law`) are the index equations; beta and proof irrelevance, which read formation; and
two laws that read the conversion at other sorts: transport along convertible types (the
conversion rule), and the congruence of `zeros` in its index, whose sort reads that index.

The conversion at the sort of indices and at the sort of types is exactly the conversion of
indices and of types that formation uses (`conversion_ix_iff`, `conversion_ty_iff`): formation
and conversion are one fixed point. Transport in the sense of the general theory follows
(`moved_along`).
-/

set_option autoImplicit false

@[expose] public section

namespace Mettapedia.GSLT.LanguageDef.FormationFibred.IndexedVectors

open Mettapedia.OSLF.Binding
open Mettapedia.Logic.Relation.Fibred

/-- The sorts: indices, types, and the terms of a type in a context. -/
inductive Index
  | ix
  | ty
  | tm (Γ : Cx) (A : Ty)

/-- **The formation-indexed carrier**: index terms, types, and the terms formed at a type in a
context. -/
abbrev Fibre : Index → Type
  | .ix => Ix
  | .ty => Ty
  | .tm Γ A => {t : Raw Γ // HasTy Γ t A}

/-- **Typed frames**: the argument positions whose result sort does not read the filler. -/
inductive Frame : Index → Index → Type
  | succ : Frame .ix .ix
  | plusL (j : Ix) : Frame .ix .ix
  | plusR (i : Ix) : Frame .ix .ix
  | vec : Frame .ix .ty
  | arrowL (B : Ty) : Frame .ty .ty
  | arrowR (A : Ty) : Frame .ty .ty
  | appL {Γ : Cx} {A B : Ty} (u : Fibre (.tm Γ A)) : Frame (.tm Γ (.arrow A B)) (.tm Γ B)
  | appR {Γ : Cx} {A B : Ty} (f : Fibre (.tm Γ (.arrow A B))) : Frame (.tm Γ A) (.tm Γ B)
  | lamBody {Γ : Cx} {A B : Ty} : Frame (.tm (A :: Γ) B) (.tm Γ (.arrow A B))

/-- Plugging a formed term into a typed frame gives a formed term. -/
def Frame.plug : {i j : Index} → Frame i j → Fibre i → Fibre j
  | _, _, .succ, i => Ix.succ i
  | _, _, .plusL j, i => Ix.plus i j
  | _, _, .plusR i, j => Ix.plus i j
  | _, _, .vec, i => Ty.vec i
  | _, _, .arrowL B, A => Ty.arrow A B
  | _, _, .arrowR A, B => Ty.arrow A B
  | _, _, .appL u, f => ⟨appT f.1 u.1, .app f.2 u.2⟩
  | _, _, .appR f, u => ⟨appT f.1 u.1, .app f.2 u.2⟩
  | _, _, .lamBody, b => ⟨lamT b.1, .lam b.2⟩

/-- The typed frames of the theory. -/
def frames : TypedFrames.{0, 0, 0} Fibre := ⟨Frame, Frame.plug⟩

/-- **The laws at each sort.** Beta and irrelevance read formation. Transport and the congruence
of `zeros` read the conversion at other sorts. -/
inductive Law (R : SortedRel Fibre) : (i : Index) → Fibre i → Fibre i → Prop
  | plusZero (j : Ix) : Law R .ix (Ix.plus .zero j) j
  | plusSucc (i j : Ix) : Law R .ix (Ix.plus (.succ i) j) (Ix.succ (.plus i j))
  | beta {Γ : Cx} {A B : Ty} {b : Raw (A :: Γ)} {u : Raw Γ} (x y : Fibre (.tm Γ B)) :
      HasTy (A :: Γ) b B → HasTy Γ u A → x.1 = appT (lamT b) u → y.1 = inst b u →
        Law R (.tm Γ B) x y
  | irrel {Γ : Cx} {A : Ty} (x y : Fibre (.tm Γ A)) : IsProp A → Law R (.tm Γ A) x y
  | transport {Γ : Cx} {A B : Ty} (x y : Fibre (.tm Γ A)) (x' y' : Fibre (.tm Γ B)) :
      R .ty A B → R (.tm Γ A) x y → x'.1 = x.1 → y'.1 = y.1 → Law R (.tm Γ B) x' y'
  | zerosCong {Γ : Cx} {i i' : Ix} (x y : Fibre (.tm Γ (.vec i))) :
      R .ix i i' → x.1 = zerosT i → y.1 = zerosT i' → Law R (.tm Γ (.vec i)) x y

theorem Law.mono {R R' : SortedRel Fibre} (le : R ≤ R') {i : Index} {a b : Fibre i}
    (holds : Law R i a b) : Law R' i a b := by
  cases holds with
  | plusZero j => exact .plusZero j
  | plusSucc i j => exact .plusSucc i j
  | beta x y hb hu hx hy => exact .beta x y hb hu hx hy
  | irrel x y hp => exact .irrel x y hp
  | transport x y x' y' hAB hxy hx hy => exact .transport x y x' y' (le _ _ _ hAB) (le _ _ _ hxy) hx hy
  | zerosCong x y hii hx hy => exact .zerosCong x y (le _ _ _ hii) hx hy

/-- **The fibred declaration of indexed vectors.** -/
def declaration : Declaration.{0, 0, 0} Fibre where
  frames := frames
  laws := { toFun := Law, monotone' := fun _ _ le _ _ _ holds => Law.mono le holds }

/-! ## Formation and conversion are one fixed point -/

/-- The conversion of indices and of types that formation uses, and nothing at the term sorts. -/
def Coherent : SortedRel Fibre
  | .ix => fun i i' => IxConv i i'
  | .ty => fun A B => TyConv A B
  | .tm _ _ => fun _ _ => True

theorem conversion_coherent {i : Index} {a b : Fibre i}
    (related : Conversion declaration i a b) : Coherent i a b := by
  refine least (D := declaration) (R := Coherent) ?_ ?_ ?_ ?_ ?_ related
  · intro i a
    cases i with
    | ix => exact IxConv.refl a
    | ty => exact TyConv.refl a
    | tm Γ A => trivial
  · intro i a b r
    cases i with
    | ix => exact IxConv.symm r
    | ty => exact TyConv.symm r
    | tm Γ A => trivial
  · intro i a b c r s
    cases i with
    | ix => exact IxConv.trans r s
    | ty => exact TyConv.trans r s
    | tm Γ A => trivial
  · intro i a b holds
    cases holds with
    | plusZero j => exact IxConv.plusZero j
    | plusSucc i j => exact IxConv.plusSucc i j
    | beta => trivial
    | irrel => trivial
    | transport => trivial
    | zerosCong => trivial
  · intro i j f a b r
    cases f with
    | succ => exact IxConv.succ r
    | plusL j => exact IxConv.plusL j r
    | plusR i => exact IxConv.plusR i r
    | vec => exact TyConv.vec r
    | arrowL B => exact TyConv.arrowL B r
    | arrowR A => exact TyConv.arrowR A r
    | appL u => trivial
    | appR f => trivial
    | lamBody => trivial

theorem conversion_of_ixConv {i i' : Ix} (h : IxConv i i') :
    Conversion declaration .ix i i' := by
  induction h with
  | plusZero j => exact contains (D := declaration) (Law.plusZero j)
  | plusSucc i j => exact contains (D := declaration) (Law.plusSucc i j)
  | succ _ ih => exact frame (D := declaration) Frame.succ ih
  | plusL j _ ih => exact frame (D := declaration) (Frame.plusL j) ih
  | plusR i _ ih => exact frame (D := declaration) (Frame.plusR i) ih
  | refl i => exact refl (D := declaration) (i := .ix) i
  | symm _ ih => exact symm ih
  | trans _ _ ih ih' => exact trans ih ih'

theorem conversion_of_tyConv {A B : Ty} (h : TyConv A B) :
    Conversion declaration .ty A B := by
  induction h with
  | vec h => exact frame (D := declaration) Frame.vec (conversion_of_ixConv h)
  | arrowL B _ ih => exact frame (D := declaration) (Frame.arrowL B) ih
  | arrowR A _ ih => exact frame (D := declaration) (Frame.arrowR A) ih
  | refl A => exact refl (D := declaration) (i := .ty) A
  | symm _ ih => exact symm ih
  | trans _ _ ih ih' => exact trans ih ih'

/-- **Conversion at the sort of indices is the conversion of indices.** -/
theorem conversion_ix_iff (i i' : Ix) : Conversion declaration .ix i i' ↔ IxConv i i' :=
  ⟨conversion_coherent, conversion_of_ixConv⟩

/-- **Conversion at the sort of types is the conversion of types that formation reads.** -/
theorem conversion_ty_iff (A B : Ty) : Conversion declaration .ty A B ↔ TyConv A B :=
  ⟨conversion_coherent, conversion_of_tyConv⟩

/-! ## Transport -/

/-- Convertible sorts: the same context, and convertible types. -/
def SortConv : Index → Index → Prop
  | .tm Γ A, .tm Γ' B => Γ = Γ' ∧ TyConv A B
  | _, _ => False

/-- Re-sort a formed term along a conversion of types: the conversion rule. -/
def move : {i j : Index} → SortConv i j → Fibre i → Fibre j
  | .tm Γ _, .tm _ B, h, x =>
      h.1 ▸ (⟨x.1, .conv x.2 h.2⟩ : Fibre (.tm Γ B))
  | .ix, .ix, h, _ => False.elim h
  | .ix, .ty, h, _ => False.elim h
  | .ix, .tm _ _, h, _ => False.elim h
  | .ty, .ix, h, _ => False.elim h
  | .ty, .ty, h, _ => False.elim h
  | .ty, .tm _ _, h, _ => False.elim h
  | .tm _ _, .ix, h, _ => False.elim h
  | .tm _ _, .ty, h, _ => False.elim h

/-- Transport along the conversion of types that formation uses. -/
def transport : Transport Fibre := ⟨SortConv, move⟩

/-- **Transport**: terms converted at a type are converted, re-sorted, at every convertible
type. -/
theorem moved_along {Γ : Cx} {A B : Ty} (h : TyConv A B) {x y : Fibre (.tm Γ A)}
    (related : Conversion declaration (.tm Γ A) x y) :
    Conversion declaration (.tm Γ B)
      (move (i := .tm Γ A) (j := .tm Γ B) ⟨rfl, h⟩ x)
      (move (i := .tm Γ A) (j := .tm Γ B) ⟨rfl, h⟩ y) := by
  refine moved (D := declaration) transport ?_
    (i := .tm Γ A) (j := .tm Γ B) (show SortConv (.tm Γ A) (.tm Γ B) from ⟨rfl, h⟩) related
  rintro j a b ⟨i, conv, x, y, r, rfl, rfl⟩
  cases i <;> cases j
  all_goals try exact False.elim conv
  obtain ⟨rfl, hAB⟩ := conv
  exact Law.transport x y _ _ (conversion_of_tyConv hAB) r rfl rfl

/-! ## Examples -/

/-- Positive: the conversion at the sort of types relates `vec (plus zero zero)` and
`vec zero`, through the typed frame from indices to types. -/
theorem vec_twoZeros_conv : Conversion declaration .ty (Ty.vec twoZeros) (Ty.vec .zero) :=
  frame (D := declaration) Frame.vec (contains (D := declaration) (Law.plusZero .zero))

/-- Negative: it does not relate `vec zero` and `vec one`. -/
theorem not_vec_zero_one_conv : ¬ Conversion declaration .ty (Ty.vec .zero) vecOne :=
  fun related => not_tyConv_vec_zero_one (conversion_coherent related)

/-- `zeros (plus zero zero)`, formed at `vec zero` by the conversion rule. -/
def zerosTwoZeros : Fibre (.tm [] (.vec .zero)) := ⟨zerosT twoZeros, hasTy_zeros_twoZeros⟩

/-- `zeros zero`, at `vec zero`. -/
def zerosZero : Fibre (.tm [] (.vec .zero)) := ⟨zerosT .zero, .zeros _⟩

/-- Positive, dependent congruence: `zeros zero` and `zeros (plus zero zero)` are converted at
`vec zero`, through the conversion of their indices. -/
theorem zeros_conv : Conversion declaration (.tm [] (.vec .zero)) zerosZero zerosTwoZeros :=
  contains (D := declaration)
    (Law.zerosCong _ _ (conversion_of_ixConv (IxConv.symm (.plusZero .zero))) rfl rfl)

/-- Positive, below a binder: `λ x. zeros zero` and `λ x. zeros (plus zero zero)` are converted at
`vec zero ⇒ vec zero`, through the typed frame of the abstraction's body. -/
theorem lam_zeros_conv :
    Conversion declaration (.tm [] (.arrow (.vec .zero) (.vec .zero)))
      ⟨lamT (zerosT .zero), .lam (.zeros _)⟩
      ⟨lamT (zerosT twoZeros), .lam (.conv (.zeros _) tyConv_vec_twoZeros)⟩ := by
  have body : Conversion declaration (.tm [.vec .zero] (.vec .zero))
      ⟨zerosT .zero, .zeros _⟩ ⟨zerosT twoZeros, .conv (.zeros _) tyConv_vec_twoZeros⟩ :=
    contains (D := declaration)
      (Law.zerosCong _ _ (conversion_of_ixConv (IxConv.symm (.plusZero .zero))) rfl rfl)
  exact frame (D := declaration) Frame.lamBody body

/-- Positive, irrelevance: the two projections are converted at `P ⇒ P ⇒ P`. -/
theorem projections_conv :
    Conversion declaration (.tm [] pairProp) ⟨first, hasTy_first⟩ ⟨second, hasTy_second⟩ :=
  contains (D := declaration) (Law.irrel _ _ isProp_pairProp)

/-- Positive, beta on an open term: `(λ y. y) x` and `x` at `P`, in the context `x : P`. -/
theorem beta_open :
    Conversion declaration (.tm [.prop] .prop)
      ⟨appT (lamT (.var .zero)) (.var .zero),
        .app (.lam (.var (Γ := [Ty.prop, Ty.prop]) .zero)) (.var (Γ := [Ty.prop]) .zero)⟩
      ⟨.var .zero, .var (Γ := [Ty.prop]) .zero⟩ :=
  contains (D := declaration)
    (Law.beta (A := .prop) (b := .var .zero) _ _ (.var (Γ := [Ty.prop, Ty.prop]) .zero)
      (.var (Γ := [Ty.prop]) .zero) rfl rfl)

/-! ## Axiom audit -/

#print axioms conversion_ix_iff
#print axioms conversion_ty_iff
#print axioms moved_along
#print axioms not_vec_zero_one_conv
#print axioms zeros_conv
#print axioms lam_zeros_conv
#print axioms projections_conv
#print axioms beta_open

end Mettapedia.GSLT.LanguageDef.FormationFibred.IndexedVectors
