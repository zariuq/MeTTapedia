module

public import Mettapedia.OSLF.Syntax.SyntacticCategory
public import Mettapedia.OSLF.Syntax.BoundPrefixProjection
public import Mathlib.CategoryTheory.Widesubcategory
public import Mathlib.CategoryTheory.Limits.Constructions.FiniteProductsOfBinaryProducts
public import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Terminal

/-!
# Products in supported categories of binding contexts

A substitution may be restricted to terms belonging to an interpreted
fragment. If support is tested separately at each image and includes
variables, the same finite context products survive that restriction.
Constructors of any arity then act on substitutions as ordinary arrows.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.OSLF.Binding.Syntactic

open CategoryTheory CategoryTheory.Limits

variable {S : Signature} {P : MorphismProperty (Ctxt S)} [P.IsMultiplicative]

/-- A restriction of context substitutions defined by a condition on each
image term. The condition may depend on the entire source context. -/
structure Pointwise (P : MorphismProperty (Ctxt S)) where
  allowed : {Γ : Ctx S} → {s : S.Srt} → Term S Γ s → Prop
  variable_mem : ∀ {Γ : Ctx S} {s : S.Srt} (v : Var Γ s), allowed (.var v)
  maps : ∀ {X Y : Ctxt S} (f : X ⟶ Y), P f ↔ ∀ r x, allowed (f r x)

namespace Pointwise

abbrev Obj (P : MorphismProperty (Ctxt S)) [P.IsMultiplicative] (Γ : Ctx S) :
    WideSubcategory P := ⟨⟨Γ⟩⟩

abbrev append (X Y : WideSubcategory P) :=
  Obj P (X.obj.vars ++ Y.obj.vars)

abbrev Values (A : S.Srt → Type) (Γ : Ctx S) := (r : S.Srt) → Var Γ r → A r

/-- Assignments to the concatenated telescope split into two independently
typed assignments, including when a sort occurs on both sides. -/
def split (A : S.Srt → Type) (Γ Δ : Ctx S) :
    Values (S := S) A (Γ ++ Δ) ≃ Values (S := S) A Γ × Values (S := S) A Δ where
  toFun v := (fun r x => v r (injPrefix Γ x), fun r x => v r (weakenVar Γ x))
  invFun v r x := Sum.elim (v.1 r) (v.2 r) (splitVar Γ x)
  left_inv v := by
    funext r x
    dsimp only
    have e := splitVar_recombine Γ x
    cases h : splitVar Γ x with
    | inl y =>
      rw [h] at e
      exact congrArg (v r) e
    | inr y =>
      rw [h] at e
      exact congrArg (v r) e
  right_inv v := by
    apply Prod.ext
    · funext r x
      simp only [splitVar_injPrefix, Sum.elim_inl]
    · funext r x
      simp only [splitVar_weakenVar, Sum.elim_inr]

variable (D : Pointwise P)

def first (X Y : WideSubcategory P) : append X Y ⟶ X :=
  ⟨fun _ x => .var (injPrefix X.obj.vars x),
    (D.maps _).mpr fun _ _ => D.variable_mem _⟩

def second (X Y : WideSubcategory P) : append X Y ⟶ Y :=
  ⟨fun _ x => .var (weakenVar X.obj.vars x),
    (D.maps _).mpr fun _ _ => D.variable_mem _⟩

def pair {X Y Z : WideSubcategory P} (f : Z ⟶ X) (g : Z ⟶ Y) : Z ⟶ append X Y :=
  ⟨(split (S := S) (Term S Z.obj.vars) X.obj.vars Y.obj.vars).symm (f.hom, g.hom),
    (D.maps _).mpr (by
      intro r x
      change D.allowed (Sum.elim (f.hom r) (g.hom r) (splitVar X.obj.vars x))
      cases splitVar X.obj.vars x with
      | inl v => exact (D.maps _).mp f.property r v
      | inr v => exact (D.maps _).mp g.property r v)⟩

theorem pair_first {X Y Z : WideSubcategory P} (f : Z ⟶ X) (g : Z ⟶ Y) :
    D.pair f g ≫ D.first X Y = f := by
  apply WideSubcategory.hom_ext
  exact congrArg Prod.fst ((split (S := S) (Term S Z.obj.vars) X.obj.vars Y.obj.vars).apply_symm_apply
    (f.hom, g.hom))

theorem pair_second {X Y Z : WideSubcategory P} (f : Z ⟶ X) (g : Z ⟶ Y) :
    D.pair f g ≫ D.second X Y = g := by
  apply WideSubcategory.hom_ext
  exact congrArg Prod.snd ((split (S := S) (Term S Z.obj.vars) X.obj.vars Y.obj.vars).apply_symm_apply
    (f.hom, g.hom))

theorem pair_eta {X Y Z : WideSubcategory P} (f : Z ⟶ append X Y) :
    D.pair (f ≫ D.first X Y) (f ≫ D.second X Y) = f := by
  apply WideSubcategory.hom_ext
  exact (split (S := S) (Term S Z.obj.vars) X.obj.vars Y.obj.vars).symm_apply_apply f.hom

def product (X Y : WideSubcategory P) :
    IsLimit (BinaryFan.mk (D.first X Y) (D.second X Y)) :=
  BinaryFan.isLimitMk (fun cone => D.pair cone.fst cone.snd)
    (fun _ => D.pair_first _ _) (fun _ => D.pair_second _ _)
    (fun cone candidate h k => by
      change candidate ≫ D.first X Y = cone.fst at h
      change candidate ≫ D.second X Y = cone.snd at k
      rw [← h, ← k, D.pair_eta])

def terminal (D : Pointwise P) : IsTerminal (Obj P []) :=
  IsTerminal.ofUniqueHom
    (fun _ => ⟨(fun _ v => nomatch v), (D.maps _).mpr fun _ v => nomatch v⟩)
    (fun _ _ => WideSubcategory.hom_ext _ (by funext r v; exact nomatch v))

theorem cartesian (D : Pointwise P) : HasFiniteProducts (WideSubcategory P) := by
  let term : HasTerminal (WideSubcategory P) := D.terminal.hasTerminal
  let pairs {X Y : WideSubcategory P} : HasLimit (Limits.pair X Y) :=
    ⟨⟨_, D.product X Y⟩⟩
  let bin : HasBinaryProducts (WideSubcategory P) :=
    hasBinaryProducts_of_hasLimit_pair _
  exact CategoryTheory.hasFiniteProducts_of_has_binary_and_terminal

/-- A supported operation in context is a map out of that context product. -/
def operation {Γ : Ctx S} {s : S.Srt} {t : Term S Γ s} (h : D.allowed t) :
    Obj P Γ ⟶ Obj P [s] :=
  ⟨(termsRepresented _ _).symm t, (D.maps _).mpr (by
    intro r v
    cases v with
    | zero => exact h
    | succ w => cases w)⟩

/-- The categorical action on any supported tuple is simultaneous binding. -/
theorem operation_apply {Γ : Ctx S} {s : S.Srt} {t : Term S Γ s}
    (h : D.allowed t) {X : WideSubcategory P} (σ : X ⟶ Obj P Γ) :
    (σ ≫ D.operation h).hom s .zero = bind σ.hom t := rfl

/-- Any supported term can be substituted by a supported tuple. -/
theorem bind_allowed {Γ : Ctx S} {s : S.Srt} {t : Term S Γ s}
    (h : D.allowed t) {X : WideSubcategory P} (σ : X ⟶ Obj P Γ) :
    D.allowed (bind σ.hom t) :=
  (D.maps _).mp (σ ≫ D.operation h).property _ .zero

end Pointwise

end Mettapedia.OSLF.Binding.Syntactic

