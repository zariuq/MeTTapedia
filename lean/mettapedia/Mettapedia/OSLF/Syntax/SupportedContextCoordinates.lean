module

public import Mettapedia.OSLF.Syntax.SupportedContextModels
public import Mathlib.CategoryTheory.Limits.Types.Products

/-!
# Recovering typed environments from finite product preservation

The carrier of each sort is the value of the singleton context. Reading
every variable is bijective, proved by induction over the actual telescope.
This is the converse of the coordinate criterion for model functors.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.OSLF.Binding.Syntactic.Pointwise

open CategoryTheory CategoryTheory.Limits

variable {S : Signature} {P : MorphismProperty (Ctxt S)} [P.IsMultiplicative]
  {D : Pointwise P} {F G : WideSubcategory P ⥤ Type} {A B : S.Srt → Type}
  {Γ : Ctx S} {s : S.Srt}

variable (D : Pointwise P) (F : WideSubcategory P ⥤ Type)

abbrev carrier (s : S.Srt) := F.obj (Obj P [s])

def lookup (X : WideSubcategory P) (x : F.obj X) :
    Values (S := S) (carrier F) X.obj.vars :=
  fun _ v => F.map (D.projection X v) x

theorem projection_self (s : S.Srt) :
    D.projection (Obj P [s]) (.zero (s := s)) = 𝟙 _ := by
  apply WideSubcategory.hom_ext
  apply (termsRepresented _ _).injective
  rfl

theorem lookup_project (X : WideSubcategory P) (s : S.Srt)
    (v : Var X.obj.vars s) (x : F.obj X) :
    D.lookup F _ (F.map (D.projection X v) x) s .zero = D.lookup F X x s v := by
  unfold lookup
  rw [projection_self, F.map_id]
  rfl

theorem lookup_first (X Y : WideSubcategory P) (x : F.obj (append X Y)) :
    (split (S := S) (carrier F) X.obj.vars Y.obj.vars (D.lookup F _ x)).1 =
      D.lookup F X (F.map (D.first X Y) x) := by
  funext r v
  unfold lookup
  rw [← ConcreteCategory.comp_apply, ← F.map_comp, projection_first]
  rfl

theorem lookup_second (X Y : WideSubcategory P) (x : F.obj (append X Y)) :
    (split (S := S) (carrier F) X.obj.vars Y.obj.vars (D.lookup F _ x)).2 =
      D.lookup F Y (F.map (D.second X Y) x) := by
  funext r v
  unfold lookup
  rw [← ConcreteCategory.comp_apply, ← F.map_comp, projection_second]
  rfl

theorem singleton_lookup (s : S.Srt) : Function.Bijective (D.lookup F (Obj P [s])) := by
  have head (x : F.obj (Obj P [s])) : D.lookup F (Obj P [s]) x s .zero = x := by
    unfold lookup
    rw [projection_self, F.map_id]
    rfl
  constructor
  · intro x y h
    exact (head x).symm.trans ((congrFun (congrFun h _) .zero).trans (head y))
  · intro v
    refine ⟨v s .zero, ?_⟩
    funext r i
    cases i with
    | zero => exact head _
    | succ w => cases w

variable [PreservesFiniteProducts F]

theorem lookup_empty (D : Pointwise P) (F : WideSubcategory P ⥤ Type)
    [PreservesFiniteProducts F] : Function.Bijective (D.lookup F (Obj P [])) := by
  let singleton := Types.isTerminalEquivUnique _ (IsTerminal.isTerminalObj F _ D.terminal)
  exact ⟨fun _ _ _ => Subsingleton.elim _ _, fun v => ⟨default, by
    funext r i
    exact nomatch i⟩⟩

theorem lookup_append (X Y : WideSubcategory P)
    (hx : Function.Bijective (D.lookup F X)) (hy : Function.Bijective (D.lookup F Y)) :
    Function.Bijective (D.lookup F (append X Y)) := by
  let lim := mapIsLimitOfPreservesOfIsLimit F _ _ (D.product X Y)
  let cart := Types.binaryProductLimit (F.obj X) (F.obj Y)
  let e : F.obj (append X Y) ≃ F.obj X × F.obj Y :=
    (lim.conePointUniqueUpToIso cart).toEquiv
  let g := e.trans (((Equiv.ofBijective _ hx).prodCongr (Equiv.ofBijective _ hy)).trans
    (split (S := S) (carrier F) X.obj.vars Y.obj.vars).symm)
  have read : D.lookup F (append X Y) = g := by
    funext x
    apply (split (S := S) (carrier F) X.obj.vars Y.obj.vars).injective
    change _ = split (S := S) (carrier F) X.obj.vars Y.obj.vars
      ((split (S := S) (carrier F) X.obj.vars Y.obj.vars).symm
      (D.lookup F X (e x).1, D.lookup F Y (e x).2))
    rw [Equiv.apply_symm_apply]
    apply Prod.ext
    · rw [lookup_first]
      exact congrArg (D.lookup F X) (ConcreteCategory.congr_hom
        (lim.conePointUniqueUpToIso_hom_comp cart ⟨WalkingPair.left⟩) x).symm
    · rw [lookup_second]
      exact congrArg (D.lookup F Y) (ConcreteCategory.congr_hom
        (lim.conePointUniqueUpToIso_hom_comp cart ⟨WalkingPair.right⟩) x).symm
  rw [read]
  exact g.bijective

theorem lookup_bijective (X : WideSubcategory P) : Function.Bijective (D.lookup F X) := by
  obtain ⟨⟨Γ⟩⟩ := X
  induction Γ with
  | nil => exact D.lookup_empty F
  | cons a Γ ih =>
    exact D.lookup_append F (Obj P [a]) (Obj P Γ) (D.singleton_lookup F a) ih

noncomputable def canonical : Coordinates D F (carrier F) where
  read X := Equiv.ofBijective _ (D.lookup_bijective F X)
  project := D.lookup_project F

omit [PreservesFiniteProducts F] in
theorem product_criterion (D : Pointwise P) (F : WideSubcategory P ⥤ Type) :
    PreservesFiniteProducts F ↔ Nonempty (Coordinates D F (carrier F)) :=
  ⟨fun _ => ⟨D.canonical F⟩, fun ⟨C⟩ => C.preserves⟩

end Mettapedia.OSLF.Binding.Syntactic.Pointwise

