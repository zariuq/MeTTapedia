module

public import Mettapedia.OSLF.Syntax.SupportedContextProducts
public import Mathlib.CategoryTheory.Limits.Preserves.Shapes.BinaryProducts

/-!
# Models described by their variable coordinates

If the objects of a functor are typed environments and a variable reads the
corresponding coordinate, the functor preserves all finite products. This
criterion needs no assumptions about how any constructor computes.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.OSLF.Binding.Syntactic.Pointwise

open CategoryTheory CategoryTheory.Limits

variable {S : Signature} {P : MorphismProperty (Ctxt S)} [P.IsMultiplicative]
  {D : Pointwise P} {F G : WideSubcategory P ⥤ Type} {A B : S.Srt → Type}
  {Γ : Ctx S} {s : S.Srt}

/-- An individual variable as an arrow to its one-slot context. -/
def projection (D : Pointwise P) (X : WideSubcategory P) (v : Var X.obj.vars s) :
    X ⟶ Obj P [s] :=
  D.operation (D.variable_mem v)

theorem projection_first (D : Pointwise P) (X Y : WideSubcategory P)
    (v : Var X.obj.vars s) :
    D.first X Y ≫ D.projection X v = D.projection (append X Y) (injPrefix X.obj.vars v) := by
  apply WideSubcategory.hom_ext
  apply (termsRepresented _ _).injective
  rfl

theorem projection_second (D : Pointwise P) (X Y : WideSubcategory P)
    (v : Var Y.obj.vars s) :
    D.second X Y ≫ D.projection Y v = D.projection (append X Y) (weakenVar X.obj.vars v) := by
  apply WideSubcategory.hom_ext
  apply (termsRepresented _ _).injective
  rfl

structure Coordinates (D : Pointwise P) (F : WideSubcategory P ⥤ Type)
    (A : S.Srt → Type) where
  read : (X : WideSubcategory P) → F.obj X ≃ Values (S := S) A X.obj.vars
  project : ∀ (X : WideSubcategory P) (s : S.Srt) (v : Var X.obj.vars s) (x : F.obj X),
    read _ (F.map (D.projection X v) x) s .zero = read X x s v

namespace Coordinates

variable (C : Coordinates D F A)

def parts (X Y : WideSubcategory P) :
    F.obj (append X Y) ≃ F.obj X × F.obj Y :=
  (C.read _).trans ((split (S := S) A X.obj.vars Y.obj.vars).trans
    ((C.read X).symm.prodCongr (C.read Y).symm))

theorem parts_first (X Y : WideSubcategory P) (v : F.obj (append X Y)) :
    (C.parts X Y v).1 = F.map (D.first X Y) v := by
  apply (C.read X).injective
  rw [parts]
  change C.read _ ((C.read X).symm _) = _
  rw [Equiv.apply_symm_apply]
  funext r i
  rw [← C.project X r i, ← ConcreteCategory.comp_apply, ← F.map_comp, projection_first,
    C.project]

theorem parts_second (X Y : WideSubcategory P) (v : F.obj (append X Y)) :
    (C.parts X Y v).2 = F.map (D.second X Y) v := by
  apply (C.read Y).injective
  rw [parts]
  change C.read _ ((C.read Y).symm _) = _
  rw [Equiv.apply_symm_apply]
  funext r i
  rw [← C.project Y r i, ← ConcreteCategory.comp_apply, ← F.map_comp, projection_second,
    C.project]

def product (C : Coordinates D F A) (X Y : WideSubcategory P) :
    IsLimit (BinaryFan.mk (F.map (D.first X Y)) (F.map (D.second X Y))) := by
  refine BinaryFan.isLimitMk (fun cone => TypeCat.ofHom fun x =>
    (C.parts X Y).symm (cone.fst x, cone.snd x)) ?_ ?_ ?_
  · intro cone
    apply ConcreteCategory.hom_ext
    intro x
    change F.map (D.first X Y) ((C.parts X Y).symm _) = _
    rw [← C.parts_first, Equiv.apply_symm_apply]
  · intro cone
    apply ConcreteCategory.hom_ext
    intro x
    change F.map (D.second X Y) ((C.parts X Y).symm _) = _
    rw [← C.parts_second, Equiv.apply_symm_apply]
  · intro cone candidate h k
    apply ConcreteCategory.hom_ext
    intro x
    apply (C.parts X Y).injective
    change C.parts X Y _ = C.parts X Y ((C.parts X Y).symm _)
    rw [Equiv.apply_symm_apply]
    apply Prod.ext
    · rw [C.parts_first]
      exact ConcreteCategory.congr_hom h x
    · rw [C.parts_second]
      exact ConcreteCategory.congr_hom k x

def terminal (C : Coordinates D F A) : IsTerminal (F.obj (Obj P [])) :=
  IsTerminal.ofUniqueHom (fun _ => TypeCat.ofHom fun _ => (C.read _).symm (fun _ v => nomatch v))
    (fun _ f => by
      apply ConcreteCategory.hom_ext
      intro x
      apply (C.read _).injective
      funext r v
      exact nomatch v)

theorem preserves_pair (C : Coordinates D F A) (X Y : WideSubcategory P) :
    PreservesLimit (Limits.pair X Y) F := by
  apply preservesLimit_of_preserves_limit_cone (D.product X Y)
  exact (isLimitMapConeBinaryFanEquiv F (D.first X Y) (D.second X Y)).symm (C.product X Y)

theorem preserves_empty (C : Coordinates D F A) :
    PreservesLimit (Functor.empty.{0} (WideSubcategory P)) F := by
  apply preservesLimit_of_preserves_limit_cone D.terminal
  exact (isLimitMapConeEmptyConeEquiv F (Obj P [])).symm C.terminal

theorem preserves (C : Coordinates D F A) : PreservesFiniteProducts F := by
  let cartesian := D.cartesian
  let pairs : PreservesLimitsOfShape (Discrete WalkingPair) F := {
    preservesLimit := by
      intro K
      let special := C.preserves_pair (K.obj ⟨WalkingPair.left⟩) (K.obj ⟨WalkingPair.right⟩)
      exact preservesLimit_of_iso_diagram F (diagramIsoPair K).symm }
  let empty := C.preserves_empty
  let nullary : PreservesLimitsOfShape (Discrete.{0} PEmpty.{1}) F :=
    preservesLimitsOfShape_pempty_of_preservesTerminal F
  exact PreservesFiniteProducts.of_preserves_binary_and_terminal F

end Coordinates

end Mettapedia.OSLF.Binding.Syntactic.Pointwise

