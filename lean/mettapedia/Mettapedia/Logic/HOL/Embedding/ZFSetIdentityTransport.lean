module

public import Mathlib.CategoryTheory.Core
public import Mathlib.CategoryTheory.Types.Basic
public import Mathlib.Logic.Equiv.Basic
public import Mettapedia.TypeTheory.GroupoidIdentityElimination
public import Mettapedia.Logic.HOL.Embedding.ZFSetGraphReadout

/-!
# Material codes for witness-sensitive transport

Regard the elements of a set as a point in the groupoid of types and
bijections. A path is represented by a functional graph. This is not a
claim that the underlying membership proposition has several proofs.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Mettapedia.Logic.HOL.Embedding.ZFSetIdentityTransport
open CategoryTheory Mettapedia.TypeTheory.GroupoidIdentityElimination
open ZFSetDependentProducts
universe u

abbrev point (a : ZFSet.{u}) : Core (Type (u+1)) := ⟨Elements a⟩
abbrev target : Arrow (Core (Type u)) ⥤ Type u :=
  Arrow.rightFunc ⋙ Core.inclusion _

variable {a b d : ZFSet.{u}}

def path (w : point a ⟶ point b) : Elements (piSet a (fun _ => b)) :=
  encodeFunction (b := fun _ => b) (fun x => w.iso.hom x)

theorem graph_J (w : point a ⟶ point b) (x : Elements a) :
    graphValue (b := fun _ => b) (path w) x =
      basedJ target (origin := point a) x w := by
  unfold path
  rw [decode_encode_function]
  rfl

theorem faithful (w v : point a ⟶ point b) :
    path w = path v ↔ w = v := by
  refine ⟨fun h => ?_, congrArg _⟩
  apply Core.hom_ext
  apply ConcreteCategory.hom_ext
  intro x
  have same := congrArg (fun f => graphValue (a := a) (b := fun _ => b) f x) h
  rw [graph_J, graph_J] at same
  exact same

theorem path_comp (w : point a ⟶ point b) (v : point b ⟶ point d) (x : Elements a) :
    graphValue (b := fun _ => d) (path (w ≫ v)) x =
    graphValue (b := fun _ => d) (path v) (graphValue (b := fun _ => b) (path w) x) := by
  rw [graph_J, graph_J, graph_J]
  rfl

/-- Exactly the functional graphs that admit a two-sided inverse
represent paths. No arbitrary choice of inverse is needed in the image. -/
theorem image (f : Elements (piSet a (fun _ => b))) :
    (∃ w : point a ⟶ point b, path w = f) ↔
      Function.Bijective (graphValue (b := fun _ => b) f) := by
  constructor
  · rintro ⟨w, rfl⟩
    unfold path
    rw [decode_encode_function]
    exact w.iso.toEquiv.bijective
  · intro h
    let e : Elements a ≃ Elements b := Equiv.ofBijective _ h
    refine ⟨⟨e.toIso⟩, ?_⟩
    exact encode_decode_function f

open Classical in
def exchange (x y : Elements a) : point a ⟶ point a :=
  ⟨(Equiv.swap x y).toIso⟩

/-- Two paths of the same endpoints can transport the same input
differently. Raw elimination (unlike coherent J) would collapse them. -/
theorem different_routes (x y : Elements a) (ne : x ≠ y) :
    basedJ target (origin := point a) x (exchange x y) = y ∧
    path (exchange x y) ≠ path (𝟙 (point a)) ∧
    ¬ Nonempty (RawBasedElimination (point a)) := by
  have move : basedJ target (origin := point a) x (exchange x y) = y := by
    classical
    exact Equiv.swap_apply_left x y
  have diff : exchange x y ≠ 𝟙 (point a) := by
    intro eq
    rw [eq] at move
    exact ne ((basedJ_beta target (origin := point a) x).symm.trans move)
  exact ⟨move, mt (faithful _ _).mp diff, fun ⟨elim⟩ =>
    diff (rawBasedElimination_loopUIP elim _)⟩

theorem constant_not_path (x y : Elements a) (ne : x ≠ y) :
    ¬ ∃ w : point a ⟶ point a, path w = encodeFunction (b := fun _ => a) (fun _ => x) := by
  rw [image, decode_encode_function]
  exact fun h => ne (h.1 (a₁ := x) (a₂ := y) rfl)

end Mettapedia.Logic.HOL.Embedding.ZFSetIdentityTransport
