module

public import Mettapedia.CategoryTheory.LaxRelFunctors
public import Mettapedia.GSLT.Core.LooseRelationEquipment

/-!
# Proof-relevant relations and their support

A lax functor into proof-relevant relations keeps, for each arrow and each
pair of elements, a type of witnesses that the second element is an image of
the first, with a unit witness and a composition of witnesses. The relations
are the loose arrows of `LooseRelationEquipment`. Forgetting the witnesses
gives a lax functor into relations, its support. Conversely every lax functor
into relations is the support of the one whose witnesses are its proofs.

The relation of an arrow is represented by the companion of a function, in the
sense of `LooseRelationEquipment.Representation`, exactly when it is total and
univalent. This is the companion criterion
`Representation.nonempty_iff_total_and_deterministic` read through the
support.

The support forgets which witness relates a pair. Two pairs can each have a
witness while no single witness relates both. Evidence that must share a
witness is therefore kept together in one element of a lax functor into
relations: the uses of one bag form one element of `ReceivingBundles.bagUses`,
related by a single bijection of positions.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.CategoryTheory

open _root_.CategoryTheory
open Mettapedia.GSLT.LooseRelationEquipment (Loose Representation)

universe w v u

/-- A lax functor into proof-relevant relations. -/
structure LaxLooseFunctor (C : Type u) [Category.{v} C] where
  obj : C → Type w
  rel : ∀ {c d : C}, (c ⟶ d) → Loose (obj c) (obj d)
  unit : ∀ (c : C) (x : obj c), rel (𝟙 c) x x
  compose : ∀ {c d e : C} (a : c ⟶ d) (b : d ⟶ e) {x : obj c} {y : obj d} {z : obj e},
    rel a x y → rel b y z → rel (a ≫ b) x z

namespace LaxLooseFunctor

variable {C : Type u} [Category.{v} C]

/-- Forget the witnesses. -/
def support (L : LaxLooseFunctor.{w} C) : LaxRelFunctor.{w} C where
  obj := L.obj
  rel a x y := Nonempty (L.rel a x y)
  rel_id c x := ⟨L.unit c x⟩
  rel_comp := by
    intro c d e a b x y z l r
    obtain ⟨l⟩ := l
    obtain ⟨r⟩ := r
    exact ⟨L.compose a b l r⟩

end LaxLooseFunctor

namespace LaxRelFunctor

variable {C : Type u} [Category.{v} C]

/-- The proof-relevant relations whose witnesses are the proofs of a lax functor into relations. -/
def toLoose (R : LaxRelFunctor.{w} C) : LaxLooseFunctor.{w} C where
  obj := R.obj
  rel a x y := ULift.{w} (PLift (R.rel a x y))
  unit c x := ⟨⟨R.rel_id c x⟩⟩
  compose := by
    intro c d e a b x y z l r
    exact ⟨⟨R.rel_comp a b l.down.down r.down.down⟩⟩

theorem support_toLoose_rel (R : LaxRelFunctor.{w} C) {c d : C} (a : c ⟶ d) (x : R.obj c)
    (y : R.obj d) : (R.toLoose.support).rel a x y ↔ R.rel a x y :=
  ⟨fun ⟨h⟩ => h.down.down, fun h => ⟨⟨⟨h⟩⟩⟩⟩

/-- **The companion criterion.** The relation of an arrow is the companion of a function exactly
when it is total and univalent. -/
theorem representable_iff (R : LaxRelFunctor.{w} C) {c d : C} (a : c ⟶ d) :
    Nonempty (Representation (R.toLoose.rel a)) ↔ ∀ x, ∃! y, R.rel a x y := by
  rw [Representation.nonempty_iff_total_and_deterministic]
  constructor
  · rintro ⟨total, deterministic⟩ x
    obtain ⟨⟨y, ⟨⟨h⟩⟩⟩⟩ := total x
    refine ⟨y, h, fun y' h' => ?_⟩
    have := (deterministic x).allEq ⟨y', ⟨⟨h'⟩⟩⟩ ⟨y, ⟨⟨h⟩⟩⟩
    exact congrArg Sigma.fst this
  · intro h
    refine ⟨fun x => ?_, fun x => ⟨?_⟩⟩
    · obtain ⟨y, hy, -⟩ := h x
      exact ⟨⟨y, ⟨⟨hy⟩⟩⟩⟩
    · rintro ⟨y, ⟨⟨hy⟩⟩⟩ ⟨y', ⟨⟨hy'⟩⟩⟩
      obtain ⟨z, -, uniq⟩ := h x
      obtain rfl := (uniq y hy).trans (uniq y' hy').symm
      rfl

/-- The direct map of a representation sends each element to an image of it. -/
theorem representation_map_spec (R : LaxRelFunctor.{w} C) {c d : C} (a : c ⟶ d)
    (rep : Representation (R.toLoose.rel a)) (x : R.obj c) : R.rel a x (rep.map x) :=
  ((rep.exact x (rep.map x)).symm ⟨⟨rfl⟩⟩).down.down

end LaxRelFunctor

end Mettapedia.CategoryTheory
