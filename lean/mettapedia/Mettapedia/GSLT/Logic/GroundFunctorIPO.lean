module

public import Mettapedia.CategoryTheory.GroundFunctorCategory
public import Mettapedia.GSLT.Logic.IPOSystem

/-!
# Least enabling labels of a functorial action

The values may be open terms at a fixed scope or classes of processes.
A bound places an agent and a selected redex in the same state. A relative
pushout, when available for that bound, factors both placements through
an idem pushout. The factorization transports the reactum as well.

At an identity label every mediator is forced. This gives an exact
criterion for a reduction without an observer to carry the identity
label, and a sufficient condition in terms of retractions of interfaces.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.RelativePushout

open _root_.CategoryTheory

universe u v

variable {C : Type u} [Category.{v} C] {O X R : C}
  {p : O ⟶ X} {r : O ⟶ R} {d : R ⟶ X}

theorem identity_label_iff (w : p ≫ 𝟙 X = r ≫ d) :
    IsIdemPushout p r (𝟙 X) d w ↔
      ∀ c : Candidate p r (𝟙 X) d, d ≫ c.inl = c.inr := by
  constructor
  · intro least c
    obtain ⟨j, ⟨left, right, _⟩, _⟩ := least c
    have eq : j = c.inl := (Category.id_comp j).symm.trans left
    exact (congrArg (d ≫ ·) eq.symm).trans right
  · intro forced c
    refine ⟨c.inl, ⟨Category.id_comp _, forced c, c.fac_left⟩, ?_⟩
    exact fun j h => (Category.id_comp j).symm.trans h.1

theorem identity_label_of_retractions
    (rigid : ∀ {Y : C} (s : X ⟶ Y) (q : Y ⟶ X), s ≫ q = 𝟙 X → q ≫ s = 𝟙 Y)
    (w : p ≫ 𝟙 X = r ≫ d) : IsIdemPushout p r (𝟙 X) d w := by
  apply (identity_label_iff w).mpr
  intro candidate
  have inv := rigid candidate.inl candidate.down candidate.fac_left
  refine (congrArg (· ≫ candidate.inl) candidate.fac_right.symm).trans ?_
  rw [Category.assoc, inv, Category.comp_id]

end Mettapedia.GSLT.RelativePushout

namespace Mettapedia.CategoryTheory.GroundFunctor

open _root_.CategoryTheory
open Mettapedia.GSLT.RelativePushout Mettapedia.GSLT.RedexRelativeCongruence

universe u v w z

variable {C : Type u} [Category.{v} C] {F : C ⥤ Type w} {X R Y : C}

structure Reaction (F : C ⥤ Type w) where
  interface : C
  input : F.obj interface
  output : F.obj interface

def Reaction.rule (r : Reaction F) : ReactionRule (Object.origin : Object F) where
  codomain := .interface r.interface
  redex := value r.input
  reactum := value r.output

theorem square {x : F.obj X} {l : F.obj R} {k : X ⟶ Y} {d : R ⟶ Y}
    (h : F.map k x = F.map d l) :
    value x ≫ context F k = value l ≫ context F d := congrArg Arrow.value h

/-- Leastness uses the same universal property as the general reactive system. -/
def Least {x : F.obj X} {l : F.obj R} {k : X ⟶ Y} {d : R ⟶ Y}
    (h : F.map k x = F.map d l) : Prop :=
  IsIdemPushout (value x) (value l) (context F k) (context F d) (square h)

theorem least_identity {x : F.obj X} {l : F.obj R} {d : R ⟶ X}
    (rigid : ∀ {Y : C} (s : X ⟶ Y) (q : Y ⟶ X), s ≫ q = 𝟙 X → q ≫ s = 𝟙 Y)
    (h : F.map (𝟙 X) x = F.map d l) : Least h :=
  identity_label_of_retractions (reflect_retraction rigid) (square h)

variable {I : Type z}

/-- Indexing by actual rule witnesses keeps different occurrences with
identical endpoints separate until their existence is all we ask for. -/
def rules (family : I → Reaction F) (r : ReactionRule (Object.origin : Object F)) : Prop :=
  ∃ i, (family i).rule = r

structure Firing (family : I → Reaction F) (x : F.obj X) (k : X ⟶ Y) (y : F.obj Y) where
  index : I
  frame : (family index).interface ⟶ Y
  before : F.map k x = F.map frame (family index).input
  minimal : Least before
  after : F.map frame (family index).output = y

theorem firing_iff (family : I → Reaction F) (x : F.obj X) (k : X ⟶ Y) (y : F.obj Y) :
    Nonempty (Firing family x k y) ↔
      ActIPO (rules family) (context F k) (value x) (value y) := by
  constructor
  · rintro ⟨e⟩
    exact ⟨(family e.index).rule, ⟨_,rfl⟩, context F e.frame, square e.before,
      e.minimal, congrArg Arrow.value e.after.symm⟩
  · rintro ⟨_, ⟨i,rfl⟩, bound, sq, least, target⟩
    change Arrow F (.interface (family i).interface) (.interface Y) at bound
    cases bound with
    | context d =>
      have before : F.map k x = F.map d (family i).input := Arrow.value.inj sq
      exact ⟨⟨i, d, before, least, (Arrow.value.inj target).symm⟩⟩

/-- Existence is required only for this one bound. The factorization
retains the very same rule index, and hence its parameter assignment. -/
theorem factor (family : I → Reaction F) (i : I) (x : F.obj X)
    (k : X ⟶ Y) (d : (family i).interface ⟶ Y)
    (existsRPO : ∃ c : Candidate (value x) (value (family i).input) (context F k) (context F d),
      IsRelativePushout c) :
    ∃ (Z : C) (label : X ⟶ Z) (smaller : (family i).interface ⟶ Z) (outer : Z ⟶ Y),
      label ≫ outer = k ∧ smaller ≫ outer = d ∧
      (∃ h : F.map label x = F.map smaller (family i).input, Least h) ∧
      (∃ e : Firing family x label (F.map smaller (family i).output), e.index = i) ∧
      F.map outer (F.map smaller (family i).output) = F.map d (family i).output := by
  obtain ⟨c, universal⟩ := existsRPO
  have minimal := isIdemPushout_of_isRelativePushout universal
  obtain ⟨apex, left, right, down, commutes, facL, facR⟩ := c
  change Arrow F (.interface X) apex at left
  cases left with
  | @context _ Z l =>
    change Arrow F (.interface (family i).interface) (.interface Z) at right
    change Arrow F (.interface Z) (.interface Y) at down
    cases right with
    | context f =>
      cases down with
      | context g =>
        have le : l ≫ g = k := Arrow.context.inj facL
        have fe : f ≫ g = d := Arrow.context.inj facR
        have matchAt : F.map l x = F.map f (family i).input := Arrow.value.inj commutes
        refine ⟨Z, l, f, g, le, fe, ⟨matchAt, minimal⟩, ⟨⟨i, f, matchAt, minimal, rfl⟩, rfl⟩, ?_⟩
        rw [← fe, F.map_comp]
        rfl

end Mettapedia.CategoryTheory.GroundFunctor
