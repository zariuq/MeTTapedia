module

public import Mettapedia.GSLT.Core.IndexedOperational
public import Mettapedia.GSLT.Logic.HennessyMilnerTransport

/-!
# Labelled systems on the operational equation quotient

The quotient has its own action relation and satisfaction predicate.
Projection is a cover. Its bisimilarity and logical equivalence coincide
with the pointwise relations previously descended to classes. Finite
covers are preserved and reflected, and translations and covers descend.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.HennessyMilner

open IndexedOperational

universe u v a b c d

variable {S : GSLT.{u}} {T : GSLT.{v}}

namespace System

variable (M : System.{a,b} S)

theorem act_congr {x y p q : S.Term} {l : M.Label}
    (h : S.Equiv x y) (k : S.Equiv p q) : M.act l x p ↔ M.act l y q := by
  constructor
  · intro step
    obtain ⟨z,hz,e⟩ := M.act_resp_left h step
    exact M.act_resp_right hz (S.equations.iseqv.trans (S.equations.iseqv.symm e) k)
  · intro step
    obtain ⟨z,hz,e⟩ := M.act_resp_left (S.equations.iseqv.symm h) step
    exact M.act_resp_right hz (S.equations.iseqv.symm (S.equations.iseqv.trans k e))

def classes : System (semanticTheory S) where
  Atom := M.Atom
  Label := M.Label
  observes a := Quotient.lift (M.observes a) fun _ _ h => propext (M.observes_resp a h)
  act l := Quotient.lift₂ (M.act l) fun _ _ _ _ h k => propext (M.act_congr h k)
  observes_resp _ _ _ e := by cases e; rfl
  act_resp_left := by
    intro l x y p e edge
    cases e
    exact ⟨p, edge, rfl⟩
  act_resp_right := by
    intro l x y p edge e
    cases e
    exact edge

def classCover : SystemCover M M.classes where
  mapTerm := Quotient.mk _
  mapAtom := id
  mapLabel := id
  mapEquiv := fun h => Quotient.sound h
  observes_iff := fun _ _ => Iff.rfl
  mapAct := fun h => h
  liftAct := by
    intro l x y h
    induction y using Quotient.inductionOn
    exact ⟨_, h, rfl⟩

theorem classes_sat (f : Formula M.Atom M.Label) (x : S.Term) :
    M.classes.sat f (Quotient.mk _ x) ↔ M.sat f x := by
  have h := M.classCover.sat_map f x
  change M.classes.sat (f.map id id) (Quotient.mk _ x) ↔ M.sat f x at h
  erw [Formula.map_id] at h
  exact h

theorem classes_psat (f : PosFormula M.Atom M.Label) (x : S.Term) :
    M.classes.psat f (Quotient.mk _ x) ↔ M.psat f x := by
  have h := M.classCover.psat_map f x
  change M.classes.psat (f.map id id) (Quotient.mk _ x) ↔ M.psat f x at h
  erw [PosFormula.map_id] at h
  exact h

theorem classes_bisimilar (x y : SemanticTerm S) :
    M.classes.Bisimilar x y ↔ M.bisimilarClass x y := by
  induction x using Quotient.inductionOn with
  | _ x =>
    induction y using Quotient.inductionOn with
    | _ y =>
      exact M.classCover.bisimilar_map_iff Function.surjective_id Function.surjective_id x y

theorem classes_logical (x y : SemanticTerm S) :
    M.classes.LogicallyEquivalent x y ↔ M.logicallyEquivalentClass x y := by
  induction x using Quotient.inductionOn with
  | _ x =>
    induction y using Quotient.inductionOn with
    | _ y =>
      rw [logicallyEquivalentClass_mk]
      exact forall_congr' fun f => iff_congr (M.classes_sat f x) (M.classes_sat f y)

theorem classes_image_finite_iff {R : S.Term → S.Term → Prop}
    {Q : SemanticTerm S → SemanticTerm S → Prop}
    (compat : ∀ x y, Q (Quotient.mk _ x) (Quotient.mk _ y) ↔ R x y) :
    M.classes.ImageFiniteUpTo Q ↔ M.ImageFiniteUpTo R := by
  constructor
  · intro h l x
    obtain ⟨xs, fin, cov⟩ := h l (Quotient.mk _ x)
    refine ⟨Quotient.out '' xs, fin.image _, ?_⟩
    intro y step
    obtain ⟨z, hz, e⟩ := cov (target := Quotient.mk _ y) step
    refine ⟨z.out, ⟨z, hz, rfl⟩, (compat _ _).mp ?_⟩
    exact (congrArg (Q _) (Quotient.out_eq z)).symm.mp e
  · intro h l x
    induction x using Quotient.inductionOn with
    | _ x =>
      obtain ⟨xs, fin, cov⟩ := h l x
      refine ⟨Quotient.mk _ '' xs, fin.image _, ?_⟩
      intro y
      induction y using Quotient.inductionOn with
      | _ y =>
        intro step
        obtain ⟨z, hz, e⟩ := cov (target := y) step
        exact ⟨_, ⟨z, hz, rfl⟩, (compat _ _).mpr e⟩

theorem classes_image_finite : M.classes.ImageFiniteModulo ↔ M.ImageFiniteModulo :=
  M.classes_image_finite_iff fun _ _ => ⟨fun h => Quotient.exact h, fun h => Quotient.sound h⟩

theorem classes_finite_behaviour :
    M.classes.ImageFiniteBisimilar ↔ M.ImageFiniteBisimilar :=
  M.classes_image_finite_iff fun _ _ => M.classes_bisimilar _ _

end System

variable {M : System.{a,b} S} {N : System.{c,d} T}

/-- Changing the presentation commutes with passing to equation classes. -/
def SystemTranslation.classes (F : SystemTranslation M N) :
    SystemTranslation M.classes N.classes where
  mapTerm := Quotient.map F.mapTerm fun _ _ h => F.mapEquiv h
  mapAtom := F.mapAtom
  mapLabel := F.mapLabel
  mapEquiv := fun h => congrArg _ h
  observes_iff := by
    intro z x
    induction x using Quotient.inductionOn
    exact F.observes_iff _ _
  mapAct := by
    intro l x y
    induction x using Quotient.inductionOn
    induction y using Quotient.inductionOn
    exact F.mapAct

def SystemCover.classes (F : SystemCover M N) : SystemCover M.classes N.classes where
  toSystemTranslation := F.toSystemTranslation.classes
  liftAct := by
    intro l x y
    induction x using Quotient.inductionOn with
    | _ x =>
      induction y using Quotient.inductionOn with
      | _ y =>
        intro h
        obtain ⟨z, hz, e⟩ := F.liftAct (label := l) (source := x) (target' := y) h
        exact ⟨Quotient.mk _ z, hz, Quotient.sound e⟩

end Mettapedia.GSLT.HennessyMilner

