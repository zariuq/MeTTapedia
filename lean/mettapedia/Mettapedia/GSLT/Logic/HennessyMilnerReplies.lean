module

public import Mettapedia.GSLT.Logic.HennessyMilnerClasses

/-!
# Boolean evaluation with finitely many replies per question

The states, observations and labels may all be infinite. At a fixed state
and label we need sound and exhaustive replies only up to the distinctions
the system can observe. Their order and repetitions are immaterial.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.HennessyMilner

universe u a b

variable {S : GSLT.{u}} {M : System.{a,b} S}

structure Replies (M : System.{a,b} S) where
  atom : M.Atom → S.Term → Bool
  next : M.Label → S.Term → List S.Term
  observed : ∀ z x, atom z x = true ↔ M.observes z x
  sound : ∀ l x, ∀ y ∈ next l x, ∃ t, M.act l x t ∧ M.Bisimilar y t
  covers : ∀ l x t, M.act l x t → ∃ y ∈ next l x, M.Bisimilar y t

namespace Replies

/-- A common implementation lists representatives of equation classes. -/
def ofModulo (atom : M.Atom → S.Term → Bool)
    (next : M.Label → S.Term → List S.Term)
    (observed : ∀ z x, atom z x = true ↔ M.observes z x)
    (labels : ∀ l x t, M.act l x t ↔ ∃ y ∈ next l x, S.Equiv y t) :
    Replies M where
  atom := atom
  next := next
  observed := observed
  sound l x y hy :=
    ⟨y, (labels l x y).mpr ⟨y, hy, S.equations.iseqv.refl y⟩, M.bisimilar_refl y⟩
  covers := by
    intro l x t h
    obtain ⟨y, hy, eq⟩ := (labels l x t).mp h
    exact ⟨y, hy, M.bisimilar_of_equiv eq⟩

variable (R : Replies M)

def run : Formula M.Atom M.Label → S.Term → Bool
  | .top, _ => true
  | .atom a, x => R.atom a x
  | .neg f, x => !(run f x)
  | .conj f g, x => run f x && run g x
  | .dia l f, x => (R.next l x).any (run f)

theorem run_iff (f : Formula M.Atom M.Label) (x : S.Term) :
    R.run f x = true ↔ M.sat f x := by
  induction f generalizing x with
  | top => exact iff_true_intro rfl
  | atom a => exact R.observed a x
  | neg f ih =>
    change (!R.run f x) = true ↔ ¬ M.sat f x
    rw [← ih, Bool.not_eq_true', Bool.not_eq_true]
  | conj f g ih jh =>
    rw [run, System.sat, Bool.and_eq_true, ih, jh]
  | dia l f ih =>
    rw [run, System.sat, List.any_eq_true]
    constructor
    · rintro ⟨y, hy, e⟩
      obtain ⟨t, ht, bi⟩ := R.sound l x y hy
      exact ⟨t, ht, (M.logicallyEquivalent_of_bisimilar bi f).mp ((ih y).mp e)⟩
    · rintro ⟨t, ht, e⟩
      obtain ⟨y, hy, bi⟩ := R.covers l x t ht
      exact ⟨y, hy, (ih y).mpr ((M.logicallyEquivalent_of_bisimilar bi f).mpr e)⟩

theorem classes_iff (f : Formula M.Atom M.Label) (x : S.Term) :
    R.run f x = true ↔ M.classes.sat f (Quotient.mk _ x) :=
  (R.run_iff f x).trans (M.classes_sat f x).symm

theorem observes (f : Formula M.Atom M.Label) {x y : S.Term}
    (b : M.Bisimilar x y) : R.run f x = R.run f y := by
  apply Bool.eq_iff_iff.mpr
  rw [R.run_iff, R.run_iff]
  exact M.logicallyEquivalent_of_bisimilar b f

theorem finite (R : Replies M) : M.ImageFiniteBisimilar := by
  intro l x
  refine ⟨_, List.finite_toSet (R.next l x), ?_⟩
  intro t ht
  obtain ⟨y, hy, bi⟩ := R.covers l x t ht
  exact ⟨y, hy, M.bisimilar_symm bi⟩

/-- Equality of every Boolean answer detects precisely bisimilarity.
Each individual answer terminates. Universal equality is a separate question. -/
theorem adequate (x y : S.Term) :
    (∀ f, R.run f x = R.run f y) ↔ M.Bisimilar x y := by
  constructor
  · intro h
    apply (M.logicallyEquivalent_iff_bisimilar_of_imageFiniteBisimilar R.finite x y).mp
    intro f
    rw [← R.run_iff, ← R.run_iff, h]
  · exact fun bi f => R.observes f bi

theorem adequate_classes (x y : S.Term) :
    (∀ f, R.run f x = R.run f y) ↔
      M.classes.Bisimilar (Quotient.mk _ x) (Quotient.mk _ y) :=
  (R.adequate x y).trans (M.classes_bisimilar (Quotient.mk _ x) (Quotient.mk _ y)).symm

end Replies

end Mettapedia.GSLT.HennessyMilner

