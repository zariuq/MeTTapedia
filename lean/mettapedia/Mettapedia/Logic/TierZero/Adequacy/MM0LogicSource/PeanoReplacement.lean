module

public import Mettapedia.Logic.TierZero.Adequacy.MM0LogicSource.PeanoInstances
public import Mettapedia.Logic.TierZero.Adequacy.MM0LogicSource.Valuations

/-!
# Equals can be replaced in Peano arithmetic

Every operation of `peano.mm0` respects equality: equivalence of formulas, equality of numbers, and having the same
elements for sets. This is proved from the axioms, one operation at a time (`Interchangeable.im` to
`Interchangeable.mul`). Propositional steps are checked for truth values (`Arithmetic.taut`).

The statements are about any set of sequents that is closed under the core of the page, under equality, and under the
axioms of the table.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Logic.TierZero.Adequacy.MM0LogicSource.Peano
open Mettapedia.GSLT.LanguageDef.ModuleSource
open Mettapedia.GSLT.LanguageDef.Parametric
open Mettapedia.GSLT.Compilation.Correctness
open Mettapedia.OSLF.Binding
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.Interface.Frames (Frame)
open GuardedPremises (Query Facts)
open FamilyFormation (Instances Equality equation equations)

variable {V : Type} {B : Frame (Constructor.signature (Terms constructors) V)} {Ω Ω' : List (Ty H V)}
  {D : Query Judged B → Prop}

/-! ## Truth values -/

/-- The set of sequents is closed under the core of the page, under equality, and under the axioms of the table. -/
structure Arithmetic (D : Query Judged B → Prop) : Prop where
  core : Closed D
  equality : Equality (js := coreJudgments) D
  written : (tablePage.Written Λ B).Holds D

/-- Truth values for the formulas of a context that respect implication and negation, and make every theorem true. -/
structure Truth (D : Query Judged B → Prop) (e : E B Ω wff → Prop) : Prop where
  im : ∀ p q, e (Im p q) ↔ (e p → e q)
  no : ∀ p, e (No p) ↔ ¬ e p
  of : ∀ {p}, Holds D p → e p

namespace Arithmetic
variable (s : Arithmetic D)
include s

/-- **A formula that is true under all truth values is a theorem.** -/
theorem taut {p : E B Ω wff} (all : ∀ e, Truth D e → e p) : Holds D p :=
  PropositionalTheory.complete (im := Im) (no := No) (S := {p | Holds D p})
    ⟨ax_1 s.written, ax_2 s.written, ax_3 s.written, ax_mp s.written⟩ fun e im no of => all e ⟨im, no, fun h => of _ h⟩

/-- Equal formulas on the page imply each other. -/
theorem implied {p q : E B Ω wff} (same : ∀ hs, D ⟨Ω, hs, equation (js := coreJudgments) p q⟩) : Holds D (Im p q) :=
  fun hs => by
    have pairs : ∀ x ∈ ([⟨Ω, FamilyFormation.writtenHyps hs, equation (js := coreJudgments) p p⟩,
        ⟨Ω, FamilyFormation.writtenHyps hs, equation (js := coreJudgments) p q⟩] : List (Query Judged B)), D x := by
      simp only [List.forall_mem_cons]
      exact ⟨s.equality.refl _ p, same _, by simp⟩
    have equal : D ⟨Ω, hs, equation (js := coreJudgments) (Im p p) (Im p q)⟩ := kernel!
      s.equality.congr (hs := hs) (.inl (Λ.map.opMap ⟨0, ⟨[may wff, may wff], wff, ∅⟩, by kernel_rfl, rfl⟩))
        (xs := .cons (bs := []) p (.cons (bs := []) p .nil)) (ys := .cons (bs := []) p (.cons (bs := []) q .nil))
        (kernel! pairs)
    exact s.core.conversion hs _ _ (s.taut (p := Im p p) (fun e t => (t.im p p).mpr id) hs) equal

section
variable {e : E B Ω wff → Prop} (t : Truth D e)
include t

theorem same {p q : E B Ω wff} (equal : ∀ hs, D ⟨Ω, hs, equation (js := coreJudgments) p q⟩) : e p ↔ e q :=
  ⟨(t.im _ _).mp (t.of (s.implied equal)), (t.im _ _).mp (t.of (s.implied fun hs => s.equality.symm (equal hs)))⟩

theorem an (p q : E B Ω wff) : e (An p q) ↔ (e p ∧ e q) := by
  rw [s.same t (an_def s.written p q), t.no, t.im, t.no]
  tauto

theorem iff (p q : E B Ω wff) : e (Iff p q) ↔ (e p ↔ e q) := by
  rw [s.same t (iff_def s.written p q), s.an t, t.im, t.im]
  tauto

theorem ex (p : E B (sortOf nat :: Ω) wff) : e (Ex p) ↔ ¬ e (Al (No p)) := by
  rw [s.same t (ex_def s.written p), t.no]

theorem eqs (A C : E B Ω set) : e (Eqs A C) ↔ e (Al (Iff (El new (up A)) (El new (up C)))) :=
  s.same t (eqs_def s.written A C)
end

/-! ## Quantifiers -/

theorem al_intro {h : E B Ω wff} {p : E B (sortOf nat :: Ω) wff} (hp : Holds D (Im (up h) p)) : Holds D (Im h (Al p)) :=
  s.taut fun e t => by
    have h₁ := t.of (ax_gen s.written hp)
    have h₂ := t.of (ax_4 s.written (up h) p)
    have h₃ := t.of (ax_5 s.written h)
    simp only [t.im] at *
    tauto

/-- What follows from two formulas follows from them for all numbers. -/
theorem al_two {p q r : E B (sortOf nat :: Ω) wff} (h : Holds D (Im p (Im q r))) : Holds D (Im (Al p) (Im (Al q) (Al r))) :=
  s.taut fun e t => by
    have h₁ := t.of (ax_gen s.written h)
    have h₂ := t.of (ax_4 s.written p (Im q r))
    have h₃ := t.of (ax_4 s.written q r)
    simp only [t.im] at *
    tauto

theorem al_congr {h : E B Ω wff} {p q : E B (sortOf nat :: Ω) wff} (hpq : Holds D (Im (up h) (Iff p q))) :
    Holds D (Im h (Iff (Al p) (Al q))) :=
  have forward : Holds D (Im (up h) (Im p q)) := s.taut fun e t => by
    have := t.of hpq
    simp only [t.im, s.iff t] at *
    tauto
  have backward : Holds D (Im (up h) (Im q p)) := s.taut fun e t => by
    have := t.of hpq
    simp only [t.im, s.iff t] at *
    tauto
  s.taut fun e t => by
    have h₁ := t.of (s.al_two forward)
    have h₂ := t.of (s.al_two backward)
    have h₃ := t.of (ax_5 s.written h)
    simp only [t.im, s.iff t] at *
    tauto

/-- What follows from a formula, whatever the number is, follows from the existence of such a number. -/
theorem ex_elim (p : E B (sortOf nat :: Ω) wff) (c : E B Ω wff) : Holds D (Im (Al (Im p (up c))) (Im (Ex p) c)) :=
  have step : Holds D (Im (up (No c)) (Im (Im p (up c)) (No p))) := s.taut fun e t => by
    rw [show up (No c) = No (up c) from rename_No _ c]
    simp only [t.im, t.no]
    tauto
  s.taut fun e t => by
    have h₁ := t.of (s.al_two step)
    have h₂ := t.of (ax_5 s.written (No c))
    simp only [t.im, t.no, s.ex t] at *
    tauto

/-- **Every number is the value of a variable**: what holds of a variable that is equal to it holds. -/
theorem witness {a : E B Ω nat} {c : E B Ω wff} (h : Holds D (Im (Eq new (up a)) (up c))) : Holds D c :=
  s.taut fun e t => by
    have h₁ := t.of (ax_gen s.written h)
    have h₂ := t.of (s.ex_elim (Eq new (up a)) c)
    have h₃ := t.of (ax_6 s.written a)
    simp only [t.im] at *
    exact h₂ h₁ h₃

/-! ## Equality of numbers and of sets -/

theorem eq_refl (a : E B Ω nat) : Holds D (Eq a a) :=
  s.witness (a := a) (s.taut fun e t => by
    have h := t.of (ax_7 s.written new (up a) (up a))
    rw [show up (Eq a a) = Eq (up a) (up a) from rename_Eq _ a a]
    simp only [t.im] at *
    tauto)

theorem eq_symm (a b : E B Ω nat) : Holds D (Im (Eq a b) (Eq b a)) :=
  s.taut fun e t => by
    have h₁ := t.of (ax_7 s.written a b a)
    have h₂ := t.of (s.eq_refl a)
    simp only [t.im] at *
    tauto

theorem eq_trans (a b c : E B Ω nat) : Holds D (Im (Eq a b) (Im (Eq b c) (Eq a c))) :=
  s.taut fun e t => by
    have h₁ := t.of (ax_7 s.written b a c)
    have h₂ := t.of (s.eq_symm a b)
    simp only [t.im] at *
    tauto

theorem eqs_refl (A : E B Ω set) : Holds D (Eqs A A) :=
  s.taut fun e t => by
    rw [s.eqs t]
    exact t.of (ax_gen s.written (s.taut fun e t => (s.iff t _ _).mpr Iff.rfl))

theorem eqs_symm (A C : E B Ω set) : Holds D (Im (Eqs A C) (Eqs C A)) :=
  have step : Holds D (Im (Iff (El new (up A)) (El new (up C))) (Im (Iff (El new (up A)) (El new (up C)))
      (Iff (El new (up C)) (El new (up A))))) := s.taut fun e t => by
    simp only [t.im, s.iff t]
    tauto
  s.taut fun e t => by
    have h := t.of (s.al_two step)
    simp only [t.im, s.eqs t] at *
    tauto

theorem eqs_trans (A C F : E B Ω set) : Holds D (Im (Eqs A C) (Im (Eqs C F) (Eqs A F))) :=
  have step : Holds D (Im (Iff (El new (up A)) (El new (up C))) (Im (Iff (El new (up C)) (El new (up F)))
      (Iff (El new (up A)) (El new (up F))))) := s.taut fun e t => by
    simp only [t.im, s.iff t]
    tauto
  s.taut fun e t => by
    have h := t.of (s.al_two step)
    simp only [t.im, s.eqs t] at *
    exact h

/-- Equal numbers belong to the same sets. -/
theorem el_left (a b : E B Ω nat) (A : E B Ω set) : Holds D (Im (Eq a b) (Iff (El a A) (El b A))) :=
  s.taut fun e t => by
    have h₁ := t.of (ax_8 s.written a b A)
    have h₂ := t.of (ax_8 s.written b a A)
    have h₃ := t.of (s.eq_symm a b)
    simp only [t.im, s.iff t] at *
    exact fun h => ⟨h₁ h, h₂ (h₃ h)⟩

/-- Sets with the same elements have the same elements at every number. -/
theorem eqs_at (a : E B Ω nat) (A C : E B Ω set) : Holds D (Im (Eqs A C) (Iff (El a A) (El a C))) :=
  have step : Holds D (Im (Iff (El new (up A)) (El new (up C))) (Im (Iff (El new (up A)) (El new (up C)))
      (Im (Eq new (up a)) (up (Iff (El a A) (El a C)))))) := s.taut fun e t => by
    have h₁ := t.of (s.el_left new (up a) (up A))
    have h₂ := t.of (s.el_left new (up a) (up C))
    rw [show up (Iff (El a A) (El a C)) = Iff (up (El a A)) (up (El a C)) from rename_Iff _ _ _,
      show up (El a A) = El (up a) (up A) from rename_El _ a A, show up (El a C) = El (up a) (up C) from rename_El _ a C]
    simp only [t.im, s.iff t] at *
    exact fun h _ same => (h₁ same).symm.trans (h.trans (h₂ same))
  s.taut fun e t => by
    have h₁ := t.of (s.al_two step)
    have h₂ := t.of (s.ex_elim (Eq new (up a)) (Iff (El a A) (El a C)))
    have h₃ := t.of (ax_6 s.written a)
    simp only [t.im, s.eqs t] at *
    tauto

end Arithmetic

end Mettapedia.Logic.TierZero.Adequacy.MM0LogicSource.Peano
