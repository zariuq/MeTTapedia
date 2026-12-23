module

public import Mettapedia.Logic.TierZero.Adequacy.MM0LogicSource.PeanoReplacement

/-!
# Every operation of Peano arithmetic respects equality

`Interchangeable D h s p q` says that under the hypothesis `h` two terms `p` and `q` of the sort `s` are equal: as
formulas they are equivalent, as numbers equal, as sets they have the same elements. It says this in every context
that extends the given one, so that it can be used below binders.

The twelve primitive operations of the table respect it (`Interchangeable.im` to `Interchangeable.mul`). The
operation `the`, the only element of a set, needs a distinction of cases: two sets with the same elements have the
same only element, or neither has one.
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

namespace Arithmetic
variable (s : Arithmetic D)
include s

/-! ## Substitution and the only element -/

omit s in
/-- The variables of a context below a new number variable. -/
abbrev next : Ren (Sg B) Ω (sortOf nat :: Ω) := fun _ v => .succ v

omit s in
/-- A formula below one new variable, below another one in between. -/
abbrev inner (p : E B (sortOf nat :: Ω) wff) : E B (sortOf nat :: sortOf nat :: Ω) wff :=
  rename (S := Sg B) (liftRen (fun _ v => .succ v) [sortOf nat]) p

theorem sb_congr (a : E B Ω nat) {h : E B Ω wff} {p q : E B (sortOf nat :: Ω) wff}
    (hpq : Holds D (Im (up (up h)) (Iff (inner p) (inner q)))) : Holds D (Im h (Iff (Sb a p) (Sb a q))) :=
  have first : Holds D (Im (up (up h)) (Iff (Im (Eq new (up new)) (inner p)) (Im (Eq new (up new)) (inner q)))) :=
    s.taut fun e t => by
      have := t.of hpq
      simp only [t.im, s.iff t] at *
      tauto
  have second : Holds D (Im (up h) (Iff (Im (Eq new (up a)) (Al (Im (Eq new (up new)) (inner p))))
      (Im (Eq new (up a)) (Al (Im (Eq new (up new)) (inner q)))))) :=
    s.taut fun e t => by
      have := t.of (s.al_congr first)
      simp only [t.im, s.iff t] at *
      tauto
  s.taut fun e t => by
    have := t.of (s.al_congr second)
    simp only [t.im, s.iff t, s.same t (sb_def s.written a p), s.same t (sb_def s.written a q)] at *
    exact this

/-- **Sets with the same elements have the same only element**, or neither has one. -/
theorem the_congr (A C : E B Ω set) : Holds D (Im (Eqs A C) (Eq (The A) (The C))) := by
  have both : ∀ F G : E B Ω set, Holds D (Im (Ex (Eqs (up F) only)) (Im (Eqs F G) (Eq (The F) (The G)))) := fun F G => by
    have step : Holds D (Im (Eqs (up F) only) (up (Im (Eqs F G) (Eq (The F) (The G))))) := s.taut fun e t => by
      have h₁ := t.of (theid s.written (up F) new)
      have h₂ := t.of (theid s.written (up G) new)
      have h₃ := t.of (s.eqs_trans (up G) (up F) only)
      have h₄ := t.of (s.eqs_symm (up F) (up G))
      have h₅ := t.of (s.eq_symm (The (up G)) new)
      have h₆ := t.of (s.eq_trans (The (up F)) new (The (up G)))
      rw [show up (Im (Eqs F G) (Eq (The F) (The G))) = Im (up (Eqs F G)) (up (Eq (The F) (The G))) from rename_Im _ _ _,
        show up (Eqs F G) = Eqs (up F) (up G) from rename_Eqs _ F G,
        show up (Eq (The F) (The G)) = Eq (up (The F)) (up (The G)) from rename_Eq _ _ _,
        show up (The F) = The (up F) from rename_The _ F, show up (The G) = The (up G) from rename_The _ G]
      simp only [t.im] at *
      exact fun one same => h₆ (h₁ one) (h₅ (h₂ (h₃ (h₄ same) one)))
    exact s.taut fun e t => by
      have h₁ := t.of (ax_gen s.written step)
      have h₂ := t.of (s.ex_elim (Eqs (up F) only) (Im (Eqs F G) (Eq (The F) (The G))))
      simp only [t.im] at *
      exact h₂ h₁
  refine s.taut fun e t => ?_
  have h₁ := t.of (both A C)
  have h₂ := t.of (both C A)
  have h₃ := t.of (s.eqs_symm A C)
  have h₄ := t.of (the0 s.written A)
  have h₅ := t.of (the0 s.written C)
  have h₆ := t.of (s.eq_symm (The C) Zero)
  have h₇ := t.of (s.eq_trans (The A) Zero (The C))
  have h₈ := t.of (s.eq_symm (The C) (The A))
  simp only [t.im, t.no] at *
  intro same
  by_cases one : e (Ex (Eqs (up A) only))
  · exact h₁ one same
  · by_cases other : e (Ex (Eqs (up C) only))
    · exact h₈ (h₂ other (h₃ same))
    · exact h₇ (h₄ one) (h₆ (h₅ other))

end Arithmetic

open Arithmetic (next inner)

/-! ## Equal terms -/

/-- Two terms are equal, in the sense of their sort, under a hypothesis. -/
def Agree (D : Query Judged B → Prop) (h : E B Ω wff) : (s : Nat) → E B Ω s → E B Ω s → Prop
  | 0, p, q => Holds D (Im h (Iff p q))
  | 1, a, b => Holds D (Im h (Eq a b))
  | 2, A, C => Holds D (Im h (Eqs A C))
  | _ + 3, _, _ => True

/-- **Two terms are equal under a hypothesis**, in every longer context. -/
def Interchangeable (D : Query Judged B → Prop) (h : E B Ω wff) (s : Nat) (p q : E B Ω s) : Prop :=
  ∀ (Ω' : List (Ty H V)) (ρ : Ren (Sg B) Ω Ω'), Agree D (rename ρ h) s (rename ρ p) (rename ρ q)

theorem rename_up (ρ : Ren (Sg B) Ω Ω') {s : Nat} (t : E B Ω s) :
    rename (S := Sg B) (liftRen ρ [sortOf nat]) (up t) = up (rename ρ t) :=
  (rename_comp (S := Sg B) (fun _ v => .succ v) (liftRen ρ [sortOf nat]) t).trans
    (rename_comp (S := Sg B) ρ (fun _ v => .succ v) t).symm

namespace Interchangeable
variable (s : Arithmetic D) {h : E B Ω wff}

theorem renamed {n : Nat} {p q : E B Ω n} (hpq : Interchangeable D h n p q) (ρ : Ren (Sg B) Ω Ω') :
    Interchangeable D (rename ρ h) n (rename ρ p) (rename ρ q) := fun _ ρ' => by
  rw [rename_comp, rename_comp, rename_comp]
  exact hpq _ _

include s

theorem refl : ∀ (n : Nat) (p : E B Ω n), Interchangeable D h n p p
  | 0, _ => fun _ _ => s.taut fun _ t => (t.im _ _).mpr fun _ => (s.iff t _ _).mpr Iff.rfl
  | 1, a => fun _ ρ => s.taut fun _ t => (t.im _ _).mpr fun _ => t.of (s.eq_refl (rename ρ a))
  | 2, A => fun _ ρ => s.taut fun _ t => (t.im _ _).mpr fun _ => t.of (s.eqs_refl (rename ρ A))
  | _ + 3, _ => fun _ _ => trivial

theorem im {p p' q q' : E B Ω wff} (hp : Interchangeable D h wff p p') (hq : Interchangeable D h wff q q') :
    Interchangeable D h wff (Im p q) (Im p' q') := fun _ ρ => by
  have hp : Holds D _ := hp _ ρ
  have hq : Holds D _ := hq _ ρ
  rw [rename_Im, rename_Im]
  refine s.taut fun e t => ?_
  have hp := t.of hp
  have hq := t.of hq
  simp only [t.im, s.iff t] at *
  exact fun hh => ⟨fun f hx => (hq hh).mp (f ((hp hh).mpr hx)), fun f hx => (hq hh).mpr (f ((hp hh).mp hx))⟩

theorem no {p p' : E B Ω wff} (hp : Interchangeable D h wff p p') : Interchangeable D h wff (No p) (No p') := fun _ ρ => by
  have hp : Holds D _ := hp _ ρ
  rw [rename_No, rename_No]
  refine s.taut fun e t => ?_
  have hp := t.of hp
  simp only [t.im, t.no, s.iff t] at *
  exact fun hh => not_congr (hp hh)

theorem al {p p' : E B (sortOf nat :: Ω) wff} (hp : Interchangeable D (up h) wff p p') :
    Interchangeable D h wff (Al p) (Al p') := fun _ ρ => by
  have hp : Holds D _ := hp _ (liftRen ρ [sortOf nat])
  rw [rename_up] at hp
  rw [rename_Al, rename_Al]
  exact s.al_congr hp

theorem eq {a a' b b' : E B Ω nat} (ha : Interchangeable D h nat a a') (hb : Interchangeable D h nat b b') :
    Interchangeable D h wff (Eq a b) (Eq a' b') := fun _ ρ => by
  have ha : Holds D _ := ha _ ρ
  have hb : Holds D _ := hb _ ρ
  rw [rename_Eq, rename_Eq]
  generalize rename ρ a = a, rename ρ a' = a', rename ρ b = b, rename ρ b' = b', rename ρ h = h at *
  refine s.taut fun e t => ?_
  have ha := t.of ha
  have hb := t.of hb
  have h₁ := t.of (ax_7 s.written a a' b)
  have h₂ := t.of (s.eq_trans a' b b')
  have h₃ := t.of (s.eq_trans a a' b')
  have h₄ := t.of (s.eq_trans a b' b)
  have h₅ := t.of (s.eq_symm b b')
  simp only [t.im, s.iff t] at *
  exact fun hh => ⟨fun f => h₂ (h₁ (ha hh) f) (hb hh), fun f => h₄ (h₃ (ha hh) f) (h₅ (hb hh))⟩

theorem ab {p p' : E B (sortOf nat :: Ω) wff} (hp : Interchangeable D (up h) wff p p') :
    Interchangeable D h set (Ab p) (Ab p') := fun _ ρ => by
  show Holds D _
  rw [rename_Ab, rename_Ab]
  have hp := hp.renamed (liftRen ρ [sortOf nat])
  rw [rename_up] at hp
  generalize rename (S := Sg B) (liftRen ρ [sortOf nat]) p = p, rename (S := Sg B) (liftRen ρ [sortOf nat]) p' = p',
    rename ρ h = h at *
  have deep : Holds D (Im (up (up (up h))) (Iff (inner (inner p))
      (inner (inner p')))) := by
    have here := hp.renamed (liftRen (next (B := B)) [sortOf nat])
    rw [rename_up] at here
    have here : Holds D _ := here _ (liftRen (next (B := B)) [sortOf nat])
    rw [rename_up] at here
    exact here
  have pointwise : Holds D (Im (up h) (Iff (El new (up (Ab p))) (El new (up (Ab p'))))) := s.taut fun e t => by
    rw [show up (Ab p) = Ab (inner p) from rename_Ab _ p,
      show up (Ab p') = Ab (inner p') from rename_Ab _ p']
    have h₁ := t.of (elab_axiom s.written new (inner p))
    have h₂ := t.of (elab_axiom s.written new (inner p'))
    have h₃ := t.of (s.sb_congr new deep)
    simp only [t.im, s.iff t] at *
    exact fun hh => (h₁.trans (h₃ hh)).trans h₂.symm
  exact s.taut fun e t => by
    have h₁ := t.of (s.al_intro pointwise)
    simp only [t.im, s.eqs t] at *
    exact h₁

theorem el {a a' : E B Ω nat} {A A' : E B Ω set} (ha : Interchangeable D h nat a a') (hA : Interchangeable D h set A A') :
    Interchangeable D h wff (El a A) (El a' A') := fun _ ρ => by
  have ha : Holds D _ := ha _ ρ
  have hA : Holds D _ := hA _ ρ
  rw [rename_El, rename_El]
  refine s.taut fun e t => ?_
  have ha := t.of ha
  have hA := t.of hA
  have h₁ := t.of (s.el_left (rename ρ a) (rename ρ a') (rename ρ A))
  have h₂ := t.of (s.eqs_at (rename ρ a') (rename ρ A) (rename ρ A'))
  simp only [t.im, s.iff t] at *
  exact fun hh => (h₁ (ha hh)).trans (h₂ (hA hh))

theorem suc {a a' : E B Ω nat} (ha : Interchangeable D h nat a a') : Interchangeable D h nat (Suc a) (Suc a') :=
  fun _ ρ => by
  have ha : Holds D _ := ha _ ρ
  rw [rename_Suc, rename_Suc]
  refine s.taut fun e t => ?_
  have ha := t.of ha
  have h₁ := t.of (peano2 s.written (rename ρ a) (rename ρ a'))
  simp only [t.im, s.iff t] at *
  exact fun hh => h₁.mpr (ha hh)

theorem the {A A' : E B Ω set} (hA : Interchangeable D h set A A') : Interchangeable D h nat (The A) (The A') :=
  fun _ ρ => by
  have hA : Holds D _ := hA _ ρ
  rw [rename_The, rename_The]
  refine s.taut fun e t => ?_
  have hA := t.of hA
  have h₁ := t.of (s.the_congr (rename ρ A) (rename ρ A'))
  simp only [t.im] at *
  exact fun hh => h₁ (hA hh)

theorem add {a a' b b' : E B Ω nat} (ha : Interchangeable D h nat a a') (hb : Interchangeable D h nat b b') :
    Interchangeable D h nat (Add a b) (Add a' b') := fun _ ρ => by
  have ha : Holds D _ := ha _ ρ
  have hb : Holds D _ := hb _ ρ
  rw [rename_Add, rename_Add]
  refine s.taut fun e t => ?_
  have ha := t.of ha
  have hb := t.of hb
  have h₁ := t.of (addeq s.written (rename ρ a) (rename ρ a') (rename ρ b) (rename ρ b'))
  simp only [t.im] at *
  exact fun hh => h₁ (ha hh) (hb hh)

theorem mul {a a' b b' : E B Ω nat} (ha : Interchangeable D h nat a a') (hb : Interchangeable D h nat b b') :
    Interchangeable D h nat (Mul a b) (Mul a' b') := fun _ ρ => by
  have ha : Holds D _ := ha _ ρ
  have hb : Holds D _ := hb _ ρ
  rw [rename_Mul, rename_Mul]
  refine s.taut fun e t => ?_
  have ha := t.of ha
  have hb := t.of hb
  have h₁ := t.of (muleq s.written (rename ρ a) (rename ρ a') (rename ρ b) (rename ρ b'))
  simp only [t.im] at *
  exact fun hh => h₁ (ha hh) (hb hh)

end Interchangeable

end Mettapedia.Logic.TierZero.Adequacy.MM0LogicSource.Peano
