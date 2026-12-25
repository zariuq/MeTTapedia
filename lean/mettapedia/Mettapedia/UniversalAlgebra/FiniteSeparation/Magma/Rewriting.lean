module

public import Mettapedia.UniversalAlgebra.FiniteSeparation.Magma.Basics
public import Mathlib.Logic.Relation

/-!
# Rewriting of magma terms

`MRew R` is one step of rewriting with a list `R` of rules, in any context and under any
substitution. The file defines normal forms, termination, confluence and convergence.

* `convergent_derives_iff_same_nf`: for a terminating and confluent system, two terms are derivably
  equal exactly if they have the same normal form.
* `ExactPresentation E R`: the rules `R` and the laws `E` derive the same equations. Then they have
  the same models (`exactPresentation_iff_same_models`) and the same finitely separated pairs
  (`exactPresentation_finSep_iff`).
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.UniversalAlgebra.FiniteSeparation.Magma.Rewriting

open Relation

/-! ## 1. Rewriting, termination, confluence and normal forms -/

/-- One-step term rewrite under a finite list of oriented magma rules `R`. -/
inductive MRew (R : List (MagmaTerm × MagmaTerm)) : MagmaTerm → MagmaTerm → Prop
  | root {r : MagmaTerm × MagmaTerm} : r ∈ R → ∀ σ : ℕ → MagmaTerm, MRew R (r.1.subst σ) (r.2.subst σ)
  | apL {a a' b : MagmaTerm} : MRew R a a' → MRew R (.ap a b) (.ap a' b)
  | apR {a b b' : MagmaTerm} : MRew R b b' → MRew R (.ap a b) (.ap a b')

abbrev MRewStar (R : List (MagmaTerm × MagmaTerm)) : MagmaTerm → MagmaTerm → Prop := ReflTransGen (MRew R)

def IsNF (R : List (MagmaTerm × MagmaTerm)) (t : MagmaTerm) : Prop := ∀ t', ¬ MRew R t t'

def Terminating (R : List (MagmaTerm × MagmaTerm)) : Prop := WellFounded (fun b a => MRew R a b)

def Confluent (R : List (MagmaTerm × MagmaTerm)) : Prop :=
  ∀ a b c, MRewStar R a b → MRewStar R a c → ∃ d, MRewStar R b d ∧ MRewStar R c d

structure IsConvergent (R : List (MagmaTerm × MagmaTerm)) : Prop where
  term : Terminating R
  conf : Confluent R

theorem mrew_implies_derives {R : List (MagmaTerm × MagmaTerm)} {s t : MagmaTerm} (h : MRew R s t) : Derives R s t := by
  induction h with
  | root hr σ => exact Derives.ax hr σ
  | apL _ ih => exact Derives.cong ih (Derives.refl _)
  | apR _ ih => exact Derives.cong (Derives.refl _) ih

theorem mrewStar_implies_derives {R : List (MagmaTerm × MagmaTerm)} {s t : MagmaTerm} (h : MRewStar R s t) : Derives R s t := by
  induction h with
  | refl => exact Derives.refl _
  | tail _ hstep ih => exact Derives.trans ih (mrew_implies_derives hstep)

theorem mrewStar_apL {R : List (MagmaTerm × MagmaTerm)} {a a' b : MagmaTerm} (h : MRewStar R a a') :
    MRewStar R (.ap a b) (.ap a' b) := by
  induction h with
  | refl => exact ReflTransGen.refl
  | tail _ hstep ih => exact ReflTransGen.tail ih (MRew.apL hstep)

theorem mrewStar_apR {R : List (MagmaTerm × MagmaTerm)} {a b b' : MagmaTerm} (h : MRewStar R b b') :
    MRewStar R (.ap a b) (.ap a b') := by
  induction h with
  | refl => exact ReflTransGen.refl
  | tail _ hstep ih => exact ReflTransGen.tail ih (MRew.apR hstep)

theorem isNF_mrewStar_eq {R : List (MagmaTerm × MagmaTerm)} {s t : MagmaTerm} (hnf : IsNF R s) (h : MRewStar R s t) :
    s = t := by
  cases h using ReflTransGen.head_induction_on with
  | refl => rfl
  | head hstep _ _ => exact absurd hstep (hnf _)

theorem exists_nf_of_terminating {R : List (MagmaTerm × MagmaTerm)} (hterm : Terminating R) (s : MagmaTerm) :
    ∃ ns, MRewStar R s ns ∧ IsNF R ns := by
  induction s using hterm.induction with
  | h s ih =>
      by_cases hred : ∃ s', MRew R s s'
      · obtain ⟨s', hs'⟩ := hred
        obtain ⟨ns, hstar, hnf⟩ := ih s' hs'
        exact ⟨ns, ReflTransGen.head hs' hstar, hnf⟩
      · push Not at hred
        exact ⟨s, ReflTransGen.refl, hred⟩

theorem derives_joinable_of_confluent {R : List (MagmaTerm × MagmaTerm)} (hconf : Confluent R)
    {s t : MagmaTerm} (h : Derives R s t) : ∃ u, MRewStar R s u ∧ MRewStar R t u := by
  induction h with
  | ax hr σ => exact ⟨_, ReflTransGen.single (MRew.root hr σ), ReflTransGen.refl⟩
  | refl t => exact ⟨t, ReflTransGen.refl, ReflTransGen.refl⟩
  | symm _ ih => obtain ⟨u, h1, h2⟩ := ih; exact ⟨u, h2, h1⟩
  | trans _ _ ih1 ih2 =>
      obtain ⟨u1, h1s, h1m⟩ := ih1
      obtain ⟨u2, h2m, h2t⟩ := ih2
      obtain ⟨d, hd1, hd2⟩ := hconf _ u1 u2 h1m h2m
      exact ⟨d, ReflTransGen.trans h1s hd1, ReflTransGen.trans h2t hd2⟩
  | cong _ _ ih1 ih2 =>
      obtain ⟨u1, ha1, ha2⟩ := ih1
      obtain ⟨u2, hb1, hb2⟩ := ih2
      exact ⟨.ap u1 u2,
        ReflTransGen.trans (mrewStar_apL ha1) (mrewStar_apR hb1),
        ReflTransGen.trans (mrewStar_apL ha2) (mrewStar_apR hb2)⟩

/-- Under any convergent TRS `R`, derivability coincides with equality of normal forms. -/
theorem convergent_derives_iff_same_nf {R : List (MagmaTerm × MagmaTerm)} (hconv : IsConvergent R)
    {s t ns nt : MagmaTerm} (hs : MRewStar R s ns) (hns : IsNF R ns)
    (ht : MRewStar R t nt) (hnt : IsNF R nt) :
    Derives R s t ↔ ns = nt := by
  constructor
  · intro hder
    obtain ⟨u, hsu, htu⟩ := derives_joinable_of_confluent hconv.conf hder
    obtain ⟨d1, hnsd1, hud1⟩ := hconv.conf s ns u hs hsu
    obtain ⟨d2, hntd2, hud2⟩ := hconv.conf t nt u ht htu
    have hns_eq : ns = d1 := isNF_mrewStar_eq hns hnsd1
    have hnt_eq : nt = d2 := isNF_mrewStar_eq hnt hntd2
    subst hns_eq; subst hnt_eq
    obtain ⟨w, hdw1, hdw2⟩ := hconv.conf u ns nt hud1 hud2
    exact (isNF_mrewStar_eq hns hdw1).trans (isNF_mrewStar_eq hnt hdw2).symm
  · rintro rfl
    exact Derives.trans (mrewStar_implies_derives hs) (Derives.symm (mrewStar_implies_derives ht))

/-! ## 2. Exact presentations -/

/-- `R` is an exact presentation of the free `E`-algebra iff `E` and `R` generate the same
equational congruence. -/
def ExactPresentation (E R : List (MagmaTerm × MagmaTerm)) : Prop :=
  ∀ s t : MagmaTerm, Derives E s t ↔ Derives R s t

theorem exactPresentation_iff_same_models (E R : List (MagmaTerm × MagmaTerm)) :
    ExactPresentation E R ↔ ∀ (M : Type) (op : M → M → M), MModels op E ↔ MModels op R := by
  constructor
  · intro hex M op
    constructor
    · intro hE r hr γ
      have hderR : Derives R r.1 r.2 := by
        simpa [subst_var] using Derives.ax (E := R) hr MagmaTerm.var
      exact sound ((hex r.1 r.2).mpr hderR) op hE γ
    · intro hR r hr γ
      have hderE : Derives E r.1 r.2 := by
        simpa [subst_var] using Derives.ax (E := E) hr MagmaTerm.var
      exact sound ((hex r.1 r.2).mp hderE) op hR γ
  · intro hmod s t
    rw [derives_iff_valid, derives_iff_valid]
    constructor
    · intro h M op hR γ; exact h M op ((hmod M op).mpr hR) γ
    · intro h M op hE γ; exact h M op ((hmod M op).mp hE) γ

/-- Exact presentations of the same theory have the same finitely separated pairs. -/
theorem exactPresentation_finSep_iff {E R : List (MagmaTerm × MagmaTerm)} (hex : ExactPresentation E R)
    (s t : MagmaTerm) : FinSepM E s t ↔ FinSepM R s t := by
  have hmod := (exactPresentation_iff_same_models E R).mp hex
  constructor
  · rintro ⟨M, hfin, op, hE, γ, hne⟩
    exact ⟨M, hfin, op, (hmod M op).mp hE, γ, hne⟩
  · rintro ⟨M, hfin, op, hR, γ, hne⟩
    exact ⟨M, hfin, op, (hmod M op).mpr hR, γ, hne⟩

/-- Under an exact convergent presentation `R` of `E`, distinct `R`-normal forms certify `¬ Derives E s t`. -/
theorem exactPresentation_distinct_nf_not_derives {E R : List (MagmaTerm × MagmaTerm)}
    (hex : ExactPresentation E R) (hconv : IsConvergent R)
    {s t ns nt : MagmaTerm} (hs : MRewStar R s ns) (hns : IsNF R ns)
    (ht : MRewStar R t nt) (hnt : IsNF R nt) (hne : ns ≠ nt) :
    ¬ Derives E s t := fun hder =>
  hne ((convergent_derives_iff_same_nf hconv hs hns ht hnt).mp ((hex s t).mp hder))

end Mettapedia.UniversalAlgebra.FiniteSeparation.Magma.Rewriting
