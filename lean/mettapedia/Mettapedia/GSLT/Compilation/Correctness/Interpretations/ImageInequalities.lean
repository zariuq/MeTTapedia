module

public import Mettapedia.GSLT.Compilation.Correctness.Interpretations.ImageRests
public import Mettapedia.GSLT.Compilation.Correctness.Interpretations.ValuePreservation

/-!
# The images of different terms are told apart

An interpretation carries an inequality if the test that proves it for two
terms succeeds for what their images compute to. This holds for every
interpretation that keeps the values apart, also if the two terms have
unknown rests: the images have unknown rests at the same variables. It holds
for any interpretation if the images have different constructors at one place
that no computation reaches.
-/

@[expose] public section
set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.DependentJudgments.Motion.Display

open Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation
open TypedEquality.StrongNormalization (ReducesStar)
open ConversionCoherence (stepStar_implies_conv)
open ConstantExpansion (Bodies TypedInterpretation)
open FormationSensitive (Judgment)
open TemplateInstances

local notation "expand" => ConstantExpansion.expand

variable {b : Bodies Tower.Head} {T U : Theory} {n m : Nat} {own : DeclName → Prop}

/-- The image of a term has unknown rests at the same variables. -/
theorem rests_sent (keeps : KeepsValues own b T U) (full : keepsArguments b T U) {x t : Term n}
    {Γ : Context n} {A : Term n} (typed : Judgment (rules T.entry) Γ x A) (whole : written T x)
    (steps : ReducesStar Tower.rules (expand b x) t)
    (sent : Sent b T U (applyLaws (laws T) x) (applyLaws (laws U) t)) (i : Fin n) :
    Unknown.occurs true (fun j => decide (j = i)) (applyLaws (laws U) t) =
      Unknown.occurs true (fun j => decide (j = i)) (applyLaws (laws T) x) := by
  refine Bool.eq_iff_iff.mpr ⟨fun used => ?_,Unknown.occurs_sent keeps true sent⟩
  by_contra gone
  have only : filled (needs T.entry) (fun j => !decide (j = i)) [] x :=
    Unknown.filled_among whole fun j inside _ => by
      by_cases here : j = i
      · subst here
        exact absurd (Unknown.occurs_laws keeps.source.2 true inside) gone
      · simp [here]
  have image := filled_laws (suits_of_types keeps.types.2 keeps.target.2)
    (filled_steps steps.steps (keepsArguments.image full keeps.fixed (typed_within typed.typing) only))
  refine absurd used (Bool.eq_false_iff.mp (Unknown.occurs_filled image fun j other => ?_))
  simpa using other

/-- If the test tells two typed terms apart, their images compute to terms that it tells apart.
One of the two terms has own constants only. -/
theorem differ_sent (keeps : KeepsValues own b T U)
    (action : TypedInterpretation (rules T.entry) (rules U.entry) b) (values : hasValues U)
    (full : keepsArguments b T U) {Γ Δ : Context n} {x y A B : Term n}
    (hx : Judgment (rules T.entry) Γ x A) (hy : Judgment (rules T.entry) Δ y B)
    (mine : Within own (applyLaws (laws T) x) ∨ Within own (applyLaws (laws T) y))
    (apart : differ T x y) :
    ∃ t u, ReducesStar Tower.rules (expand b x) t ∧ ReducesStar Tower.rules (expand b y) u ∧
      differ U t u := by
  simp only [differ_eq,Bool.and_eq_true] at apart
  obtain ⟨⟨wx,wy⟩,⟨⟨_,cx⟩,cy⟩,far⟩ := apart
  have value {Γ : Context n} {x A : Term n} (typed : Judgment (rules T.entry) Γ x A)
      (calm : settled (laws T) (applyLaws (laws T) x)) (whole : written T x) :
      ∃ t, ReducesStar Tower.rules (expand b x) t ∧ written U t ∧
        Unknown.SettledImage own b T U (Within own (applyLaws (laws T) x)) (applyLaws (laws T) x)
          (applyLaws (laws U) t) ∧
        ∀ i, Unknown.occurs true (fun j => decide (j = i)) (applyLaws (laws U) t) =
          Unknown.occurs true (fun j => decide (j = i)) (applyLaws (laws T) x) := by
    obtain ⟨t,steps,normal,sent⟩ := image_normal keeps action typed
      (normal_applied keeps.source.2 (normal_settled calm)) whole
    exact ⟨t,steps,filled_steps steps.steps
        (keepsArguments.image full keeps.fixed (typed_within typed.typing) whole),
      ⟨sent,calm,typed_settled keeps.types.2 keeps.target.2
        (OperatorSubstitution.preserves (action.judgment typed) steps.steps).typing normal,id⟩,
      rests_sent keeps full typed whole steps sent⟩
  obtain ⟨t,left,wt,one,same⟩ := value hx cx wx
  obtain ⟨u,right,wu,two,same'⟩ := value hy cy wy
  refine ⟨t,u,left,right,?_⟩
  have rests : Unknown.rests (applyLaws (laws U) t) (applyLaws (laws U) u) =
      Unknown.rests (applyLaws (laws T) x) (applyLaws (laws T) y) :=
    funext fun i => congrArg₂ or (same i) (same' i)
  simp only [differ_eq,Bool.and_eq_true,rests]
  exact ⟨⟨wt,wu⟩,⟨⟨values,one.target⟩,two.target⟩,Unknown.apart_sent keeps values mine one two far⟩

/-- If the images of two terms have different constructors at one place that no computation
reaches, the test tells the images of all their representatives apart. -/
theorem differ_clash (target : hasValues U) (types : typedLaws U) (full : keepsArguments b T U)
    (fixed : FixedHeads b) {p q : Term m}
    (apart : clash (laws U) (pressed b p []) (pressed b q [])) {σ : Assignment m n}
    {Γ Δ Γ' Δ' : Context n} {A B A' B' x y : Term n}
    (hp : Judgment (rules U.entry) Γ (subst σ (expand b p)) A)
    (hq : Judgment (rules U.entry) Δ (subst σ (expand b q)) B)
    (hx : Judgment (rules U.entry) Γ' (expand b x) A')
    (hy : Judgment (rules U.entry) Δ' (expand b y) B')
    (kx : Within (· ∈ declaredNames T.entry) x) (ky : Within (· ∈ declaredNames T.entry) y)
    (wx : written T x) (wy : written T y)
    (left : Related U (expand b x) (subst σ (expand b p)))
    (right : Related U (expand b y) (subst σ (expand b q))) :
    ∃ t u, ReducesStar Tower.rules (expand b x) t ∧ ReducesStar Tower.rules (expand b y) u ∧
      differ U t u := by
  obtain ⟨read,coh⟩ := hasValues.parts target
  have value {p : Term m} {x A A' : Term n} {Γ Γ' : Context n}
      (hp : Judgment (rules U.entry) Γ (subst σ (expand b p)) A)
      (hx : Judgment (rules U.entry) Γ' (expand b x) A')
      (kx : Within (· ∈ declaredNames T.entry) x) (wx : written T x)
      (shown : Related U (expand b x) (subst σ (expand b p))) :
      ∃ t, ReducesStar Tower.rules (expand b x) t ∧ written U t ∧
        settled (laws U) (applyLaws (laws U) t) ∧
        fits (laws U) (pressed b p []) (fun _ _ => True) (applyLaws (laws U) t) := by
    have go : ReducesStar Tower.rules (subst σ (expand b p)) (subst σ (pressed b p [])) :=
      ReducesStar.substitute σ (pressed_steps p [])
    have formed := OperatorSubstitution.preserves hp go.steps
    obtain ⟨w,more,normal,seen,_⟩ := fits_normal (L := laws U) (S := fun _ _ => True)
      (fun _ _ _ _ => trivial) formed
    have whole : ReducesStar Tower.rules _ w := go.trans more
    have calm := typed_settled types coh (OperatorSubstitution.preserves formed more.steps).typing
      normal
    obtain ⟨t,steps,normal',formed'⟩ := typed_reduces hx
    have still := typed_settled types coh formed'.typing normal'
    refine ⟨t,steps,filled_steps steps.steps (keepsArguments.image full fixed kx wx),still,
      fits_same (fun _ _ _ _ _ _ _ => trivial) seen calm still
        (same_of_related read coh calm still ?_)⟩
    exact (Related.trans (.computation (stepStar_implies_conv whole.steps))
      (displays_applyLaws U w)).symm.trans (shown.symm.trans
        (.trans (.computation (stepStar_implies_conv steps.steps)) (displays_applyLaws U t)))
  obtain ⟨t,st,wt,ct,ft⟩ := value hp hx kx wx left
  obtain ⟨u,su,wu,cu,fu⟩ := value hq hy ky wy right
  refine ⟨t,u,st,su,?_⟩
  simp only [differ_eq,Bool.and_eq_true]
  exact ⟨⟨wt,wu⟩,⟨⟨target,ct⟩,cu⟩,
    Unknown.clash_apart read coh apart ft fu ct cu _ (Nat.lt_succ_self _)⟩

end Mettapedia.GSLT.Compilation.Correctness.DependentJudgments.Motion.Display
