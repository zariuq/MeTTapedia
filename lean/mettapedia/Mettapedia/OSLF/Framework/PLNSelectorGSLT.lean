module

public import Mathlib.Logic.Relation
public import Mettapedia.OSLF.Framework.GSLTTypeSynthesis
public import Mettapedia.PLN.InferenceControl.PremiseSelection.ExternalBayesianity

/-!
# PLN Selector Rules as a GSLT/OSLF Rewrite System

This module packages the core PLN selector rules we use in premise selection as an
explicit one-step rewrite relation, then instantiates that relation as an OSLF
`RewriteSystem`.

The encoded rules are:

1. Two-expert external-Bayesian commutation:
   `update (fuse p q) l  ↦  fuse (update p l) (update q l)`
2. Finite-family commutation:
   `update (fuseFamily xs) l  ↦  fuseFamily (map (update · l) xs)`
3. Normalization strength projection:
   `normalize t e  ↦  e` in strength semantics (for finite nonzero `t`)

We then prove:

- each rewrite step preserves `toStrength` pointwise,
- reflexive-transitive closure also preserves `toStrength`,
- and the relation is directly consumable by OSLF via `RewriteSystem`/`OSLFTypeSystem`.
-/

@[expose] public section

namespace Mettapedia.OSLF.Framework.PLNSelectorGSLT

open scoped ENNReal
open Mettapedia.PLN.InferenceControl.PremiseSelection
open Mettapedia.PLN.Evidence
open Mettapedia.OSLF.Framework.GSLTTypeSynthesis

universe u v

/-- Single-process sort for selector-expression rewriting. -/
inductive PLNSelectorSort where
  | Proc
deriving DecidableEq

/-- Core selector-expression language for PLN rule rewrites. -/
inductive PLNSelectorExpr (Goal : Type u) (Fact : Type v) where
  | atom : Scorer Goal Fact → PLNSelectorExpr Goal Fact
  | fuse : PLNSelectorExpr Goal Fact → PLNSelectorExpr Goal Fact → PLNSelectorExpr Goal Fact
  | update : PLNSelectorExpr Goal Fact → PLNSelectorExpr Goal Fact → PLNSelectorExpr Goal Fact
  | normalize : ℝ≥0∞ → PLNSelectorExpr Goal Fact → PLNSelectorExpr Goal Fact
  | fuseFamily : List (PLNSelectorExpr Goal Fact) → PLNSelectorExpr Goal Fact
deriving Inhabited

namespace PLNSelectorExpr

variable {Goal : Type u} {Fact : Type v}

mutual

  /-- Denotation into concrete premise scorers. -/
  noncomputable def eval : PLNSelectorExpr Goal Fact → Scorer Goal Fact
    | .atom s => s
    | .fuse a b =>
        Mettapedia.PLN.InferenceControl.PremiseSelection.fuse (eval a) (eval b)
    | .update p l =>
        Mettapedia.PLN.InferenceControl.PremiseSelection.update (eval p) (eval l)
    | .normalize t e => normalizeScorer t (eval e)
    | .fuseFamily xs => evalFamily xs

  /-- Denotation of a finite family as left-associated `fuse` over `zeroScorer`. -/
  noncomputable def evalFamily : List (PLNSelectorExpr Goal Fact) → Scorer Goal Fact
    | [] => zeroScorer
    | x :: xs =>
        Mettapedia.PLN.InferenceControl.PremiseSelection.fuse (eval x) (evalFamily xs)

end

/-- Strength semantics used for rewrite soundness. -/
noncomputable def strengthAt (e : PLNSelectorExpr Goal Fact) (g : Goal) (f : Fact) : ℝ≥0∞ :=
  BinaryEvidence.toStrength ((eval e).score g f)

@[simp] theorem eval_update (p l : PLNSelectorExpr Goal Fact) :
    eval (.update p l) =
      Mettapedia.PLN.InferenceControl.PremiseSelection.update (eval p) (eval l) := by
  rfl

@[simp] theorem eval_fuse (a b : PLNSelectorExpr Goal Fact) :
    eval (.fuse a b) =
      Mettapedia.PLN.InferenceControl.PremiseSelection.fuse (eval a) (eval b) := by
  rfl

@[simp] theorem eval_normalize (t : ℝ≥0∞) (e : PLNSelectorExpr Goal Fact) :
    eval (.normalize t e) = normalizeScorer t (eval e) := by rfl

@[simp] theorem eval_fuseFamily (xs : List (PLNSelectorExpr Goal Fact)) :
    eval (.fuseFamily xs) = evalFamily xs := by rfl

@[simp] theorem evalFamily_nil :
    evalFamily ([] : List (PLNSelectorExpr Goal Fact)) = zeroScorer := by
  rfl

@[simp] theorem evalFamily_cons (x : PLNSelectorExpr Goal Fact) (xs : List (PLNSelectorExpr Goal Fact)) :
    evalFamily (x :: xs) =
      Mettapedia.PLN.InferenceControl.PremiseSelection.fuse (eval x) (evalFamily xs) := by
  rfl

/-- Updating a fused family equals fusing updates (list form). -/
theorem evalFamily_map_update
    (xs : List (PLNSelectorExpr Goal Fact)) (l : PLNSelectorExpr Goal Fact) :
    evalFamily (xs.map (fun e => PLNSelectorExpr.update e l)) =
      Mettapedia.PLN.InferenceControl.PremiseSelection.update (evalFamily xs) (eval l) := by
  induction xs with
  | nil =>
      apply Scorer.ext
      intro g f
      apply BinaryEvidence.ext'
      · simp [evalFamily, Mettapedia.PLN.InferenceControl.PremiseSelection.update,
          zeroScorer, BinaryEvidence.tensor_def, BinaryEvidence.zero]
      · simp [evalFamily, Mettapedia.PLN.InferenceControl.PremiseSelection.update,
          zeroScorer, BinaryEvidence.tensor_def, BinaryEvidence.zero]
  | cons x xs ih =>
      calc
        evalFamily ((x :: xs).map (fun e => PLNSelectorExpr.update e l))
            =
            Mettapedia.PLN.InferenceControl.PremiseSelection.fuse
              (Mettapedia.PLN.InferenceControl.PremiseSelection.update (eval x) (eval l))
              (Mettapedia.PLN.InferenceControl.PremiseSelection.update (evalFamily xs) (eval l)) := by
                simp [ih]
        _ =
            Mettapedia.PLN.InferenceControl.PremiseSelection.update
              (Mettapedia.PLN.InferenceControl.PremiseSelection.fuse (eval x) (evalFamily xs))
              (eval l) := by
              simpa using
                (externalBayesianity_hplus_tensor
                  (s₁ := eval x) (s₂ := evalFamily xs) (likelihood := eval l))
        _ =
            Mettapedia.PLN.InferenceControl.PremiseSelection.update (evalFamily (x :: xs)) (eval l) := by
              simp [evalFamily]

/-- Fold-level external Bayesianity: updating a fused family is equivalent to
fusing the per-expert updates. -/
theorem externalBayesianity_evalFamily
    (xs : List (PLNSelectorExpr Goal Fact)) (l : PLNSelectorExpr Goal Fact) :
    Mettapedia.PLN.InferenceControl.PremiseSelection.update (evalFamily xs) (eval l) =
      evalFamily (xs.map (fun e => PLNSelectorExpr.update e l)) := by
  simpa using (evalFamily_map_update (xs := xs) (l := l)).symm

/-- One-step rewrite relation for the selector-rule DSL. -/
inductive Reduces : PLNSelectorExpr Goal Fact → PLNSelectorExpr Goal Fact → Prop where
  /-- Two-expert external-Bayesianity rewrite. -/
  | extBayes2 (p q l : PLNSelectorExpr Goal Fact) :
      Reduces (.update (.fuse p q) l) (.fuse (.update p l) (.update q l))
  /-- Finite-family external-Bayesianity rewrite. -/
  | extBayesFamily (xs : List (PLNSelectorExpr Goal Fact)) (l : PLNSelectorExpr Goal Fact) :
      Reduces (.update (.fuseFamily xs) l)
        (.fuseFamily (xs.map (fun e => PLNSelectorExpr.update e l)))
  /-- Normalization rewrite in strength semantics (finite nonzero total). -/
  | normalizeStrength (t : ℝ≥0∞) (ht : t ≠ 0) (htop : t ≠ ⊤) (e : PLNSelectorExpr Goal Fact) :
      Reduces (.normalize t e) e

/-- Every one-step rewrite preserves the pointwise strength denotation. -/
theorem reduces_sound_strength {e e' : PLNSelectorExpr Goal Fact}
    (h : Reduces e e') :
    ∀ g f, strengthAt e g f = strengthAt e' g f := by
  intro g f
  cases h with
  | extBayes2 p q l =>
      have hEq :
          eval (.update (.fuse p q) l) =
            eval (.fuse (.update p l) (.update q l)) := by
        simpa [eval] using
          (externalBayesianity_hplus_tensor
            (s₁ := eval p) (s₂ := eval q) (likelihood := eval l)).symm
      simpa [strengthAt] using congrArg (fun s : Scorer Goal Fact => BinaryEvidence.toStrength (s.score g f)) hEq
  | extBayesFamily xs l =>
      have hEq :
          eval (.update (.fuseFamily xs) l) =
            eval (.fuseFamily (xs.map (fun e => PLNSelectorExpr.update e l))) := by
        simpa [eval] using (evalFamily_map_update (xs := xs) (l := l)).symm
      simpa [strengthAt] using congrArg (fun s : Scorer Goal Fact => BinaryEvidence.toStrength (s.score g f)) hEq
  | normalizeStrength t ht htop =>
      simpa [strengthAt, eval] using
        (normalizeScorer_toStrength
          (t := t) (s := eval e') (g := g) (f := f) ht htop)

/-- Strength soundness lifts to reflexive-transitive closure of rewrites. -/
theorem rtc_reduces_sound_strength {e e' : PLNSelectorExpr Goal Fact}
    (h : Relation.ReflTransGen Reduces e e') :
    ∀ g f, strengthAt e g f = strengthAt e' g f := by
  induction h with
  | refl =>
      intro g f
      rfl
  | tail htail hstep ih =>
      intro g f
      exact (ih g f).trans (reduces_sound_strength hstep g f)

/-- Predicate family over pointwise strengths, used for rewrite invariants. -/
def StrengthInvariant (P : Goal → Fact → ℝ≥0∞ → Prop)
    (e : PLNSelectorExpr Goal Fact) : Prop :=
  ∀ g f, P g f (strengthAt e g f)

/-- Any pointwise strength invariant is preserved along multi-step rewrites. -/
theorem rtc_reduces_preserves_strengthInvariant
    {e e' : PLNSelectorExpr Goal Fact}
    (h : Relation.ReflTransGen Reduces e e')
    (P : Goal → Fact → ℝ≥0∞ → Prop) :
    StrengthInvariant P e ↔ StrengthInvariant P e' := by
  constructor
  · intro hInv g f
    have hEq : strengthAt e g f = strengthAt e' g f := rtc_reduces_sound_strength (h := h) g f
    simpa [StrengthInvariant] using hEq ▸ hInv g f
  · intro hInv g f
    have hEq : strengthAt e g f = strengthAt e' g f := rtc_reduces_sound_strength (h := h) g f
    have hEq' : strengthAt e' g f = strengthAt e g f := hEq.symm
    simpa [StrengthInvariant] using hEq' ▸ hInv g f

/-- Modal-style corollary: every one-step predecessor of a reachable target has
the same pointwise strength as the source of the reachability chain. -/
theorem rtc_reduces_box_strengthEq_source
    {e e' : PLNSelectorExpr Goal Fact}
    (hpath : Relation.ReflTransGen Reduces e e') :
    ∀ g f q, Reduces q e' → strengthAt q g f = strengthAt e g f := by
  intro g f q hstep
  have hq : strengthAt q g f = strengthAt e' g f := reduces_sound_strength (h := hstep) g f
  have hpathEq : strengthAt e g f = strengthAt e' g f := rtc_reduces_sound_strength (h := hpath) g f
  exact hq.trans hpathEq.symm

end PLNSelectorExpr

open PLNSelectorExpr

variable (Goal : Type u) (Fact : Type v)

/-- The selector rewrite calculus as a GSLT with equality as its explicit
equation theory. -/
def plnSelectorGSLT : Mettapedia.GSLT.GSLT :=
  equalityGSLT (PLNSelectorExpr Goal Fact) PLNSelectorExpr.Reduces

/-- Sort-indexed view of the selector GSLT used by its native types. -/
def plnSelectorRewriteSystem : RewriteSystem :=
  sortedGSLTRewriteSystem
    (plnSelectorGSLT (Goal := Goal) (Fact := Fact)) PLNSelectorSort .Proc

/-- OSLF type-system instance induced solely by the canonical GSLT synthesis. -/
def plnSelectorOSLF :
    OSLFTypeSystem (plnSelectorRewriteSystem (Goal := Goal) (Fact := Fact)) :=
  sortedGSLTOSLF
    (plnSelectorGSLT (Goal := Goal) (Fact := Fact)) PLNSelectorSort .Proc

/-- Admit a selector observation through the common modulo-equations
boundary. Equality equations make this extensionally the original predicate. -/
def plnSelectorPredicate (predicate : PLNSelectorExpr Goal Fact → Prop) :
    EquationPredicate (plnSelectorGSLT (Goal := Goal) (Fact := Fact)) :=
  saturatePredicate (plnSelectorGSLT (Goal := Goal) (Fact := Fact)) predicate

@[simp]
theorem plnSelectorPredicate_apply
    (predicate : PLNSelectorExpr Goal Fact → Prop)
    (term : PLNSelectorExpr Goal Fact) :
    plnSelectorPredicate (Goal := Goal) (Fact := Fact) predicate term ↔
      predicate term :=
  saturatePredicate_apply_iff_of_equiv_iff_eq
    (plnSelectorGSLT (Goal := Goal) (Fact := Fact))
    (equalityGSLT_equiv _ _) predicate term

/-- OSLF diamond sees the two-expert external-Bayesian rewrite edge. -/
theorem oslf_diamond_extBayes2
    (p q l : PLNSelectorExpr Goal Fact) :
    (plnSelectorOSLF (Goal := Goal) (Fact := Fact)).satisfies
      (.update (.fuse p q) l)
      ((plnSelectorOSLF (Goal := Goal) (Fact := Fact)).diamond
        (plnSelectorPredicate (Goal := Goal) (Fact := Fact)
          (fun e => e = .fuse (.update p l) (.update q l)))) := by
  apply ((plnSelectorOSLF (Goal := Goal) (Fact := Fact)).diamond_spec _ _).2
  refine ⟨.fuse (.update p l) (.update q l),
    PLNSelectorExpr.Reduces.extBayes2 p q l, ?_⟩
  change plnSelectorPredicate (Goal := Goal) (Fact := Fact)
    (fun e => e = .fuse (.update p l) (.update q l))
    (.fuse (.update p l) (.update q l))
  exact (plnSelectorPredicate_apply (Goal := Goal) (Fact := Fact) _ _).2 rfl

/-- OSLF diamond sees finite-family external-Bayesian rewrite edges. -/
theorem oslf_diamond_extBayesFamily
    (xs : List (PLNSelectorExpr Goal Fact)) (l : PLNSelectorExpr Goal Fact) :
    (plnSelectorOSLF (Goal := Goal) (Fact := Fact)).satisfies
      (.update (.fuseFamily xs) l)
      ((plnSelectorOSLF (Goal := Goal) (Fact := Fact)).diamond
        (plnSelectorPredicate (Goal := Goal) (Fact := Fact)
          (fun e => e =
            .fuseFamily (xs.map (fun x => PLNSelectorExpr.update x l))))) := by
  apply ((plnSelectorOSLF (Goal := Goal) (Fact := Fact)).diamond_spec _ _).2
  refine ⟨.fuseFamily (xs.map (fun x => PLNSelectorExpr.update x l)),
    PLNSelectorExpr.Reduces.extBayesFamily xs l, ?_⟩
  change plnSelectorPredicate (Goal := Goal) (Fact := Fact)
    (fun e => e =
      .fuseFamily (xs.map (fun x => PLNSelectorExpr.update x l)))
    (.fuseFamily (xs.map (fun x => PLNSelectorExpr.update x l)))
  exact (plnSelectorPredicate_apply (Goal := Goal) (Fact := Fact) _ _).2 rfl

/-- OSLF-diamond corollary for staged-family round-trip coherence:
normalizing a regrade→unregrade staged posterior has a one-step successor whose
atom is exactly the externally-Bayesian pooled-updates scorer. -/
theorem oslf_diamond_stagedFamily_roundtrip
    {ι : Type*} [Fintype ι]
    (w : ℝ) (hw : w ≠ 0)
    (t : ι → ℝ≥0∞) (s : ι → Scorer Goal Fact) (likelihood : Scorer Goal Fact)
    (tnorm : ℝ≥0∞) (htnorm : tnorm ≠ 0) (htnormTop : tnorm ≠ ⊤) :
    (plnSelectorOSLF (Goal := Goal) (Fact := Fact)).satisfies
      (.normalize tnorm
        (.atom (regradeScorer w⁻¹ (regradeScorer w (stagedFamilyPosterior t s likelihood)))))
      ((plnSelectorOSLF (Goal := Goal) (Fact := Fact)).diamond
        (plnSelectorPredicate (Goal := Goal) (Fact := Fact) (fun e =>
          e = .atom
            (fuseFamily (fun i =>
              update (normalizeScorer (t i) (s i)) likelihood))))) := by
  apply ((plnSelectorOSLF (Goal := Goal) (Fact := Fact)).diamond_spec _ _).2
  refine ⟨
      .atom (regradeScorer w⁻¹ (regradeScorer w (stagedFamilyPosterior t s likelihood))),
      ?_,
      ?_⟩
  · exact PLNSelectorExpr.Reduces.normalizeStrength tnorm htnorm htnormTop
      (.atom (regradeScorer w⁻¹ (regradeScorer w (stagedFamilyPosterior t s likelihood))))
  · have hRound :
        regradeScorer w⁻¹ (regradeScorer w (stagedFamilyPosterior t s likelihood)) =
          fuseFamily (fun i => update (normalizeScorer (t i) (s i)) likelihood) :=
      stagedFamilyPosterior_regrade_roundtrip_commute
        (w := w) (hw := hw) (t := t) (s := s) (likelihood := likelihood)
    change plnSelectorPredicate (Goal := Goal) (Fact := Fact)
      (fun e => e = .atom
        (fuseFamily (fun i =>
          update (normalizeScorer (t i) (s i)) likelihood)))
      (.atom (regradeScorer w⁻¹
        (regradeScorer w (stagedFamilyPosterior t s likelihood))))
    apply (plnSelectorPredicate_apply (Goal := Goal) (Fact := Fact) _ _).2
    simpa using congrArg PLNSelectorExpr.atom hRound

/-- OSLF-box companion for staged-family round-trip coherence:
every one-step predecessor of the round-trip target has the same pointwise
strength as the normalized staged source term. -/
theorem oslf_box_stagedFamily_roundtrip
    {ι : Type*} [Fintype ι]
    (w : ℝ) (hw : w ≠ 0)
    (t : ι → ℝ≥0∞) (s : ι → Scorer Goal Fact) (likelihood : Scorer Goal Fact)
    (tnorm : ℝ≥0∞) (htnorm : tnorm ≠ 0) (htnormTop : tnorm ≠ ⊤)
    (g : Goal) (f : Fact) :
    (plnSelectorOSLF (Goal := Goal) (Fact := Fact)).satisfies
      (.atom (fuseFamily (fun i => update (normalizeScorer (t i) (s i)) likelihood)))
      ((plnSelectorOSLF (Goal := Goal) (Fact := Fact)).box
        (plnSelectorPredicate (Goal := Goal) (Fact := Fact) (fun q =>
          PLNSelectorExpr.strengthAt q g f =
            PLNSelectorExpr.strengthAt
              (.normalize tnorm
                (.atom (regradeScorer w⁻¹ (regradeScorer w (stagedFamilyPosterior t s likelihood)))))
              g f))) := by
  apply ((plnSelectorOSLF (Goal := Goal) (Fact := Fact)).box_spec _ _).2
  intro q hq
  change plnSelectorPredicate (Goal := Goal) (Fact := Fact)
    (fun candidate =>
      PLNSelectorExpr.strengthAt candidate g f =
        PLNSelectorExpr.strengthAt
          (.normalize tnorm
            (.atom (regradeScorer w⁻¹
              (regradeScorer w (stagedFamilyPosterior t s likelihood)))))
          g f) q
  apply (plnSelectorPredicate_apply (Goal := Goal) (Fact := Fact) _ _).2
  have hqEq :
      PLNSelectorExpr.strengthAt q g f =
        PLNSelectorExpr.strengthAt
          (.atom (fuseFamily (fun i => update (normalizeScorer (t i) (s i)) likelihood))) g f :=
    PLNSelectorExpr.reduces_sound_strength (h := hq) g f
  have hNormEq :
      PLNSelectorExpr.strengthAt
          (.normalize tnorm
            (.atom (regradeScorer w⁻¹ (regradeScorer w (stagedFamilyPosterior t s likelihood))))
          ) g f
        =
      PLNSelectorExpr.strengthAt
          (.atom (regradeScorer w⁻¹ (regradeScorer w (stagedFamilyPosterior t s likelihood)))) g f :=
    PLNSelectorExpr.reduces_sound_strength
      (h := PLNSelectorExpr.Reduces.normalizeStrength tnorm htnorm htnormTop
        (.atom (regradeScorer w⁻¹ (regradeScorer w (stagedFamilyPosterior t s likelihood))))
      ) g f
  have hRound :
      regradeScorer w⁻¹ (regradeScorer w (stagedFamilyPosterior t s likelihood)) =
        fuseFamily (fun i => update (normalizeScorer (t i) (s i)) likelihood) :=
    stagedFamilyPosterior_regrade_roundtrip_commute
      (w := w) (hw := hw) (t := t) (s := s) (likelihood := likelihood)
  have hAtomEq :
      PLNSelectorExpr.strengthAt
          (.atom (regradeScorer w⁻¹ (regradeScorer w (stagedFamilyPosterior t s likelihood)))) g f
        =
      PLNSelectorExpr.strengthAt
          (.atom (fuseFamily (fun i => update (normalizeScorer (t i) (s i)) likelihood))) g f := by
    have hExpr :
        PLNSelectorExpr.atom (regradeScorer w⁻¹ (regradeScorer w (stagedFamilyPosterior t s likelihood))) =
          PLNSelectorExpr.atom (fuseFamily (fun i => update (normalizeScorer (t i) (s i)) likelihood)) := by
      simpa using congrArg PLNSelectorExpr.atom hRound
    simpa [PLNSelectorExpr.strengthAt] using congrArg (fun e => PLNSelectorExpr.strengthAt e g f) hExpr
  calc
    PLNSelectorExpr.strengthAt q g f
        =
      PLNSelectorExpr.strengthAt
        (.atom (fuseFamily (fun i => update (normalizeScorer (t i) (s i)) likelihood))) g f := hqEq
    _ =
      PLNSelectorExpr.strengthAt
        (.atom (regradeScorer w⁻¹ (regradeScorer w (stagedFamilyPosterior t s likelihood)))) g f := hAtomEq.symm
    _ =
      PLNSelectorExpr.strengthAt
        (.normalize tnorm
          (.atom (regradeScorer w⁻¹ (regradeScorer w (stagedFamilyPosterior t s likelihood))))
        ) g f := hNormEq.symm

end Mettapedia.OSLF.Framework.PLNSelectorGSLT
