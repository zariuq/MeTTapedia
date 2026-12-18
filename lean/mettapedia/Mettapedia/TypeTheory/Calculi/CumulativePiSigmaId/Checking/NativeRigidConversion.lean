module

public import Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Checking.NativeRelatorConversionChecking
public import Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.Conversion.NativeRelatorConversionDevelopmentComplete
public import Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.StructuralConversionSearchCertification
public import Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.StructuralConversionSearchProjection

/-!
# Checked positive and negative conversion observations

A checked reduction to a term whose parallel developments are all
stationary supplies more than a positive path: two different such
targets certify nonconversion by joinability. A small syntax recognizer
is sufficient, not complete. A failed search is never a negative answer.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.NativeRigidConversion

open Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId Presentation
open NativeIndexedFamilies NativeRelatorConversionCompletion NativeRelatorConversionParallel

variable {m : ℕ}

def rigid : {n : ℕ} → Tower.Tm n → Bool
  | _, .var _ | _, .fst (.var _) | _, .snd (.var _) => true
  | _, .pair x y => rigid x && rigid y
  | _, .app (.var _) x | _, .lam x | _, .refl x => rigid x
  | _, _ => false

theorem stationary {x y : Tower.Tm m} (ok : rigid x = true) (step : Par x y) : y = x := by
  induction x with
  | var => cases step; rfl
  | fst p _ | snd p _ =>
    cases p <;> try contradiction
    cases step with
    | _ v => cases v; rfl
  | pair a b ha hb =>
    have both := Bool.and_eq_true_iff.mp ok
    cases step with
    | pair l r => rw [ha both.1 l,hb both.2 r]
  | app f a _ ih =>
    cases f <;> try contradiction
    cases step with
    | app v w => cases v; rw [ih ok w]
  | lam _ ih | refl _ ih =>
    cases step with
    | _ s => rw [ih ok s]
  | _ => contradiction

theorem fixed {x y : Tower.Tm m} (ok : rigid x = true) (steps : ParStar x y) : y = x := by
  induction steps with
  | refl => rfl
  | tail _ step ih => subst ih; exact stationary ok step

theorem conversion_iff {x y : Tower.Tm m} (a : rigid x = true) (b : rigid y = true) :
    AuthoredConv x y ↔ x = y := by
  constructor
  · intro conv
    obtain ⟨_,l,r⟩ := conversion_join conv
    exact (fixed a l).symm.trans (fixed b r)
  · rintro rfl
    exact .refl _

theorem exact_at {x y u v : Tower.Tm m} (left : AuthoredConv x u) (right : AuthoredConv y v)
    (a : rigid u = true) (b : rigid v = true) : AuthoredConv x y ↔ u = v := by
  rw [← conversion_iff a b]
  exact ⟨fun h => coherent_transport h left right,
    fun h => coherent_transport h (.symm _ _ left) (.symm _ _ right)⟩

/-- A root proposer may be supplied by a service. Structural beta
    and projection steps do not need any root oracle. -/
abbrev Roots := {n : ℕ} → Tower.Tm n → Option (NativeRelatorRootConversionCode.Code n)

variable (propose : Roots)

/-- Propose one bounded path. A checked path need not have reached
    a stationary endpoint; in that case do not release a result. -/
def replay (fuel : ℕ) (x : Tower.Tm m) : Option (Tower.Tm m) :=
  match StructuralConversionSearch.normalize NativeRelatorRootConversionCode.rootDecoder
      propose (headEq := Tower.HeadEq) fuel x with
  | none => none
  | some c => if rigid c.term then some c.term else none

/-- The term-only search need not allocate the certificate tree. -/
def attempt (fuel : ℕ) (x : Tower.Tm m) : Option (Tower.Tm m) :=
  let y := StructuralConversionSearch.termProjection NativeRelatorRootConversionCode.decode
    propose fuel x
  if rigid y then some y else none

theorem replay_eq (fuel : ℕ) (x : Tower.Tm m) :
    replay propose fuel x = attempt propose fuel x := by
  unfold replay
  erw [StructuralConversionSearch.normalize_eq_some_produce Tower.HeadEq
    NativeRelatorRootConversionCode.rootDecoder propose fuel x]
  dsimp only [attempt]
  erw [StructuralConversionSearch.produce_term NativeRelatorRootConversionCode.decode propose fuel x]

theorem attempt_sound {fuel : ℕ} {x y : Tower.Tm m} (h : attempt propose fuel x = some y) :
    AuthoredConv x y ∧ rigid y = true := by
  rw [← replay_eq] at h
  unfold replay at h
  split at h
  · contradiction
  rename_i c e
  split at h
  · cases h
    exact ⟨StructuralConversionSearch.normalize_sound (headEq := Tower.HeadEq)
      NativeRelatorRootConversionCode.rootDecoder propose fuel x c e,by assumption⟩
  contradiction

/-- Issue successively larger search requests, retaining the first
    certificate that passes both gates. The index is the maximum
    request size, not the total work spent on earlier attempts. -/
def discover : ℕ → Tower.Tm m → Option (Tower.Tm m)
  | 0, x => attempt propose 0 x
  | k+1, x =>
    match discover k x with
    | some y => some y
    | none => attempt propose (k+1) x

theorem sound {fuel : ℕ} {x y : Tower.Tm m} (h : discover propose fuel x = some y) :
    AuthoredConv x y ∧ rigid y = true := by
  induction fuel with
  | zero => exact attempt_sound propose h
  | succ k ih =>
    rw [discover] at h
    split at h
    · rename_i e; rw [← h] at ih; exact ih e
    exact attempt_sound propose h

theorem monotone {a b : ℕ} {x y : Tower.Tm m} (le : a ≤ b)
    (h : discover propose a x = some y) : discover propose b x = some y := by
  induction le with
  | refl => exact h
  | step _ ih => rw [discover,ih]

theorem exact_result {a b : ℕ} {x y u v : Tower.Tm m}
    (l : discover propose a x = some u) (r : discover propose b y = some v) :
    AuthoredConv x y ↔ u = v :=
  exact_at (sound propose l).1 (sound propose r).1 (sound propose l).2 (sound propose r).2

/-- Search only the structural beta and projection rules. Successful
    comparisons still concern the full native relation. -/
def structural : Roots := fun {_} _ => none

theorem attempt_none {fuel : ℕ} {x : Tower.Tm m}
    (unresolved : rigid (StructuralConversionSearch.produce NativeRelatorRootConversionCode.decode
      propose fuel x).term = false) : attempt propose fuel x = none := by
  rw [StructuralConversionSearch.produce_term] at unresolved
  simp only [attempt,unresolved]
  rfl

/-- An application headed by a declaration, not a local variable. -/
inductive Declared : {n : ℕ} → Tower.Tm n → Prop where
  | head {n : ℕ} (d : DeclName) : Declared (.const d : Tower.Tm n)
  | app {n : ℕ} {f a : Tower.Tm n} : Declared f → Declared (.app f a)

theorem Declared.outside {x : Tower.Tm m} (decl : Declared x) : rigid x = false := by
  cases decl with
  | head => rfl
  | app tag => cases tag <;> rfl

private theorem finish_declared (fuel : ℕ) {f x : Tower.Tm m} (decl : Declared f)
    (code : NativeRelatorConversionChecking.Code m) :
    Declared (StructuralConversionSearch.finish NativeRelatorRootConversionCode.decode
      structural fuel ⟨.app f x,code⟩).term := by
  cases fuel with
  | zero => exact .app decl
  | succ k =>
    cases decl with
    | head d => exact .app (.head d)
    | app h => exact .app (.app h)

theorem Declared.survives {x : Tower.Tm m} (decl : Declared x) (fuel : ℕ) :
    Declared (StructuralConversionSearch.produce NativeRelatorRootConversionCode.decode
      structural fuel x).term := by
  induction decl generalizing fuel with
  | head d =>
    match fuel with
    | 0 | 1 | _+2 => exact .head d
  | app h ih =>
    cases fuel with
    | zero => exact .app h
    | succ k =>
      rw [StructuralConversionSearch.produce]
      exact finish_declared k (ih k) _

theorem Declared.no_budget {x : Tower.Tm m} (decl : Declared x) (n : ℕ) :
    discover structural n x = none := by
  have stuck (k : ℕ) : attempt structural k x = none :=
    attempt_none _ (decl.survives k).outside
  induction n with
  | zero => exact stuck _
  | succ k ih => rw [discover,ih]; exact stuck _

namespace Controls

def first : Tower.Tm 2 := .fst (.pair (.var 1) (.var 0))

theorem enough :
    discover structural 1 first = none ∧
    discover structural 2 first = some (.var 1) ∧
    discover structural 2 (.var 0 : Tower.Tm 2) = some (.var 0) := by
  decide

theorem distinction : ¬ AuthoredConv first (.var 0) := by
  rw [exact_result structural enough.2.1 enough.2.2]
  decide

/-- A nonstructural root cannot simply be declared unequal when
    the selected search does not reduce it. -/
theorem incomplete (n : ℕ) :
    discover structural n NativeRelatorConversionCompletion.Examples.mixedNil = none ∧
    AuthoredConv NativeRelatorConversionCompletion.Examples.mixedNil (.var 1) :=
  ⟨Declared.no_budget (.app (.app (.app (.app (.app (.head _)))))) n,
    NativeRelatorConversionCompletion.Examples.mixed_nil_convertible⟩

/-- A proposer need not be trusted. A five-argument application supplies
    the proposed parameters. The independent decoder checks the head, the
    scrutinee and all repeated arguments before a reduction is accepted. -/
def nilCase : Roots
  | _, .app (.app (.app (.app (.app _ a) p) z) s) _ => some (.indexed (.nil a p z s))
  | _, _ => none

theorem revised :
    attempt nilCase 5 NativeRelatorConversionCompletion.Examples.mixedNil = some (.var 1) := by
  have step : StructuralConversionSearch.stepTarget NativeRelatorRootConversionCode.decode
      nilCase Intrinsic.nilIotaLeft = some (.var 1) := by
    change (if Intrinsic.nilIotaLeft = Intrinsic.nilIotaLeft then some (Tm.var 1 : Tower.Tm 4)
      else none) = _
    simp
  have reached : StructuralConversionSearch.termProjection NativeRelatorRootConversionCode.decode
      nilCase 5 NativeRelatorConversionCompletion.Examples.mixedNil = .var 1 := by
    change StructuralConversionSearch.finishProjection NativeRelatorRootConversionCode.decode
      nilCase 4 Intrinsic.nilIotaLeft = _
    rw [StructuralConversionSearch.finishProjection,step]
    rfl
  simp only [attempt,reached]
  rfl

end Controls

end Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId.NativeRigidConversion
