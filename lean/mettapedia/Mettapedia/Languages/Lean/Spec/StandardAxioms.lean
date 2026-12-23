module

public import Mettapedia.Languages.Lean.Spec.CheckDecl

/-!
# Exact tests for standard assumptions

A well-typed axiom may still be an additional assumption. The policy tests
both its statement and the constants in the environment in which it was
introduced. This file gives the converse directions of the executable
side conditions in `CheckDecl` and separates the three constructor tests.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.Lean.Spec

open _root_.Lean (Name)
open Lean4Lean

variable {E : Env} {n : Name} {u : Nat} {t : Expr}

namespace Check

theorem foundB_iff {o : Option ConstInfo} {c : ConstInfo} :
    foundB o c = true ↔ o = some c := by
  cases o <;> simp [foundB, ConstInfo.eqB_iff]

theorem eqInstalledB_iff : eqInstalledB E = true ↔ EqInstalled E := by
  refine ⟨eqInstalled_of_B, ?_⟩
  rintro ⟨p, i, m, all, ctor, r, f, unsafeFlag, decl, ci, found, positive, type⟩
  simp [eqInstalledB, decl, found, nameEqB_iff, Expr.eqB_iff, positive, type]

theorem iffInstalledB_iff : iffInstalledB E = true ↔ IffInstalled E := by
  simp only [iffInstalledB, IffInstalled, Bool.and_eq_true, foundB_iff]

theorem nonemptyInstalledB_iff : nonemptyInstalledB E = true ↔ NonemptyInstalled E := by
  simp only [nonemptyInstalledB, NonemptyInstalled, Bool.and_eq_true, foundB_iff]

theorem quotInstalledB_iff : quotInstalledB E = true ↔ QuotInstalled E := by
  simp only [quotInstalledB, QuotInstalled, Bool.and_eq_true, List.all_eq_true,
    eqInstalledB_iff, foundB_iff, and_assoc]

theorem stdCanonicalB_iff : stdCanonicalB E n u t = true ↔ StdAxiomCanonical E n u t := by
  refine ⟨stdCanonical_of_B, ?_⟩
  intro valid
  simp only [stdCanonicalB, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true',
    eqInstalledB_iff, iffInstalledB_iff, nonemptyInstalledB_iff, quotInstalledB_iff,
    beq_iff_eq, Expr.eqB_iff]
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · by_cases eq : n = propextName
    · obtain ⟨hu, ht, he, hi⟩ := valid.1 eq
      exact .inr ⟨⟨⟨hu, ht⟩, he⟩, hi⟩
    · exact .inl (Bool.eq_false_iff.mpr (fun e => eq (nameEqB_iff.mp e)))
  · by_cases eq : n = choiceName
    · obtain ⟨hu, ht, hi⟩ := valid.2.1 eq
      exact .inr ⟨⟨hu, ht⟩, hi⟩
    · exact .inl (Bool.eq_false_iff.mpr (fun e => eq (nameEqB_iff.mp e)))
  · by_cases eq : n = quotSoundName
    · obtain ⟨hu, ht, hi⟩ := valid.2.2 eq
      exact .inr ⟨⟨hu, ht⟩, hi⟩
    · exact .inl (Bool.eq_false_iff.mpr (fun e => eq (nameEqB_iff.mp e)))

theorem axiomAllowedB_iff {policy : AxiomPolicy} {unsafeFlag : Bool} :
    axiomAllowedB policy n unsafeFlag = true ↔ axiomAllowed policy n unsafeFlag := by
  refine ⟨axiomAllowed_of_B, ?_⟩
  rintro ⟨reserved, flag, member⟩
  simp only [axiomAllowedB, ← isQuotFamily_eq, reserved, Bool.not_false, Bool.true_and,
    Bool.and_eq_true]
  constructor
  · cases unsafeFlag
    · rfl
    · exact flag rfl
  · cases allowed : policy.allowedAxioms with
    | none => rfl
    | some names =>
      rw [allowed] at member
      exact List.any_eq_true.mpr ⟨n, member, nameEqB_iff.mpr rfl⟩

end Check

theorem propext_canonical_iff :
    StdAxiomCanonical E propextName u t ↔
      u = 0 ∧ t = canonicalPropextType ∧ EqInstalled E ∧ IffInstalled E := by
  simp [StdAxiomCanonical, propextName, choiceName, quotSoundName]

theorem choice_canonical_iff :
    StdAxiomCanonical E choiceName u t ↔
      u = 1 ∧ t = canonicalChoiceType ∧ NonemptyInstalled E := by
  simp [StdAxiomCanonical, propextName, choiceName, quotSoundName]

theorem quotSound_canonical_iff :
    StdAxiomCanonical E quotSoundName u t ↔
      u = 1 ∧ t = canonicalQuotSoundType ∧ QuotInstalled E := by
  simp [StdAxiomCanonical, propextName, choiceName, quotSoundName]

/-- Constructor identity is observed by the standard library policy, even
when every field of the type and the constructor type itself is unchanged. -/
theorem choice_intro_iff {c : Name}
    (family : E.lookup nonemptyName = some (.inductInfo nonemptyName 1 canonicalNonemptyType
      1 0 0 [nonemptyName] [c] false false false))
    (constructor : E.lookup c = some (.ctorInfo c 1 canonicalNonemptyIntroType
      nonemptyName 0 1 1 false)) :
    Check.stdCanonicalB E choiceName 1 canonicalChoiceType = true ↔ c = nonemptyIntroName := by
  rw [Check.stdCanonicalB_iff, choice_canonical_iff]
  constructor
  · rintro ⟨_, _, found, _⟩
    rw [family] at found
    injection found with h
    simpa using h
  · rintro rfl
    exact ⟨rfl, rfl, family, constructor⟩

theorem propext_intro_iff {c : Name} (eq : EqInstalled E)
    (family : E.lookup iffName = some (.inductInfo iffName 0 canonicalIffType
      2 0 0 [iffName] [c] false false false))
    (constructor : E.lookup c = some (.ctorInfo c 0 canonicalIffIntroType iffName 0 2 2 false)) :
    Check.stdCanonicalB E propextName 0 canonicalPropextType = true ↔ c = iffIntroName := by
  rw [Check.stdCanonicalB_iff, propext_canonical_iff]
  constructor
  · rintro ⟨_, _, _, found, _⟩
    rw [family] at found
    injection found with h
    simpa using h
  · rintro rfl
    exact ⟨rfl, rfl, eq, family, constructor⟩

/-- Equality readiness is intentionally invariant under constructor naming. -/
theorem equality_any_intro {c : Name} {np ni nn : Nat} {all : List Name}
    {recFlag reflexive unsafeFlag : Bool} {ci : ConstInfo}
    (family : E.lookup eqName = some (.inductInfo eqName 1 canonicalEqType
      np ni nn all [c] recFlag reflexive unsafeFlag))
    (constructor : E.lookup c = some ci)
    (positive : 0 < ci.uvars) (ty : ci.type = canonicalEqReflType) :
    Check.eqInstalledB E = true :=
  Check.eqInstalledB_iff.mpr ⟨np, ni, nn, all, c, recFlag, reflexive, unsafeFlag,
    family, ci, constructor, positive, ty⟩

end Mettapedia.Languages.Lean.Spec
