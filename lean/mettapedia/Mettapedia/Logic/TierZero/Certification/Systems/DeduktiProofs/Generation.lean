module

public import Mettapedia.GSLT.Dedukti.Typing

/-!
# All types of a term

In the λΠ-calculus modulo rewriting a term has, with a type, every well-formed type equal to it. This file
says what all the types of a term are, given those of its parts: one equation between sets for each term
former (`typings_var`, …, `typings_app`). They hold for every signature. Whether rewriting is confluent, or
keeps types, does not matter here.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Logic.TierZero.Certification.Systems.DeduktiProofs

open Mettapedia.GSLT.LanguageDef
open Mettapedia.GSLT.LanguageDef.LF (Term)
open Mettapedia.GSLT.LanguageDef.LFTyping (Ctx ctxLookup subst0)
open Mettapedia.GSLT.Dedukti (Theory Conv HasType LambdaPiModulo)

variable (Θ : Theory) (Γ : Ctx)

/-- All types of a term in a context. -/
def typings (t : Term) : Set Term := {A | LambdaPiModulo Θ Γ t A}

/-- A type and the well-formed types equal to it. -/
def equals (A : Term) : Set Term := {C | C = A ∨ Conv Θ A C ∧ ∃ s, LambdaPiModulo Θ Γ C (.srt s)}

/-- The types that the inference for a term's former gives to it. -/
inductive Direct : Term → Term → Prop
  | sort : Direct (.srt .type) (.srt .kind)
  | var {i : Nat} {A : Term} : ctxLookup Γ i = some A → Direct (.var i) A
  | con {c : String} {A : Term} : Θ.constType c = some A → Direct (.con c) A
  | pi {A B : Term} {s : LF.Srt} : LambdaPiModulo Θ Γ A (.srt .type) →
      LambdaPiModulo Θ (A :: Γ) B (.srt s) → Direct (.pi A B) (.srt s)
  | lam {A t B : Term} {s : LF.Srt} : LambdaPiModulo Θ Γ A (.srt .type) →
      LambdaPiModulo Θ (A :: Γ) B (.srt s) → LambdaPiModulo Θ (A :: Γ) t B → Direct (.lam A t) (.pi A B)
  | app {f a A B : Term} : LambdaPiModulo Θ Γ f (.pi A B) → LambdaPiModulo Θ Γ a A →
      Direct (.app f a) (subst0 a B)

variable {Θ Γ}

theorem products_iff {s₁ s₂ s₃ : LF.Srt} :
    (⟨s₁, s₂, s₃⟩ : LFProfile.ProductRule) ∈ LFProfile.standardLF.products ↔ s₁ = .type ∧ s₂ = s₃ := by
  cases s₁ <;> cases s₂ <;> cases s₃ <;> decide

theorem Direct.hasType {t A : Term} (direct : Direct Θ Γ t A) : LambdaPiModulo Θ Γ t A := by
  cases direct with
  | sort => exact .sort rfl
  | var found => exact .var found
  | con found => exact .con found
  | pi typeA typeB => exact .pi typeA typeB (products_iff.mpr ⟨rfl, rfl⟩)
  | lam typeA typeB typed => exact .lam typeA typeB (products_iff.mpr ⟨rfl, rfl⟩) typed
  | app typeF typeA => exact .app typeF typeA

/-- **The types of a term are those that its former gives, and the ones equal to them.** -/
theorem hasType_iff {t C : Term} : LambdaPiModulo Θ Γ t C ↔ ∃ A, Direct Θ Γ t A ∧ C ∈ equals Θ Γ A := by
  constructor
  · intro typed
    induction typed with
    | @sort _ s s' holds =>
      cases s with
      | type => cases Option.some.inj holds; exact ⟨_, .sort, .inl rfl⟩
      | kind => cases holds
    | var found => exact ⟨_, .var found, .inl rfl⟩
    | con found => exact ⟨_, .con found, .inl rfl⟩
    | pi typeA typeB rule =>
      obtain ⟨rfl, rfl⟩ := products_iff.mp rule
      exact ⟨_, .pi typeA typeB, .inl rfl⟩
    | lam typeA typeB rule typed =>
      obtain ⟨rfl, rfl⟩ := products_iff.mp rule
      exact ⟨_, .lam typeA typeB typed, .inl rfl⟩
    | app typeF typeA => exact ⟨_, .app typeF typeA, .inl rfl⟩
    | conv _ same typed ih =>
      obtain ⟨A, direct, rfl | ⟨earlier, _⟩⟩ := ih
      · exact ⟨_, direct, .inr ⟨same, _, typed⟩⟩
      · exact ⟨A, direct, .inr ⟨.trans _ _ _ earlier same, _, typed⟩⟩
  · rintro ⟨A, direct, rfl | ⟨same, _, typed⟩⟩
    · exact direct.hasType
    · exact .conv direct.hasType same typed

/-! ## One equation for each term former -/

theorem typings_type : typings Θ Γ (.srt .type) = equals Θ Γ (.srt .kind) := by
  ext C
  refine hasType_iff.trans ⟨?_, fun h => ⟨_, .sort, h⟩⟩
  rintro ⟨_, direct, h⟩
  cases direct
  exact h

/-- `Kind` has no type. -/
theorem typings_kind : typings Θ Γ (.srt .kind) = ∅ := by
  ext C
  refine hasType_iff.trans ⟨?_, fun h => h.elim⟩
  rintro ⟨_, direct, _⟩
  cases direct

theorem typings_var (i : Nat) : typings Θ Γ (.var i) = {C | ∃ A, ctxLookup Γ i = some A ∧ C ∈ equals Θ Γ A} := by
  ext C
  refine hasType_iff.trans ⟨?_, fun ⟨A, found, h⟩ => ⟨A, .var found, h⟩⟩
  rintro ⟨A, direct, h⟩
  cases direct with | var found => exact ⟨A, found, h⟩

theorem typings_con (c : String) :
    typings Θ Γ (.con c) = {C | ∃ A, Θ.constType c = some A ∧ C ∈ equals Θ Γ A} := by
  ext C
  refine hasType_iff.trans ⟨?_, fun ⟨A, found, h⟩ => ⟨A, .con found, h⟩⟩
  rintro ⟨A, direct, h⟩
  cases direct with | con found => exact ⟨A, found, h⟩

theorem typings_app (f a : Term) : typings Θ Γ (.app f a) =
    {C | ∃ A B, .pi A B ∈ typings Θ Γ f ∧ A ∈ typings Θ Γ a ∧ C ∈ equals Θ Γ (subst0 a B)} := by
  ext C
  refine hasType_iff.trans ⟨?_, fun ⟨A, B, typeF, typeA, h⟩ => ⟨_, .app typeF typeA, h⟩⟩
  rintro ⟨_, direct, h⟩
  cases direct with | app typeF typeA => exact ⟨_, _, typeF, typeA, h⟩

theorem typings_lam (A t : Term) : typings Θ Γ (.lam A t) =
    {C | .srt .type ∈ typings Θ Γ A ∧ ∃ B, (B ∈ typings Θ (A :: Γ) t ∧ ∃ s, .srt s ∈ typings Θ (A :: Γ) B) ∧
      C ∈ equals Θ Γ (.pi A B)} := by
  ext C
  refine hasType_iff.trans ⟨?_, fun ⟨typeA, B, ⟨typed, s, typeB⟩, h⟩ => ⟨_, .lam typeA typeB typed, h⟩⟩
  rintro ⟨_, direct, h⟩
  cases direct with | lam typeA typeB typed => exact ⟨typeA, _, ⟨typed, _, typeB⟩, h⟩

theorem typings_pi (A B : Term) : typings Θ Γ (.pi A B) =
    {C | .srt .type ∈ typings Θ Γ A ∧ ∃ s, .srt s ∈ typings Θ (A :: Γ) B ∧ C ∈ equals Θ Γ (.srt s)} := by
  ext C
  refine hasType_iff.trans ⟨?_, fun ⟨typeA, s, typeB, h⟩ => ⟨_, .pi typeA typeB, h⟩⟩
  rintro ⟨_, direct, h⟩
  cases direct with | pi typeA typeB => exact ⟨typeA, _, typeB, h⟩

end Mettapedia.Logic.TierZero.Certification.Systems.DeduktiProofs
