module

public import Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.QuotationBoundary
public import Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.StructuralLaws

/-!
# Staging a dependent application

In the Π/Σ/Id grammar we compare literal code (including written domains)
with its interpretation in the underlying declarative judgment. An
application packages the unreduced source and computes the dependent
index separately. Its inverse reads the function and argument back from
the source, not from a possibly non-injective computation.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.MeTTa.Relay.CodeApplication

open Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation
open NativeSyntax

variable {H : Type}

/-- Computation of the result type on literal, numbered trees. -/
def assemble (op argument codomain : Raw H) : Option (Raw H × Raw H) :=
  if checkScope 0 op && checkScope 0 argument && checkScope 1 codomain then
    some (.app op argument, substituteZero argument 0 codomain)
  else none

/-- Characterization in terms of intrinsically scoped terms. In particular
the raw operation cannot return a spurious application or capture an
external index in the computed family. -/
theorem assembles_iff {op argument codomain source result : Raw H} :
    assemble op argument codomain = some (source, result) ↔
      ∃ (f a : ATm H 0) (B : ATm H 1),
        op = encode f ∧ argument = encode a ∧ codomain = encode B ∧
        source = encode (.app f a) ∧ result = encode (ATm.inst0 a B) := by
  constructor
  · intro h
    unfold assemble at h
    split at h
    next valid =>
      simp only [Bool.and_eq_true, scoped_iff_decoded] at valid
      obtain ⟨⟨⟨f, hf⟩, ⟨a, ha⟩⟩, ⟨B,hB⟩⟩ := valid
      cases h
      rw [← encode_decode hf, ← encode_decode ha, ← encode_decode hB]
      exact ⟨f, a, B, rfl, rfl, rfl, rfl, substituteZero_encode a B⟩
    next => contradiction
  · rintro ⟨f, a, B, rfl, rfl, rfl, rfl, rfl⟩
    simp [assemble, ← decode_isSome, substituteZero_encode, encode]

theorem preserves_typing {R : Rules H} {A : Tm H 0}
    {f a : ATm H 0} {B : ATm H 1}
    (function : HasType R .nil f.erase (.pi A B.erase))
    (input : HasType R .nil a.erase A)
    {source result : Raw H}
    (output : assemble (encode f) (encode a) (encode B) = some (source, result)) :
    ∃ t T : ATm H 0, decode 0 source = some t ∧ decode 0 result = some T ∧
      HasType R .nil t.erase T.erase := by
  obtain ⟨g, b, C, fg, ab, bc, rfl, rfl⟩ := assembles_iff.mp output
  obtain rfl := encode_injective fg
  obtain rfl := encode_injective ab
  obtain rfl := encode_injective bc
  refine ⟨.app f a, .inst0 a B, decode_encode _, decode_encode _, ?_⟩
  rw [ATm.erase_inst0]
  exact .appElim function input

theorem literal_injective {f a g b : ATm H 0} :
    encode (.app f a) = encode (.app g b) ↔ f = g ∧ a = b := by
  rw [encode_injective.eq_iff, ATm.app.injEq]

/-- The example builds a program producing reflexivity for its input.
Before reduction both the program and the two indices preserve the
actual argument, not an arbitrary representative of its value. -/
theorem certify {R : Rules H} (A a : ATm H 0)
    (input : HasType R .nil a.erase A.erase) :
    let f : ATm H 0 := .lamTyped A (.refl (.var 0))
    let source := ATm.app f a
    HasType R .nil source.erase (.id A.erase a.erase a.erase) ∧
    ATm.Step R.computation R.headEq source (.refl a) ∧
    HasType R .nil (.refl a.erase) (.id A.erase a.erase a.erase) ∧
    encode source ≠ encode (.refl a) := by
  intro f source
  refine ⟨?_, .betaTyped _ _ _, .reflIntro input, fun different => ?_⟩
  · have function : HasType R .nil f.erase
        (.pi A.erase (.id (rename wk A.erase) (.var 0) (.var 0))) :=
      .lamIntro (.reflIntro (.var 0))
    have step := HasType.appElim function input
    change HasType R .nil source.erase
      (.id (inst0 a.erase (rename wk A.erase)) a.erase a.erase) at step
    rwa [inst0_rename_wk] at step
  · have impossible : ATm.app f a = ATm.refl a := encode_injective different
    cases impossible

theorem no_free_operand (f : Raw H) (B : Raw H) :
    assemble f (.var 0) B = none := by
  simp [assemble, checkScope]

end Mettapedia.Languages.MeTTa.Relay.CodeApplication
