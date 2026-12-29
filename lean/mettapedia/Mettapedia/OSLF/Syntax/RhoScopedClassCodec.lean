module

public import Mettapedia.OSLF.Syntax.RhoIntrinsicCanonicalEquivalence
public import Mettapedia.Languages.ProcessCalculi.RhoCalculus.ScopedNativeServices

/-!
# Canonical words for all intrinsically scoped rho terms

Use the canonical pattern to select an actual term of the original
two-sort binding signature. The existing intrinsic term encoding can
then serialize its equation class. The chosen contextual term still has
the whole telescope. No choice principle is used to select the term.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.OSLF.Binding.RhoScopedSearch

open RhoSchema RhoQuotationClassFibres RhoEquationConstructorControls
open RhoSchema.IntrinsicEncoding RhoIntrinsicReadback
open MeTTaIL.Syntax

variable {Γ Δ : Ctx sig}

open WireCodec
open Mettapedia.Languages.ProcessCalculi.RhoCalculus.ScopedNativeServices (sorts sourceTerm)

variable {s : Srt}

abbrev Word := List Binary.Alphabet

theorem decoded_some (q : TermQ rhoSourceE Γ s) :
    (RhoIntrinsicReadback.read Γ s (encodeEquationClass q)).isSome := by
  have eq := read_encoded_equation_class q
  unfold classRead at eq
  cases h : RhoIntrinsicReadback.read Γ s (encodeEquationClass q) with
  | none => rw [h] at eq; contradiction
  | some => rfl

def representative (q : TermQ rhoSourceE Γ s) : Term sig Γ s :=
  (RhoIntrinsicReadback.read Γ s (encodeEquationClass q)).get (decoded_some q)

theorem project_representative (q : TermQ rhoSourceE Γ s) :
    project (representative q) = q := by
  have eq := read_encoded_equation_class q
  unfold classRead at eq
  have recover := Option.some_get (decoded_some q)
  rw [← recover] at eq
  exact Option.some.inj eq

theorem representative_equation (t : Term sig Γ s) :
    EqClosure rhoSourceE (representative (project t)) t :=
  Quotient.exact (project_representative _)

def classCodec (Γ : Ctx sig) (s : Srt) : Codec (TermQ rhoSourceE Γ s) :=
  (sourceTerm Γ s).mapped representative (some ∘ project) (fun q =>
    congrArg some (project_representative q))

def word (t : Term sig Γ s) : Word :=
  Binary.encodeWith (classCodec Γ s) (project t)

theorem word_iff (t u : Term sig Γ s) :
    word t = word u ↔ EqClosure rhoSourceE t u :=
  (Binary.encodeWith_injective (classCodec Γ s)).eq_iff.trans
    ⟨fun h => Quotient.exact h, fun h => Quotient.sound h⟩

theorem decode_iff (w : Word) (t : Term sig Γ s) :
    Binary.canonicalDecodeWith (classCodec Γ s) w = some (project t) ↔ word t = w :=
  Binary.canonicalDecodeWith_exact _ _ _

/-- An untyped transport must preserve both scope and sort. -/
abbrev Packed := Σ Γ : Ctx sig, Σ s : Srt, TermQ rhoSourceE Γ s

def packed : Codec Packed :=
  Codec.sigma (Codec.list sorts) (fun Γ => Codec.sigma sorts (classCodec Γ))

def packedWord (t : Term sig Γ s) : Word :=
  Binary.encodeWith packed ⟨Γ,s,project t⟩

theorem packed_eq {s t : Srt} (x : Term sig Γ s) (y : Term sig Δ t)
    (h : packedWord x = packedWord y) : Γ = Δ ∧ s = t := by
  have e : (⟨Γ,s,project x⟩ : Packed) = ⟨Δ,t,project y⟩ :=
    Binary.encodeWith_injective packed h
  exact ⟨congrArg Sigma.fst e, congrArg (fun q => q.2.1) e⟩

theorem packed_iff (x y : Term sig Γ s) :
    packedWord x = packedWord y ↔ EqClosure rhoSourceE x y := by
  unfold packedWord
  rw [(Binary.encodeWith_injective packed).eq_iff]
  simp only [Sigma.mk.injEq, heq_eq_eq, true_and]
  exact ⟨fun h => Quotient.exact h, fun h => Quotient.sound h⟩

theorem packed_trailing (t : Term sig Γ s) (tail : Word) (h : tail.isEmpty = false) :
    Binary.canonicalDecodeWith packed (packedWord t ++ tail) = none :=
  Binary.canonicalDecodeWith_trailing_refused _ _ _ h

end Mettapedia.OSLF.Binding.RhoScopedSearch

