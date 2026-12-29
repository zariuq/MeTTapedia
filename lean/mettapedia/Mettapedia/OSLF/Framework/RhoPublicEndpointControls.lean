module

public import Mettapedia.OSLF.Framework.RhoPublicEndpointWords
public import Mettapedia.OSLF.Syntax.RhoScopedSearchControls
public import Mettapedia.OSLF.Syntax.RhoIntrinsicCanonicalControls

/-!
# Where the two rho readings agree and where they differ

The public interpreted language admits exactly the closed classes that
have a quote-safe representative. Even inside this intersection, directed
process Drop is an additional capability of the intrinsic source.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.OSLF.Framework.RhoPublicEndpointWords

open Mettapedia.GSLT Mettapedia.GSLT.IndexedOperational
open Mettapedia.OSLF.Binding Mettapedia.OSLF.Binding.WireCodec
open RhoSchema RhoSchema.IntrinsicEncoding RhoIntrinsicReadback RhoQuotationClassFibres
open Mettapedia.Languages.ProcessCalculi.RhoCalculus
open LanguageDefGSLT LanguageDefRewriteSystem LanguageDefSemanticAgreement HennessyMilnerRho

open QuotientEndpointWords

open RhoEquationConstructorControls RhoScopedSearch

theorem encoded_class (x : rhoReflectiveGSLT.Term) :
    encodeEquationClass (semanticClasses (Quotient.mk _ x)).val =
      Canonical.canonicalize x.val :=
  congrArg (fun t : AuthoredCanonicalCarrier .pr => t.val.val)
    (authoredClosedClassEquiv_inverse .pr (canonical (presentedRhoProcessEquiv x)))

theorem shared_code (x : rhoReflectiveGSLT.Term) (t : Term sig [] Srt.pr) :
    encode x = RhoScopedSearch.word t ↔ Canonical.canonicalize x.val =
      Canonical.canonicalize (encodeTerm t) := by
  rw [← encoded_class, ← encodeEquationClass_mk, canonical_encoding_equality_iff]
  exact (Binary.encodeWith_injective (classCodec [] Srt.pr)).eq_iff

theorem repaired_class :
    (transitions (RhoScopedSearch.word crossingQuote)).isSome ∧
      RhoScopedSearch.word crossingQuote = RhoScopedSearch.word crossingQuoteRepaired :=
  ⟨(coded _).mpr crossingQuote_class_has_safe_representative,
    (word_iff _ _).mpr crossingQuote_equation_repair⟩

theorem unsealed_rejected :
    transitions (RhoScopedSearch.word persistentQuotedBinder) = none := by
  have fails := mt (coded (project persistentQuotedBinder)).mp
    persistent_quoted_binder_has_no_sealed_representative
  change ¬ (transitions (RhoScopedSearch.word persistentQuotedBinder)).isSome at fails
  cases h : transitions (RhoScopedSearch.word persistentQuotedBinder) with
  | none => rfl
  | some _ => exact False.elim (fails (by rw [h]; rfl))

theorem unsealed_still_intrinsic :
    (Joint.machine communicationOnly).eval (Joint.exactly persistentQuotedBinder)
      (project persistentQuotedBinder) = true :=
  (Joint.reconstruct _ _ _).mpr (.refl _)

def suspendedZero : Term sig [] Srt.pr := dropRaw (quoteRaw null)

theorem shared_drop_word :
    encode presentedClosedFreeDrop = RhoScopedSearch.word suspendedZero :=
  (shared_code _ _).mpr rfl

theorem operational_boundary :
    transitions (RhoScopedSearch.word suspendedZero) = some [] ∧
    zero [] ∈ successors allRules (project suspendedZero) (zero []) ∧
    project suspendedZero ∈ successors allRules (project suspendedZero) (zero []) ∧
    zero [] ∉ successors communicationOnly (project suspendedZero) (zero []) := by
  refine ⟨shared_drop_word ▸ free_drop_stuck,
    (drop_iff allRules (quote (zero [])) _).mpr ⟨rfl,rfl⟩,
    (drop_iff allRules (quote (zero [])) _).mpr ⟨rfl,quote_drop (quote (zero []))⟩, ?_⟩
  intro h
  exact Bool.false_ne_true ((drop_iff communicationOnly (quote (zero [])) (zero [])).mp h).1

/-- Even agreement on the encoded source and target does not identify a
free-Drop step with a transition of the public closed presentation. -/
theorem cannot_identify_steps :
    ¬ ∀ x : rhoReflectiveGSLT.Term, ∀ t u : Term sig [] Srt.pr,
      encode x = RhoScopedSearch.word t →
      (project u ∈ successors allRules (project t) (zero []) →
        ∃ ys, transitions (encode x) = some ys ∧ RhoScopedSearch.word u ∈ ys) := by
  intro h
  obtain ⟨ys,e,member⟩ := h _ _ null shared_drop_word operational_boundary.2.1
  rw [free_drop_stuck] at e
  cases e
  exact List.not_mem_nil member

end Mettapedia.OSLF.Framework.RhoPublicEndpointWords

