module

public import Mettapedia.OSLF.Framework.QuotientEndpointWords
public import Mettapedia.OSLF.Syntax.RhoScopedClassCodec
public import Mettapedia.OSLF.Syntax.RhoIntrinsicSealedCanonical
public import Mettapedia.Languages.ProcessCalculi.RhoCalculus.HennessyMilnerRho

/-!
# Canonical-word semantics for the public interpreted rho GSLT

On the public closed carrier a quotation seals its process. The accepted
code words are exactly the intrinsic process-class words satisfying that
policy. The transition relation uses the public reflective COMM semantics,
which has no independent process Drop rule.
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

abbrev Safe := {p : Process [] // HasQuoteSafeRepresentative p}

def safeCodec : Codec Safe :=
  (RhoScopedSearch.classCodec [] Srt.pr).mapped Subtype.val
    (fun p => if h : quoteSafeClassTest p = true then
      some ⟨p, (quoteSafeClassTest_true_iff p).mp h⟩ else none)
    (fun p => by simp only [(quoteSafeClassTest_true_iff p.val).mpr p.property, dite_true])

def canonical (x : RhoProcess) : AuthoredCanonicalCarrier .pr :=
  ⟨x.canonicalize, Canonical.canonicalize_idempotent x.val⟩

def normalized : SemanticTerm rhoLanguageDefGSLT ≃ AuthoredCanonicalCarrier .pr where
  toFun := Quotient.lift canonical fun x y h =>
    Subtype.ext (canonicalize_eq_of_rhoProcessEquations h)
  invFun x := Quotient.mk _ x.val
  left_inv x := by
    induction x using Quotient.inductionOn with
    | _ t =>
      exact Quotient.sound (show rhoProcessEquations.r (canonical t).val t from
        Canonical.canonicalize_idempotent t.val)
  right_inv x := Subtype.ext (Subtype.ext x.property)

def semanticClasses : SemanticTerm rhoReflectiveGSLT ≃ Safe :=
  (Quotient.congr presentedRhoProcessEquiv
    (fun x y => (rhoStructuralIsomorphism.equiv_iff x y).symm)).trans
    (normalized.trans (authoredClosedClassEquiv Srt.pr).symm)

def publicCodec : Codec (SemanticTerm rhoReflectiveGSLT) :=
  safeCodec.ofEquiv semanticClasses

abbrev runtime := presentedRhoQuotientEndpointRuntime

def language := wordTheory runtime publicCodec

def compiled :
    GSLT.StructuralIsomorphism (semanticTheory rhoReflectiveGSLT) language :=
  isomorphism runtime publicCodec

def encode (x : rhoReflectiveGSLT.Term) := put publicCodec x

def transitions := run runtime publicCodec

theorem classes (x y : rhoReflectiveGSLT.Term) :
    encode x = encode y ↔ rhoReflectiveGSLT.Equiv x y := put_iff publicCodec _ _

theorem steps (x y : rhoReflectiveGSLT.Term) :
    (∃ list, transitions (encode x) = some list ∧ encode y ∈ list) ↔
      rhoReflectiveGSLT.Step x y := raw_iff runtime publicCodec _ _

theorem arbitrary (input output : Word) :
    (∃ list, transitions input = some list ∧ output ∈ list) ↔
      ∃ x y : rhoReflectiveGSLT.Term, encode x = input ∧ encode y = output ∧
        rhoReflectiveGSLT.Step x y :=
  arbitrary_iff runtime publicCodec _ _

theorem coded (p : Process []) :
    (transitions (Binary.encodeWith (RhoScopedSearch.classCodec [] Srt.pr) p)).isSome ↔
      HasQuoteSafeRepresentative p := by
  rw [transitions, defined]
  constructor
  · rintro ⟨x,h⟩
    have e : (semanticClasses x).val = p :=
      Binary.encodeWith_injective (RhoScopedSearch.classCodec [] Srt.pr) h
    exact e ▸ (semanticClasses x).property
  · intro h
    let x : Safe := ⟨p,h⟩
    refine ⟨semanticClasses.symm x, ?_⟩
    exact congrArg (fun y : Safe => Binary.encodeWith (RhoScopedSearch.classCodec [] Srt.pr) y.val)
      (semanticClasses.apply_symm_apply x)

theorem code_is_intrinsic (x : rhoReflectiveGSLT.Term) :
    encode x = Binary.encodeWith (RhoScopedSearch.classCodec [] Srt.pr)
      (semanticClasses (Quotient.mk _ x)).val := rfl

theorem communication :
    ∃ list, transitions (encode presentedClosedCommSource) = some list ∧
      encode presentedClosedCommTarget ∈ list :=
  (steps _ _).mpr presentedClosedCommSource_step

theorem free_drop_stuck : transitions (encode presentedClosedFreeDrop) = some [] := by
  have some := (defined runtime publicCodec _).mpr
    ⟨Quotient.mk _ presentedClosedFreeDrop,rfl⟩
  let input := encode presentedClosedFreeDrop
  obtain ⟨ys, e⟩ := Option.isSome_iff_exists.mp some
  have empty : ys = [] := by
    apply List.eq_nil_iff_forall_not_mem.mpr
    intro w hw
    obtain ⟨x,y,hx,_,step⟩ := (arbitrary input w).mp ⟨ys,e,hw⟩
    have same := (classes x presentedClosedFreeDrop).mp hx
    obtain ⟨z,hz,_⟩ := rhoReflectiveGSLT.rewrites_resp_left same step
    exact presentedClosedFreeDrop_irreducible z hz
  exact e.trans (congrArg Option.some empty)

end Mettapedia.OSLF.Framework.RhoPublicEndpointWords

