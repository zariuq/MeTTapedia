module

public import Mettapedia.GSLT.LanguageDef.TptpOfficialSemanticCarrier
public import Mettapedia.OSLF.Framework.GSLTTypeSynthesis

/-!
# Sparse native types for the official TPTP semantic carrier

The semantic carrier is intentionally inert, but its structural fibres are
not.  This module requests only the family, document, and derivation types
used at the public boundary.  It does not materialize native predicates for
the other official abstract-syntax sorts.

Each family fibre is generated from the same `LanguageDef.Source` that contains the
official TPTP AST and the append-only semantic constructors.  Consequently a
payload-family mismatch is rejected by the generated typing predicate, while
documents and derivations remain different fibres.  The behavioral one-step
native type is empty because this language carries data rather than executing
proof search or proof checking.
-/

set_option autoImplicit false
set_option maxRecDepth 10000

@[expose] public section

namespace Mettapedia.GSLT.LanguageDef.TptpOfficialSemanticCarrierNTT

open Mettapedia.OSLF.MeTTaIL.Syntax
open Mettapedia.OSLF.Framework.TypeSynthesis
open Mettapedia.OSLF.Framework.GSLTTypeSynthesis
open Mettapedia.GSLT.LanguageDef
open Mettapedia.GSLT.LanguageDef.CarrierWellSorted
open Mettapedia.GSLT.LanguageDef.TptpOfficialSemanticCarrier

/-- The structural native type requested at one authored semantic sort and
free-variable context. -/
def contextualCarrierNativeType (sort : String)
    (free : WellSorted.FreeTypeContext) :
    langNativeType language sort where
  sort := sort
  pred := equationPredicateOfEquationFree rfl (fun term =>
    checkHasType language free [] term (.base sort) = true)

def carrierNativeType (sort : String) :
    langNativeType language sort :=
  contextualCarrierNativeType sort WellSorted.FreeTypeContext.empty

def annotatedInputNativeType :=
  carrierNativeType "TptpSemantic:annotated-input"

def documentNativeType :=
  carrierNativeType "TptpSemantic:document"

def derivationNativeType :=
  carrierNativeType "TptpSemantic:derivation"

/-- Use the carrier's checked family row, including its distinct payload sort. -/
def familyInputNativeType (slot : Fin 6) :=
  contextualCarrierNativeType "TptpSemantic:annotated-input"
    (symbolicFamilyInputContext (familyInputSignature slot).2)

theorem family_input_inhabits_native_type (slot : Fin 6) :
    (familyInputNativeType slot).pred.1
      (symbolicFamilyInput (familyInputSignature slot).1) :=
  familyInput_admitted slot

private theorem same_family_of_payload (left right : Fin 6)
    (same : (familyInputSignature left).2 = (familyInputSignature right).2) : left = right := by
  have distinct : ∀ i j : Fin 6,
      (familyInputSignature i).2 = (familyInputSignature j).2 → i = j := by
    decide +kernel
  exact distinct left right same

/-- A symbolic family input passes exactly when the selected constructor and
the payload context belong to the same family. -/
theorem family_input_admitted_iff (constructor payload : Fin 6) :
    checkHasType language (symbolicFamilyInputContext (familyInputSignature payload).2) []
      (symbolicFamilyInput (familyInputSignature constructor).1)
      (.base "TptpSemantic:annotated-input") = true ↔ constructor = payload := by
  constructor
  · intro accepted
    change checkHasType language (symbolicFamilyInputContext (familyInputSignature payload).2) []
      (.apply (familyInputRule constructor).label [.fvar "occurrence", .fvar "formula", .fvar "span"])
      (.base "TptpSemantic:annotated-input") = true at accepted
    simp only [checkHasType, List.isEmpty_cons, Bool.false_and, Bool.false_or,
      List.any_eq_true, Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true'] at accepted
    obtain ⟨selected, member, ⟨⟨⟨sameLabel, _⟩, _⟩, arguments⟩⟩ := accepted
    have row : selected = familyInputRule constructor :=
      List.inj_on_of_nodup_map
        (LanguageDef.Source.constructorLabels_nodup_of_validate_eq_nil language language_validate)
        member (familyInputRule_mem_language constructor) sameLabel
    rw [row] at arguments
    change checkArgumentsHaveTypes language
      (symbolicFamilyInputContext (familyInputSignature payload).2) []
      [.fvar "occurrence", .fvar "formula", .fvar "span"]
      [.simple "occurrence" (.base "TptpSemantic:occurrence-id"),
       .simple "formula" (.base (familyInputSignature constructor).2),
       .simple "span" (.base "Tptp92Ast:source-span")] = true at arguments
    simp [checkArgumentsHaveTypes, WellSorted.parameterType?, WellSorted.matchesParameterRepresentation?,
      checkHasType, symbolicFamilyInputContext] at arguments
    exact same_family_of_payload _ _ arguments.symm
  · rintro rfl
    exact familyInput_admitted _

def thfInputNativeType :=
  familyInputNativeType 0

def tffInputNativeType :=
  familyInputNativeType 1

def tcfInputNativeType :=
  familyInputNativeType 2

def fofInputNativeType :=
  familyInputNativeType 3

def cnfInputNativeType :=
  familyInputNativeType 4

def tpiInputNativeType :=
  familyInputNativeType 5

def symbolicDocumentNativeType :=
  contextualCarrierNativeType "TptpSemantic:document"
    (symbolicRootContext "TptpSemantic:document-inputs")

def symbolicDerivationNativeType :=
  contextualCarrierNativeType "TptpSemantic:derivation"
    (symbolicRootContext "TptpSemantic:derivation-nodes")

theorem thf_input_inhabits_native_type :
    thfInputNativeType.pred.1
      (symbolicFamilyInput "tptp-semantic:thf-input") :=
  family_input_inhabits_native_type 0

theorem tff_input_inhabits_native_type :
    tffInputNativeType.pred.1
      (symbolicFamilyInput "tptp-semantic:tff-input") :=
  family_input_inhabits_native_type 1

theorem tcf_input_inhabits_native_type :
    tcfInputNativeType.pred.1
      (symbolicFamilyInput "tptp-semantic:tcf-input") :=
  family_input_inhabits_native_type 2

theorem fof_input_inhabits_native_type :
    fofInputNativeType.pred.1
      (symbolicFamilyInput "tptp-semantic:fof-input") :=
  family_input_inhabits_native_type 3

theorem cnf_input_inhabits_native_type :
    cnfInputNativeType.pred.1
      (symbolicFamilyInput "tptp-semantic:cnf-input") :=
  family_input_inhabits_native_type 4

theorem tpi_input_inhabits_native_type :
    tpiInputNativeType.pred.1
      (symbolicFamilyInput "tptp-semantic:tpi-input") :=
  family_input_inhabits_native_type 5

theorem document_inhabits_native_type :
    symbolicDocumentNativeType.pred.1
      (symbolicRoot "tptp-semantic:document") :=
  symbolic_document_admitted

theorem derivation_inhabits_native_type :
    symbolicDerivationNativeType.pred.1
      (symbolicRoot "tptp-semantic:derivation") :=
  symbolic_derivation_admitted

/-- An official include is a document input, never an annotated derivation
node.  This is checked by the generated semantic typing predicate. -/
theorem include_not_annotated_input :
    ¬ (contextualCarrierNativeType "TptpSemantic:annotated-input"
        TptpOfficialSourceLocation.symbolicInputContext).pred.1
      TptpOfficialSourceLocation.symbolicLocatedInclude := by
  change ¬ (checkHasType language
    TptpOfficialSourceLocation.symbolicInputContext []
    TptpOfficialSourceLocation.symbolicLocatedInclude
    (.base "TptpSemantic:annotated-input") = true)
  decide +kernel

/-- The THF semantic constructor cannot carry a payload drawn from the FOF
fibre.  The symbolic witness keeps the failure at the family boundary instead
of relying on one large concrete formula. -/
theorem thf_constructor_rejects_fof_payload :
    ¬ (contextualCarrierNativeType "TptpSemantic:annotated-input"
        (symbolicFamilyInputContext "Tptp92Ast:fof-annotated")).pred.1
      (symbolicFamilyInput "tptp-semantic:thf-input") := by
  intro accepted
  exact (by decide : (0 : Fin 6) ≠ 3)
    ((family_input_admitted_iff 0 3).mp accepted)

/-- A document is not silently admitted as a derivation merely because both
are append-only semantic roots over the same source identity. -/
theorem document_not_derivation :
    ¬ derivationNativeType.pred.1 documentExample := by
  change ¬ (checkHasType language WellSorted.FreeTypeContext.empty []
    documentExample (.base "TptpSemantic:derivation") = true)
  decide +kernel

theorem exact_target_native_type_empty (source target : Pattern) :
    ¬ (gsltOSLF theory).satisfies source
        (exactTargetNativeType theory target).pred := by
  intro holds
  exact theory_no_step source target
    ((satisfies_exactTargetNativeType_iff_step theory source target).mp holds)

#print axioms thf_input_inhabits_native_type
#print axioms tff_input_inhabits_native_type
#print axioms tcf_input_inhabits_native_type
#print axioms fof_input_inhabits_native_type
#print axioms cnf_input_inhabits_native_type
#print axioms tpi_input_inhabits_native_type
#print axioms document_inhabits_native_type
#print axioms derivation_inhabits_native_type
#print axioms include_not_annotated_input
#print axioms thf_constructor_rejects_fof_payload
#print axioms document_not_derivation
#print axioms exact_target_native_type_empty

end Mettapedia.GSLT.LanguageDef.TptpOfficialSemanticCarrierNTT
