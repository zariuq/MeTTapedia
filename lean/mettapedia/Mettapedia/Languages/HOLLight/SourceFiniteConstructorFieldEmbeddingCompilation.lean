module

public import Mettapedia.Languages.HOLLight.SourceSelectionProfile
public import Mettapedia.Languages.HOLLight.AdmittedPrimitiveProfiles
public import Mettapedia.Languages.HOLLight.RetainedCompilation
public import Mettapedia.Logic.HOL.VectorTreeFieldEmbedding

/-!
# Source-backed field embeddings at a complete constructor signature

The constructor and payload selection share one finite payload signature.
The chosen field and its other-field fillers are typed explicitly. The
compiled statements retain both source selection premises and the source
constructor law. Predicate transport retains the caller's source predicate.

The admitted solved/branch adapter uses one source payload instance for the
constructor, payload selection and bottom children. These checked certificate
constructions do not establish an external native replay result.
-/


@[expose] public section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Mettapedia.Languages.HOLLight.SourceFiniteConstructorFieldEmbeddingCompilation
open Mettapedia.Logic Mettapedia.Languages.OpenTheory HOL
open HOL.FiniteConstructorEncoding HOL.FiniteConstructorFieldEmbedding

structure Inputs where
  number : Ty
  element : Ty
  space : Ty
  fields : List (List (HOL.Ty AtomicTy))
  occurrence : Fin fields.length
  selected : HOL.Var (fields.get occurrence) element.toHOL
  raw : HOL.ClosedTerm Symbol (number.toHOL ⇒ payloadType fields ⇒ (number.toHOL ⇒ space.toHOL) ⇒ space.toHOL)
  marker : HOL.ClosedTerm Symbol number.toHOL
  children : HOL.ClosedTerm Symbol (number.toHOL ⇒ space.toHOL)
  fillers : Arguments Symbol [] (remainingFields selected)

def payload (supplied : Inputs) : Ty := AdmittedSourcePayloads.payload supplied.fields

def castSelection {first second : HOL.Ty AtomicTy} (same : first = second)
    (selection : HOL.ClosedTerm Symbol (HOL.SelectionProofs.Selection first)) :
    HOL.ClosedTerm Symbol (HOL.SelectionProofs.Selection second) := same ▸ selection

private theorem castSelection_principle {first second : HOL.Ty AtomicTy} (same : first = second)
    (selection : HOL.ClosedTerm Symbol (HOL.SelectionProofs.Selection first)) :
    HOL.SelectionProofs.principle (castSelection same selection) = HOL.SelectionProofs.principle selection := by
  cases same
  rfl

def selectPayload (supplied : Inputs) : HOL.ClosedTerm Symbol (HOL.SelectionProofs.Selection (payloadType supplied.fields)) :=
  castSelection (AdmittedSourcePayloads.payload_toHOL supplied.fields) (SourceSelectionProfile.selection (payload supplied))
def selectField (supplied : Inputs) := SourceSelectionProfile.selection supplied.element
def encode (supplied : Inputs) := embedding supplied.fields supplied.occurrence supplied.selected supplied.raw supplied.marker supplied.children supplied.fillers
def decode (supplied : Inputs) := decoder supplied.fields supplied.occurrence supplied.selected supplied.raw (selectPayload supplied) (selectField supplied)

theorem payload_selection_statement (supplied : Inputs) :
    HOL.SelectionProofs.principle (selectPayload supplied) = SourceSelectionProfile.native (payload supplied) :=
  (castSelection_principle _ _).trans (SourceSelectionProfile.native_is_principle _).symm

def premises (supplied : Inputs) : List (HOL.ClosedFormula Symbol) := [
  SourceSelectionProfile.native (payload supplied), SourceSelectionProfile.native supplied.element,
  HOL.ConstructorInjectivity.statement supplied.raw]

def payloadProof (supplied : Inputs) : HOL.ProofSyntax Symbol (premises supplied) (HOL.SelectionProofs.principle (selectPayload supplied)) :=
  .castIndices rfl (payload_selection_statement supplied).symm (.hyp ⟨0,by simp [premises]⟩)
def fieldProof (supplied : Inputs) : HOL.ProofSyntax Symbol (premises supplied) (HOL.SelectionProofs.principle (selectField supplied)) :=
  .castIndices rfl (SourceSelectionProfile.native_is_principle supplied.element) (.hyp ⟨1,by simp [premises]⟩)
def constructorProof (supplied : Inputs) : HOL.ProofSyntax Symbol (premises supplied) (HOL.ConstructorProjections.fieldInjective supplied.raw) :=
  .impE (HOL.ConstructorInjectivity.fields supplied.raw) (.hyp ⟨2,by simp [premises]⟩)

theorem payloadProof_free (supplied : Inputs) : (payloadProof supplied).FunctionExtensionalityFree :=
  (HOL.ProofSyntax.functionExtensionalityFree_castIndices _ _ _).mpr True.intro
theorem fieldProof_free (supplied : Inputs) : (fieldProof supplied).FunctionExtensionalityFree :=
  (HOL.ProofSyntax.functionExtensionalityFree_castIndices _ _ _).mpr True.intro
theorem constructorProof_free (supplied : Inputs) : (constructorProof supplied).FunctionExtensionalityFree :=
  ⟨HOL.ConstructorInjectivity.fields_free _,True.intro⟩

def roundtripProof (supplied : Inputs) :
    HOL.ProofSyntax Symbol (premises supplied) (HOL.ConstructorFieldRepresentation.leftInverse (encode supplied) (decode supplied)) :=
  roundtripLaw supplied.fields supplied.occurrence supplied.selected supplied.raw supplied.marker supplied.children supplied.fillers
    (selectPayload supplied) (selectField supplied) (payloadProof supplied) (fieldProof supplied) (constructorProof supplied)

theorem roundtripProof_free (supplied : Inputs) : (roundtripProof supplied).FunctionExtensionalityFree :=
  roundtripLaw_free _ _ _ _ _ _ _ _ _ _ _ _ (payloadProof_free supplied) (fieldProof_free supplied) (constructorProof_free supplied)

def representedPredicate (supplied : Inputs) (predicate : HOL.ClosedTerm Symbol (supplied.element.toHOL ⇒ .prop)) :=
  HOL.ConstructorPredicateRepresentation.lift (encode supplied) predicate

def predicateAt (supplied : Inputs) (predicate : HOL.ClosedTerm Symbol (supplied.element.toHOL ⇒ .prop))
    (field : HOL.ClosedTerm Symbol supplied.element.toHOL) :
    HOL.ProofSyntax Symbol (premises supplied)
      (.eq (.app (representedPredicate supplied predicate) (.app (encode supplied) field)) (.app predicate field)) :=
  HOL.ConstructorPredicateRepresentation.atEncoded (encode supplied) (decode supplied) predicate field (roundtripProof supplied)

theorem predicateAt_free (supplied : Inputs) (predicate : HOL.ClosedTerm Symbol (supplied.element.toHOL ⇒ .prop))
    (field : HOL.ClosedTerm Symbol supplied.element.toHOL) : (predicateAt supplied predicate field).FunctionExtensionalityFree :=
  HOL.ConstructorPredicateRepresentation.atEncoded_free _ _ _ _ _ (roundtripProof_free supplied)

def representedRetraction (supplied : Inputs) (predicate : HOL.ClosedTerm Symbol (supplied.element.toHOL ⇒ .prop)) :
    HOL.ProofSyntax Symbol (premises supplied)
      (HOL.GuardedRetraction.law (decode supplied) (encode supplied) (representedPredicate supplied predicate)) :=
  HOL.ConstructorPredicateRepresentation.retraction (encode supplied) (decode supplied) predicate (roundtripProof supplied)

theorem representedRetraction_free (supplied : Inputs) (predicate : HOL.ClosedTerm Symbol (supplied.element.toHOL ⇒ .prop)) :
    (representedRetraction supplied predicate).FunctionExtensionalityFree :=
  HOL.ConstructorPredicateRepresentation.retraction_free _ _ _ _ (roundtripProof_free supplied)

local instance : DecidablePred emptyAxiomPolicy := fun _ => isFalse id

@[irreducible,noinline] def compileRoundtrip (supplied : Inputs) :=
  RetainedCompilation.compileWithoutFunctionExtensionality emptyAxiomPolicy (roundtripProof supplied)
    (roundtripProof_free supplied) ReverseTranslation.Naming.empty ("source-inventory-field-roundtrip",0)

@[irreducible,noinline] def compileRepresentedRetraction (supplied : Inputs)
    (predicate : HOL.ClosedTerm Symbol (supplied.element.toHOL ⇒ .prop)) :=
  RetainedCompilation.compileWithoutFunctionExtensionality emptyAxiomPolicy (representedRetraction supplied predicate)
    (representedRetraction_free supplied predicate) ReverseTranslation.Naming.empty ("source-inventory-predicate-retraction",0)

theorem compileRoundtrip_accepted (supplied : Inputs) :
    (ProofSystem.checker emptyAxiomPolicy).check (compileRoundtrip supplied).proof.result
      (compileRoundtrip supplied).proof.certificate = true := (compileRoundtrip supplied).proof.accepted

theorem compileRoundtrip_hypotheses (supplied : Inputs) :
    (compileRoundtrip supplied).proof.result.sequent.hyp =
      ReverseTranslation.reverseHypotheses ReverseTranslation.Naming.empty
        ((premises supplied).map HOL.ImpredicativeConnectives.expand) := (compileRoundtrip supplied).hypotheses_exact

theorem compileRoundtrip_conclusion (supplied : Inputs) :
    (compileRoundtrip supplied).proof.result.sequent.concl =
      ReverseTranslation.reverseCanonical ReverseTranslation.Naming.empty
        (HOL.ImpredicativeConnectives.expand (HOL.ConstructorFieldRepresentation.leftInverse (encode supplied) (decode supplied))) :=
  (compileRoundtrip supplied).conclusion_exact

theorem compileRepresentedRetraction_accepted (supplied : Inputs) (predicate : HOL.ClosedTerm Symbol (supplied.element.toHOL ⇒ .prop)) :
    (ProofSystem.checker emptyAxiomPolicy).check (compileRepresentedRetraction supplied predicate).proof.result
      (compileRepresentedRetraction supplied predicate).proof.certificate = true :=
  (compileRepresentedRetraction supplied predicate).proof.accepted

theorem compileRepresentedRetraction_hypotheses (supplied : Inputs) (predicate : HOL.ClosedTerm Symbol (supplied.element.toHOL ⇒ .prop)) :
    (compileRepresentedRetraction supplied predicate).proof.result.sequent.hyp =
      ReverseTranslation.reverseHypotheses ReverseTranslation.Naming.empty
        ((premises supplied).map HOL.ImpredicativeConnectives.expand) := (compileRepresentedRetraction supplied predicate).hypotheses_exact

theorem compileRepresentedRetraction_conclusion (supplied : Inputs) (predicate : HOL.ClosedTerm Symbol (supplied.element.toHOL ⇒ .prop)) :
    (compileRepresentedRetraction supplied predicate).proof.result.sequent.concl =
      ReverseTranslation.reverseCanonical ReverseTranslation.Naming.empty
        (HOL.ImpredicativeConnectives.expand (HOL.GuardedRetraction.law (decode supplied) (encode supplied)
          (representedPredicate supplied predicate))) := (compileRepresentedRetraction supplied predicate).conclusion_exact

def castNumber {first second payload space : HOL.Ty AtomicTy} (same : first = second)
    (raw : HOL.ClosedTerm Symbol (first ⇒ payload ⇒ (first ⇒ space) ⇒ space)) :
    HOL.ClosedTerm Symbol (second ⇒ payload ⇒ (second ⇒ space) ⇒ space) := same ▸ raw

private theorem castNumber_statement {first second payload space : HOL.Ty AtomicTy} (same : first = second)
    (raw : HOL.ClosedTerm Symbol (first ⇒ payload ⇒ (first ⇒ space) ⇒ space)) :
    HOL.ConstructorInjectivity.statement (castNumber same raw) = HOL.ConstructorInjectivity.statement raw := by
  cases same
  rfl

def vectorFields (operations : RecursiveSpaceSourceReadback.Operations) (element : Ty) : List (List (HOL.Ty AtomicTy)) :=
  HOL.VectorTreeFieldEmbedding.rawSignature operations.number.toHOL element.toHOL

section Admitted
variable {policy : AxiomPolicy} [DecidablePred policy] {before : ProofExecution.Registered.State}
  {operations : RecursiveSpaceSourceReadback.Operations} {parameter : Name}
  (element : Ty)
  (admitted : AdmittedSourcePayloads.Instance policy before operations parameter (vectorFields operations element))
  (numberSame : (AdmittedSourcePayloads.targetOperations operations parameter (vectorFields operations element)).number = operations.number)

def fromAdmitted : Inputs where
  number := operations.number
  element := element
  space := (AdmittedSourcePayloads.targetOperations operations parameter (vectorFields operations element)).space
  fields := vectorFields operations element
  occurrence := HOL.VectorTreeFieldEmbedding.solvedOccurrence
  selected := .vz
  raw := castNumber (congrArg Ty.toHOL numberSame) (AdmittedPrimitiveProfiles.constructor admitted)
  marker := operations.natural.zero
  children := .lam (HOL.weaken (AdmittedSourcePayloads.targetOperations operations parameter (vectorFields operations element)).recursive.bottom)
  fillers := PUnit.unit

theorem fromAdmitted_constructor_statement :
    HOL.ConstructorInjectivity.statement (fromAdmitted element admitted numberSame).raw =
      ConstructorInjectivityProfile.native (AdmittedSourcePayloads.targetOperations operations parameter
        (vectorFields operations element)).recursive :=
  (castNumber_statement _ _).trans (AdmittedPrimitiveProfiles.constructor_statement admitted)

theorem fromAdmitted_payload : payload (fromAdmitted element admitted numberSame) =
    AdmittedSourcePayloads.payload (vectorFields operations element) := rfl

theorem fromAdmitted_premises : premises (fromAdmitted element admitted numberSame) =
    [SourceSelectionProfile.native (AdmittedSourcePayloads.payload (vectorFields operations element)),
      SourceSelectionProfile.native element,
      ConstructorInjectivityProfile.native
        (AdmittedSourcePayloads.targetOperations operations parameter (vectorFields operations element)).recursive] := by
  unfold premises
  rw [fromAdmitted_constructor_statement]
  rfl

def nativeInputs : HOL.VectorTreeFieldEmbedding.Inputs Symbol [] operations.number.toHOL element.toHOL
    (AdmittedSourcePayloads.targetOperations operations parameter (vectorFields operations element)).space.toHOL where
  raw := (fromAdmitted element admitted numberSame).raw
  zero := (fromAdmitted element admitted numberSame).marker
  children := (fromAdmitted element admitted numberSame).children
  payloadSelection := selectPayload (fromAdmitted element admitted numberSame)
  fieldSelection := selectField (fromAdmitted element admitted numberSame)

theorem fromAdmitted_encode : encode (fromAdmitted element admitted numberSame) =
    (nativeInputs element admitted numberSame).encode := rfl
theorem fromAdmitted_decode : decode (fromAdmitted element admitted numberSame) =
    (nativeInputs element admitted numberSame).decode := rfl

end Admitted
#print axioms roundtripProof
#print axioms roundtripProof_free
#print axioms compileRoundtrip_accepted
#print axioms compileRepresentedRetraction_conclusion
#print axioms fromAdmitted_constructor_statement
end Mettapedia.Languages.HOLLight.SourceFiniteConstructorFieldEmbeddingCompilation
