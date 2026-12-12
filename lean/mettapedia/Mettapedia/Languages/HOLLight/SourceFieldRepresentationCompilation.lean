module

public import Mettapedia.Languages.HOLLight.SourceSelectionProfile
public import Mettapedia.Languages.HOLLight.AdmittedPrimitiveProfiles
public import Mettapedia.Languages.HOLLight.RetainedCompilation
public import Mettapedia.Logic.HOL.RepresentedConstructorReflection
public import Mettapedia.Logic.HOL.ConstructorPredicateRepresentation

/-!
# Field recovery compiled against the exact source provider statements

The constructor, marker and branches are explicit source terms. The three
premises are the actual source selection instances and full constructor law.
Retained recovery derives field injectivity from that full law and uses the
constructed decoder. Applying the compiled theorems to cache entries remains
an explicit primitive discharge operation.
-/


@[expose] public section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace Mettapedia.Languages.HOLLight.SourceFieldRepresentationCompilation
open Mettapedia.Logic Mettapedia.Languages.OpenTheory HOL
open HOL.ConstructorFieldRepresentation HOL.MixedConstructorPayloadMaps

structure Inputs where
  number : Ty
  element : Ty
  space : Ty
  raw : HOL.ClosedTerm Symbol (Raw number.toHOL element.toHOL (number.toHOL ⇒ space.toHOL) space.toHOL)
  marker : HOL.ClosedTerm Symbol number.toHOL
  branches : HOL.ClosedTerm Symbol (number.toHOL ⇒ space.toHOL)

def fields (supplied : Inputs) := [[supplied.number.toHOL,supplied.element.toHOL,supplied.number.toHOL]]
def payload (supplied : Inputs) := AdmittedSourcePayloads.payload (fields supplied)

def castSelection {first second : HOL.Ty AtomicTy} (same : first = second)
    (operation : HOL.ClosedTerm Symbol (SelectionProofs.Selection first)) :
    HOL.ClosedTerm Symbol (SelectionProofs.Selection second) := same ▸ operation

private theorem castSelection_principle {first second : HOL.Ty AtomicTy} (same : first = second)
    (operation : HOL.ClosedTerm Symbol (SelectionProofs.Selection first)) :
    SelectionProofs.principle (castSelection same operation) = SelectionProofs.principle operation := by
  cases same
  rfl

def selectPayload (supplied : Inputs) : HOL.ClosedTerm Symbol (SelectionProofs.Selection (Payload supplied.number.toHOL supplied.element.toHOL)) :=
  castSelection (AdmittedSourcePayloads.payload_toHOL (fields supplied)) (SourceSelectionProfile.selection (payload supplied))
def selectField (supplied : Inputs) := SourceSelectionProfile.selection supplied.element
def encode (supplied : Inputs) := embedding supplied.raw supplied.marker supplied.branches
def decode (supplied : Inputs) := decoder supplied.raw (selectPayload supplied) (selectField supplied)

theorem payload_selection_statement (supplied : Inputs) :
    SelectionProofs.principle (selectPayload supplied) = SourceSelectionProfile.native (payload supplied) :=
  (castSelection_principle _ _).trans (SourceSelectionProfile.native_is_principle _).symm

def premises (supplied : Inputs) : List (HOL.ClosedFormula Symbol) := [
  SourceSelectionProfile.native (payload supplied),SourceSelectionProfile.native supplied.element,
  ConstructorInjectivity.statement supplied.raw]

def payloadProof (supplied : Inputs) : HOL.ProofSyntax Symbol (premises supplied) (SelectionProofs.principle (selectPayload supplied)) :=
  .castIndices rfl (payload_selection_statement supplied).symm (.hyp ⟨0,by simp [premises]⟩)
def fieldProof (supplied : Inputs) : HOL.ProofSyntax Symbol (premises supplied) (SelectionProofs.principle (selectField supplied)) :=
  .castIndices rfl (SourceSelectionProfile.native_is_principle supplied.element) (.hyp ⟨1,by simp [premises]⟩)
def constructorProof (supplied : Inputs) : HOL.ProofSyntax Symbol (premises supplied) (ConstructorProjections.fieldInjective supplied.raw) :=
  .impE (ConstructorInjectivity.fields supplied.raw) (.hyp ⟨2,by simp [premises]⟩)

theorem payloadProof_free (supplied : Inputs) : (payloadProof supplied).FunctionExtensionalityFree :=
  (ProofSyntax.functionExtensionalityFree_castIndices _ _ _).mpr True.intro
theorem fieldProof_free (supplied : Inputs) : (fieldProof supplied).FunctionExtensionalityFree :=
  (ProofSyntax.functionExtensionalityFree_castIndices _ _ _).mpr True.intro
theorem constructorProof_free (supplied : Inputs) : (constructorProof supplied).FunctionExtensionalityFree :=
  ⟨ConstructorInjectivity.fields_free _,True.intro⟩

def roundtripProof (supplied : Inputs) : HOL.ProofSyntax Symbol (premises supplied) (leftInverse (encode supplied) (decode supplied)) :=
  roundtrip_law supplied.raw supplied.marker supplied.branches (selectPayload supplied) (selectField supplied)
    (payloadProof supplied) (fieldProof supplied) (constructorProof supplied)
theorem roundtripProof_free (supplied : Inputs) : (roundtripProof supplied).FunctionExtensionalityFree :=
  roundtrip_law_free _ _ _ _ _ _ _ _ (payloadProof_free supplied) (fieldProof_free supplied) (constructorProof_free supplied)

def retractionProof (supplied : Inputs) : HOL.ProofSyntax Symbol (premises supplied)
    (GuardedRetraction.law (decode supplied) (encode supplied) (image (encode supplied))) :=
  RepresentedConstructorReflection.fieldLaw supplied.raw supplied.marker supplied.branches (selectPayload supplied) (selectField supplied)
    (payloadProof supplied) (fieldProof supplied) (constructorProof supplied)
theorem retractionProof_free (supplied : Inputs) : (retractionProof supplied).FunctionExtensionalityFree :=
  RepresentedConstructorReflection.fieldLaw_free _ _ _ _ _ _ _ _
    (payloadProof_free supplied) (fieldProof_free supplied) (constructorProof_free supplied)

local instance : DecidablePred emptyAxiomPolicy := fun _ => isFalse id
@[irreducible,noinline] def compileRoundtrip (supplied : Inputs) :=
  RetainedCompilation.compileWithoutFunctionExtensionality emptyAxiomPolicy (roundtripProof supplied)
    (roundtripProof_free supplied) ReverseTranslation.Naming.empty ("source-field-roundtrip",0)
@[irreducible,noinline] def compileRetraction (supplied : Inputs) :=
  RetainedCompilation.compileWithoutFunctionExtensionality emptyAxiomPolicy (retractionProof supplied)
    (retractionProof_free supplied) ReverseTranslation.Naming.empty ("source-field-retraction",0)

theorem compileRoundtrip_accepted (supplied : Inputs) :
    (ProofSystem.checker emptyAxiomPolicy).check (compileRoundtrip supplied).proof.result
      (compileRoundtrip supplied).proof.certificate = true := (compileRoundtrip supplied).proof.accepted
theorem compileRetraction_accepted (supplied : Inputs) :
    (ProofSystem.checker emptyAxiomPolicy).check (compileRetraction supplied).proof.result
      (compileRetraction supplied).proof.certificate = true := (compileRetraction supplied).proof.accepted

/-- Transport the caller's predicate together with its field values. -/
def representedPredicate (supplied : Inputs)
    (predicate : HOL.ClosedTerm Symbol (supplied.element.toHOL ⇒ .prop)) :=
  ConstructorPredicateRepresentation.lift (encode supplied) predicate

def predicateAt (supplied : Inputs) (predicate : HOL.ClosedTerm Symbol (supplied.element.toHOL ⇒ .prop))
    (field : HOL.ClosedTerm Symbol supplied.element.toHOL) :
    HOL.ProofSyntax Symbol (premises supplied)
      (.eq (.app (representedPredicate supplied predicate) (.app (encode supplied) field)) (.app predicate field)) :=
  ConstructorPredicateRepresentation.atEncoded (encode supplied) (decode supplied) predicate field (roundtripProof supplied)

theorem predicateAt_free (supplied : Inputs) (predicate : HOL.ClosedTerm Symbol (supplied.element.toHOL ⇒ .prop))
    (field : HOL.ClosedTerm Symbol supplied.element.toHOL) : (predicateAt supplied predicate field).FunctionExtensionalityFree :=
  ConstructorPredicateRepresentation.atEncoded_free _ _ _ _ _ (roundtripProof_free supplied)

def representedRetraction (supplied : Inputs) (predicate : HOL.ClosedTerm Symbol (supplied.element.toHOL ⇒ .prop)) :
    HOL.ProofSyntax Symbol (premises supplied)
      (GuardedRetraction.law (decode supplied) (encode supplied) (representedPredicate supplied predicate)) :=
  ConstructorPredicateRepresentation.retraction (encode supplied) (decode supplied) predicate (roundtripProof supplied)

theorem representedRetraction_free (supplied : Inputs) (predicate : HOL.ClosedTerm Symbol (supplied.element.toHOL ⇒ .prop)) :
    (representedRetraction supplied predicate).FunctionExtensionalityFree :=
  ConstructorPredicateRepresentation.retraction_free _ _ _ _ (roundtripProof_free supplied)

@[irreducible,noinline] def compilePredicateAt (supplied : Inputs)
    (predicate : HOL.ClosedTerm Symbol (supplied.element.toHOL ⇒ .prop)) (field : HOL.ClosedTerm Symbol supplied.element.toHOL) :=
  RetainedCompilation.compileWithoutFunctionExtensionality emptyAxiomPolicy (predicateAt supplied predicate field)
    (predicateAt_free supplied predicate field) ReverseTranslation.Naming.empty ("source-predicate-at-encoded",0)

@[irreducible,noinline] def compileRepresentedRetraction (supplied : Inputs)
    (predicate : HOL.ClosedTerm Symbol (supplied.element.toHOL ⇒ .prop)) :=
  RetainedCompilation.compileWithoutFunctionExtensionality emptyAxiomPolicy (representedRetraction supplied predicate)
    (representedRetraction_free supplied predicate) ReverseTranslation.Naming.empty ("source-represented-predicate-retraction",0)

def castNumber {first second payload space : HOL.Ty AtomicTy} (same : first = second)
    (raw : HOL.ClosedTerm Symbol (first ⇒ payload ⇒ (first ⇒ space) ⇒ space)) :
    HOL.ClosedTerm Symbol (second ⇒ payload ⇒ (second ⇒ space) ⇒ space) := same ▸ raw

private theorem castNumber_statement {first second payload space : HOL.Ty AtomicTy} (same : first = second)
    (raw : HOL.ClosedTerm Symbol (first ⇒ payload ⇒ (first ⇒ space) ⇒ space)) :
    ConstructorInjectivity.statement (castNumber same raw) = ConstructorInjectivity.statement raw := by
  cases same
  rfl

section Admitted
variable {policy : AxiomPolicy} [DecidablePred policy]
    {before : ProofExecution.Registered.State} {operations : RecursiveSpaceSourceReadback.Operations}
    {parameter : Name} (element : Ty)
    (admitted : AdmittedSourcePayloads.Instance policy before operations parameter
      [[operations.number.toHOL,element.toHOL,operations.number.toHOL]])
    (numberSame : (AdmittedSourcePayloads.targetOperations operations parameter
      [[operations.number.toHOL,element.toHOL,operations.number.toHOL]]).number = operations.number)

/-- The constructor is the exact admitted source instance, the marker retains
the source numeral wrapper, and branches use the actual source bottom. The
number agreement is a checked equality of source types, not a logical law. -/
def fromAdmitted : Inputs where
  number := operations.number
  element := element
  space := (AdmittedSourcePayloads.targetOperations operations parameter
    [[operations.number.toHOL,element.toHOL,operations.number.toHOL]]).space
  raw := castNumber (congrArg Ty.toHOL numberSame)
    (AdmittedPrimitiveProfiles.constructor admitted)
  marker := operations.natural.zero
  branches := .lam (weaken (AdmittedSourcePayloads.targetOperations operations parameter
    [[operations.number.toHOL,element.toHOL,operations.number.toHOL]]).recursive.bottom)

theorem fromAdmitted_constructor_statement :
    ConstructorInjectivity.statement (fromAdmitted element admitted numberSame).raw =
      ConstructorInjectivityProfile.native (AdmittedSourcePayloads.targetOperations operations parameter
        [[operations.number.toHOL,element.toHOL,operations.number.toHOL]]).recursive :=
  (castNumber_statement _ _).trans (AdmittedPrimitiveProfiles.constructor_statement admitted)

theorem fromAdmitted_payload : payload (fromAdmitted element admitted numberSame) =
    AdmittedSourcePayloads.payload [[operations.number.toHOL,element.toHOL,operations.number.toHOL]] := rfl
end Admitted

#print axioms retractionProof
#print axioms retractionProof_free
#print axioms compileRetraction_accepted
#print axioms fromAdmitted_constructor_statement
end Mettapedia.Languages.HOLLight.SourceFieldRepresentationCompilation
