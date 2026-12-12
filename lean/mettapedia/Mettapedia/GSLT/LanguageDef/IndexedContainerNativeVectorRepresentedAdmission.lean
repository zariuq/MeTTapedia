module

public import Mettapedia.GSLT.LanguageDef.IndexedContainerNativeVectorConstructorProgram
public import Mettapedia.GSLT.LanguageDef.IndexedContainerNativeVectorConstructorAdmission
public import Mettapedia.GSLT.LanguageDef.IndexedContainerNativeVectorSourceGuards
public import Mettapedia.Logic.HOL.ConstructorPredicateRepresentation
public import Mettapedia.Logic.HOL.ConstructorPayloadTransport

import all Mettapedia.GSLT.LanguageDef.IndexedContainerNativeVectorConstructorProgram
import all Mettapedia.GSLT.LanguageDef.IndexedContainerNativeVectorConstructorAdmission
import all Mettapedia.GSLT.LanguageDef.IndexedContainerNativeVectorSourceGuards
import all Mettapedia.Logic.HOL.ConstructorPredicateRepresentation
import all Mettapedia.Logic.HOL.ConstructorPayloadTransport
import all Batteries.Data.List.Basic
import all Init.Data.String.Basic
import all Init.Data.String.Defs
import all Init.Data.String.Slice
import all Init.Data.String.Substring
import all Init.Data.String.TakeDrop
import all Init.Data.String.Search
import all Init.Data.String.Modify
import all Init.Data.String.Legacy
import all Init.Data.String.Pattern.Basic
import all Init.Data.String.Pattern.String
import all Init.Data.String.Pattern.Char
import all Init.Data.String.Pattern.Pred
import all Init.Data.String.ToSlice
import all Init.Data.String.Subslice
import all Init.Data.String.FindPos
import all Init.Data.Char.Basic
import all Init.Data.ByteArray.Basic
import all Init.Data.ByteArray.Lex
import all Init.Data.Array.Lex.Basic
import all Init.Data.UInt.Basic
import all Init.Data.String.Compare
import all Init.Data.String.OrderInstances
import all Init.Data.Repr
import all Init.Control.Except
@[expose] public section

/-!
# Original constructor admission with a represented payload predicate

The independent payload type is encoded in the existing recursive carrier.
Its predicate is transported by direct image, retaining the source witness
and its membership. The original five constructor ports, generated shape,
root index and complete child conditions remain unchanged.

The field roundtrip is constructed from the two source selection principles
and the source constructor law. No image condition on an arbitrary predicate
is assumed. Whole-domain guarded uniqueness still requires elimination of
the actual generated admission guard; it is not asserted by this adapter.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Mettapedia.GSLT.LanguageDef.IndexedContainerNativeVectorRepresentedAdmission

open Mettapedia.Logic Mettapedia.Logic.HOL
open IndexedContainerNativeVectorMethodReading (Base Const N E V original constructorCarrier)
open IndexedContainerNativeVectorPositionReading
open IndexedContainerNativeVectorInactivePadding
open IndexedContainerNativeVectorChildGuard
open IndexedContainerNativeVectorChildConditions
open FiniteConstructorEncoding MixedConstructorPayloadMaps

variable {Γ Ξ : Ctx Base} {A : Ty Base} {Δ : List (Formula Const Γ)}

structure Inputs (Γ : Ctx Base) (A : Ty Base) where
  raw : Term Const Γ (ConstructorFieldRepresentation.Raw N A (N ⇒ E) E)
  marker : Term Const Γ N
  branches : Term Const Γ (N ⇒ E)
  payloadSelection : Term Const Γ (SelectionProofs.Selection (Payload N A))
  fieldSelection : Term Const Γ (SelectionProofs.Selection A)

namespace Inputs

def encode (supplied : Inputs Γ A) : Term Const Γ (A ⇒ E) :=
  ConstructorFieldRepresentation.embedding supplied.raw supplied.marker supplied.branches

def decode (supplied : Inputs Γ A) : Term Const Γ (E ⇒ A) :=
  ConstructorFieldRepresentation.decoder supplied.raw supplied.payloadSelection supplied.fieldSelection

def payload (supplied : Inputs Γ A) (source : Term Const Γ (A ⇒ .prop)) : Term Const Γ (E ⇒ .prop) :=
  ConstructorPredicateRepresentation.lift supplied.encode source

def construct (supplied : Inputs Γ A) : Term Const Γ IndexedContainerNativeVectorConstructorProgram.RawConstructor :=
  ConstructorPayloadTransport.constructor supplied.raw supplied.decode

def substitute (supplied : Inputs Γ A) (images : Subst Const Γ Ξ) : Inputs Ξ A where
  raw := HOL.subst images supplied.raw
  marker := HOL.subst images supplied.marker
  branches := HOL.subst images supplied.branches
  payloadSelection := HOL.subst images supplied.payloadSelection
  fieldSelection := HOL.subst images supplied.fieldSelection

@[simp] theorem encode_subst (supplied : Inputs Γ A) (images : Subst Const Γ Ξ) :
    HOL.subst images supplied.encode = (supplied.substitute images).encode :=
  ConstructorFieldRepresentation.embedding_subst images supplied.raw supplied.marker supplied.branches

@[simp] theorem decode_subst (supplied : Inputs Γ A) (images : Subst Const Γ Ξ) :
    HOL.subst images supplied.decode = (supplied.substitute images).decode :=
  ConstructorFieldRepresentation.decoder_subst images supplied.raw supplied.payloadSelection supplied.fieldSelection

@[simp] theorem payload_subst (supplied : Inputs Γ A) (source : Term Const Γ (A ⇒ .prop))
    (images : Subst Const Γ Ξ) :
    HOL.subst images (supplied.payload source) = (supplied.substitute images).payload (HOL.subst images source) := by
  rw [payload, ConstructorPredicateRepresentation.lift_subst, encode_subst]
  rfl

@[simp] theorem construct_subst (supplied : Inputs Γ A) (images : Subst Const Γ Ξ) :
    HOL.subst images supplied.construct = (supplied.substitute images).construct := by
  rw [construct, ConstructorPayloadTransport.constructor,
    CurriedPredicates.abstractFields_subst _ _ _ (ConstructorPayloadTransport.body_natural supplied.raw supplied.decode)]
  change CurriedPredicates.abstractFields [N,Payload N E,N ⇒ E] _ =
    CurriedPredicates.abstractFields [N,Payload N E,N ⇒ E] _
  apply congrArg (CurriedPredicates.abstractFields [N,Payload N E,N ⇒ E])
  funext laterContext later arguments
  simp only [ConstructorPayloadTransport.body, ConstructorPayloadTransport.value,
    ConstructorProjections.apply, substitute, decode, ConstructorFieldRepresentation.decoder_subst,
    HOL.subst_comp]
  rfl

def fieldInjectivity (supplied : Inputs Γ A)
    (sourceLaw : ProofSyntax Const Δ (ConstructorInjectivity.statement supplied.raw)) :
    ProofSyntax Const Δ (ConstructorProjections.fieldInjective supplied.raw) :=
  .impE (ConstructorInjectivity.fields supplied.raw) sourceLaw

theorem fieldInjectivity_free (supplied : Inputs Γ A)
    (sourceLaw : ProofSyntax Const Δ (ConstructorInjectivity.statement supplied.raw))
    (free : sourceLaw.FunctionExtensionalityFree) : (supplied.fieldInjectivity sourceLaw).FunctionExtensionalityFree :=
  ⟨ConstructorInjectivity.fields_free _,free⟩

def roundtrip (supplied : Inputs Γ A)
    (payloadChoice : ProofSyntax Const Δ (SelectionProofs.principle supplied.payloadSelection))
    (fieldChoice : ProofSyntax Const Δ (SelectionProofs.principle supplied.fieldSelection))
    (sourceLaw : ProofSyntax Const Δ (ConstructorInjectivity.statement supplied.raw)) :
    ProofSyntax Const Δ (ConstructorFieldRepresentation.leftInverse supplied.encode supplied.decode) :=
  ConstructorFieldRepresentation.roundtrip_law supplied.raw supplied.marker supplied.branches
    supplied.payloadSelection supplied.fieldSelection payloadChoice fieldChoice (supplied.fieldInjectivity sourceLaw)

theorem roundtrip_free (supplied : Inputs Γ A)
    (payloadChoice : ProofSyntax Const Δ (SelectionProofs.principle supplied.payloadSelection))
    (fieldChoice : ProofSyntax Const Δ (SelectionProofs.principle supplied.fieldSelection))
    (sourceLaw : ProofSyntax Const Δ (ConstructorInjectivity.statement supplied.raw))
    (payloadFree : payloadChoice.FunctionExtensionalityFree) (fieldFree : fieldChoice.FunctionExtensionalityFree)
    (sourceFree : sourceLaw.FunctionExtensionalityFree) :
    (supplied.roundtrip payloadChoice fieldChoice sourceLaw).FunctionExtensionalityFree :=
  ConstructorFieldRepresentation.roundtrip_law_free _ _ _ _ _ _ _ _ payloadFree fieldFree
    (supplied.fieldInjectivity_free sourceLaw sourceFree)

def retraction (supplied : Inputs Γ A) (source : Term Const Γ (A ⇒ .prop))
    (payloadChoice : ProofSyntax Const Δ (SelectionProofs.principle supplied.payloadSelection))
    (fieldChoice : ProofSyntax Const Δ (SelectionProofs.principle supplied.fieldSelection))
    (sourceLaw : ProofSyntax Const Δ (ConstructorInjectivity.statement supplied.raw)) :
    ProofSyntax Const Δ (GuardedRetraction.law supplied.decode supplied.encode (supplied.payload source)) :=
  ConstructorPredicateRepresentation.retraction supplied.encode supplied.decode source
    (supplied.roundtrip payloadChoice fieldChoice sourceLaw)

theorem retraction_free (supplied : Inputs Γ A) (source : Term Const Γ (A ⇒ .prop))
    (payloadChoice : ProofSyntax Const Δ (SelectionProofs.principle supplied.payloadSelection))
    (fieldChoice : ProofSyntax Const Δ (SelectionProofs.principle supplied.fieldSelection))
    (sourceLaw : ProofSyntax Const Δ (ConstructorInjectivity.statement supplied.raw))
    (payloadFree : payloadChoice.FunctionExtensionalityFree) (fieldFree : fieldChoice.FunctionExtensionalityFree)
    (sourceFree : sourceLaw.FunctionExtensionalityFree) :
    (supplied.retraction source payloadChoice fieldChoice sourceLaw).FunctionExtensionalityFree :=
  ConstructorPredicateRepresentation.retraction_free _ _ _ _
    (supplied.roundtrip_free payloadChoice fieldChoice sourceLaw payloadFree fieldFree sourceFree)

def sourceImage (supplied : Inputs Γ A) (source : Term Const Γ (A ⇒ .prop)) (stored : Term Const Γ E)
    (member : ProofSyntax Const Δ (.app (supplied.payload source) stored)) :
    ProofSyntax Const Δ (.app (ConstructorFieldRepresentation.image supplied.encode) stored) :=
  ConstructorPredicateRepresentation.forget supplied.encode source stored member

theorem sourceImage_free (supplied : Inputs Γ A) (source : Term Const Γ (A ⇒ .prop)) (stored : Term Const Γ E)
    (member : ProofSyntax Const Δ (.app (supplied.payload source) stored)) (free : member.FunctionExtensionalityFree) :
    (supplied.sourceImage source stored member).FunctionExtensionalityFree :=
  ConstructorPredicateRepresentation.forget_free _ _ _ _ free

def allowed (supplied : Inputs Γ A) (source : Term Const Γ (A ⇒ .prop))
    (length : Term Const Γ N) (field : Term Const Γ A)
    (member : ProofSyntax Const Δ (.app source field)) :
    ProofSyntax Const Δ (sourceAllowed (supplied.payload source) length (.app supplied.encode field)
      (weakenCtx Γ original.zero)) :=
  IndexedContainerNativeVectorSourceGuards.allowedOfTag (supplied.payload source) length (.app supplied.encode field)
    (ConstructorPredicateRepresentation.introduce supplied.encode source field member)

theorem allowed_free (supplied : Inputs Γ A) (source : Term Const Γ (A ⇒ .prop))
    (length : Term Const Γ N) (field : Term Const Γ A)
    (member : ProofSyntax Const Δ (.app source field)) (free : member.FunctionExtensionalityFree) :
    (supplied.allowed source length field member).FunctionExtensionalityFree :=
  IndexedContainerNativeVectorSourceGuards.allowedOfTag_free _ _ _ _
    (ConstructorPredicateRepresentation.introduce_free _ _ _ _ free)

end Inputs

variable (elementSelection : ClosedTerm Const (SelectionProofs.Selection (N ⇒ E)))
    (arraySelection : ClosedTerm Const (SelectionProofs.Selection (N ⇒ V ⇒ N ⇒ E)))
    (supplied : Inputs Γ A) (source : Term Const Γ (A ⇒ .prop)) (bottom : Term Const Γ E)

def program : Term Const Γ constructorCarrier :=
  IndexedContainerNativeVectorConstructorProgram.program elementSelection arraySelection
    (supplied.payload source) supplied.construct bottom

theorem program_subst (images : Subst Const Γ Ξ) :
    HOL.subst images (program elementSelection arraySelection supplied source bottom) =
      program elementSelection arraySelection (supplied.substitute images) (HOL.subst images source)
        (HOL.subst images bottom) := by
  rw [program, IndexedContainerNativeVectorConstructorProgram.program_subst,
    Inputs.payload_subst, Inputs.construct_subst]
  rfl

variable (length : Term Const Γ N) (before : Term Const Γ E) (field : Term Const Γ A)
    (vector : Term Const Γ V) (after : Term Const Γ E)

def computation : ProofSyntax Const Δ (.eq
    (IndexedContainerNativeVectorConstructorProgram.applySource
      (program elementSelection arraySelection supplied source bottom) length before (.app supplied.encode field) vector after)
    (IndexedContainerNativeVectorConstructorProgram.constructed elementSelection arraySelection
      (supplied.payload source) supplied.construct bottom length before (.app supplied.encode field) vector after)) :=
  IndexedContainerNativeVectorConstructorProgram.computation elementSelection arraySelection
    (supplied.payload source) supplied.construct bottom length before (.app supplied.encode field) vector after

theorem computation_free :
    (computation (Δ := Δ) elementSelection arraySelection supplied source bottom length before field vector after).FunctionExtensionalityFree :=
  IndexedContainerNativeVectorConstructorProgram.computation_free _ _ _ _ _ _ _ _ _ _

def rootIndex (member : ProofSyntax Const Δ (.app source field)) :
    ProofSyntax Const Δ ((constructors (supplied.payload source)).rootIndex supplied.construct
      (IndexedContainerNativeVectorConstructorProgram.constructed elementSelection arraySelection
        (supplied.payload source) supplied.construct bottom length before (.app supplied.encode field) vector after) .top) :=
  IndexedContainerNativeVectorConstructorProgram.rootIndex elementSelection arraySelection
    (supplied.payload source) supplied.construct bottom length before (.app supplied.encode field) vector after
    (supplied.allowed source length field member)

theorem rootIndex_free (member : ProofSyntax Const Δ (.app source field))
    (free : member.FunctionExtensionalityFree) :
    (rootIndex elementSelection arraySelection supplied source bottom length before field vector after member).FunctionExtensionalityFree :=
  IndexedContainerNativeVectorConstructorProgram.rootIndex_free _ _ _ _ _ _ _ _ _ _ _
    (supplied.allowed_free source length field member free)

def programRootIndex (member : ProofSyntax Const Δ (.app source field)) :
    ProofSyntax Const Δ ((constructors (supplied.payload source)).rootIndex supplied.construct
      (IndexedContainerNativeVectorConstructorProgram.applySource
        (program elementSelection arraySelection supplied source bottom)
        length before (.app supplied.encode field) vector after) .top) := by
  let inventory := constructors (supplied.payload source)
  let point := IndexedContainerNativeVectorConstructorProgram.applySource
    (program elementSelection arraySelection supplied source bottom)
    length before (.app supplied.encode field) vector after
  let constructed := IndexedContainerNativeVectorConstructorProgram.constructed elementSelection arraySelection
    (supplied.payload source) supplied.construct bottom length before (.app supplied.encode field) vector after
  have body : ProofSyntax Const Δ (.app (inventory.rootAt supplied.construct .top) constructed) :=
    inventory.rootAt_intro supplied.construct .top constructed
      (rootIndex elementSelection arraySelection supplied source bottom length before field vector after member)
  have moved : ProofSyntax Const Δ (.app (inventory.rootAt supplied.construct .top) point) :=
    .impE (.eqPropER (.eqAppArg (inventory.rootAt supplied.construct .top)
      (computation elementSelection arraySelection supplied source bottom length before field vector after))) body
  exact inventory.rootAt_elim supplied.construct .top point moved

theorem programRootIndex_free (member : ProofSyntax Const Δ (.app source field))
    (free : member.FunctionExtensionalityFree) :
    (programRootIndex elementSelection arraySelection supplied source bottom length before field vector after member).FunctionExtensionalityFree := by
  unfold programRootIndex
  apply IndexedConstructorGuards.ConstructorPrograms.rootAt_elim_free
  constructor
  · exact computation_free _ _ _ _ _ _ _ _ _ _
  · apply IndexedConstructorGuards.ConstructorPrograms.rootAt_intro_free
    exact rootIndex_free _ _ _ _ _ _ _ _ _ _ _ free

variable (elements : Term Const Γ (E ⇒ .prop))

def admission (member : ProofSyntax Const Δ (.app source field))
    (premises : (arrayOperations elementSelection arraySelection).ComputationPremises Δ)
    (arithmetic : SuccessorOrder.PeanoEvidence original.successor original.zero Δ)
    (beforeMember : ProofSyntax Const Δ (.app (joint (supplied.payload source) elements supplied.construct) before))
    (vectorMember : ProofSyntax Const Δ ((arrayOperations elementSelection arraySelection).toSignature.member
      (joint (supplied.payload source) elements supplied.construct) length vector))
    (afterMember : ProofSyntax Const Δ (.app (joint (supplied.payload source) elements supplied.construct) after)) :
    ProofSyntax Const Δ (GuardedConstructorProjections.admitted
      (IndexedContainerNativeVectorConstructorAdmission.domain (supplied.payload source) supplied.construct bottom)
      (numeral Γ 0) (encoded (supplied.payload source) length (.app supplied.encode field) (weakenCtx Γ original.zero))
      ((arrayOperations elementSelection arraySelection).mixed length before vector after bottom)) :=
  IndexedContainerNativeVectorConstructorAdmission.sourceAdmission (supplied.payload source) supplied.construct bottom elements
    length (.app supplied.encode field) (weakenCtx Γ original.zero)
    ((arrayOperations elementSelection arraySelection).mixed length before vector after bottom)
    (supplied.allowed source length field member)
    (sourceChildConditions elementSelection arraySelection (supplied.payload source) elements supplied.construct
      length (.app supplied.encode field) before vector after bottom (weakenCtx Γ original.zero)
      (supplied.allowed source length field member) premises arithmetic beforeMember vectorMember afterMember)

theorem admission_free (member : ProofSyntax Const Δ (.app source field))
    (premises : (arrayOperations elementSelection arraySelection).ComputationPremises Δ)
    (arithmetic : SuccessorOrder.PeanoEvidence original.successor original.zero Δ)
    (beforeMember : ProofSyntax Const Δ (.app (joint (supplied.payload source) elements supplied.construct) before))
    (vectorMember : ProofSyntax Const Δ ((arrayOperations elementSelection arraySelection).toSignature.member
      (joint (supplied.payload source) elements supplied.construct) length vector))
    (afterMember : ProofSyntax Const Δ (.app (joint (supplied.payload source) elements supplied.construct) after))
    (memberFree : member.FunctionExtensionalityFree) (premisesFree : premises.FunctionExtensionalityFree)
    (arithmeticFree : arithmetic.Free) (beforeFree : beforeMember.FunctionExtensionalityFree)
    (vectorFree : vectorMember.FunctionExtensionalityFree) (afterFree : afterMember.FunctionExtensionalityFree) :
    (admission elementSelection arraySelection supplied source bottom length before field vector after elements
      member premises arithmetic beforeMember vectorMember afterMember).FunctionExtensionalityFree :=
  IndexedContainerNativeVectorConstructorAdmission.sourceAdmission_free
    (supplied.payload source) supplied.construct bottom elements length (.app supplied.encode field)
    (weakenCtx Γ original.zero) ((arrayOperations elementSelection arraySelection).mixed length before vector after bottom)
    (supplied.allowed source length field member)
    (sourceChildConditions elementSelection arraySelection (supplied.payload source) elements supplied.construct
      length (.app supplied.encode field) before vector after bottom (weakenCtx Γ original.zero)
      (supplied.allowed source length field member) premises arithmetic beforeMember vectorMember afterMember)
    (supplied.allowed_free source length field member memberFree)
    (sourceChildConditions_free elementSelection arraySelection (supplied.payload source) elements supplied.construct
      length (.app supplied.encode field) before vector after bottom (weakenCtx Γ original.zero)
      (supplied.allowed source length field member) premises arithmetic beforeMember vectorMember afterMember
      (supplied.allowed_free source length field member memberFree) premisesFree arithmeticFree
      beforeFree vectorFree afterFree)

#print axioms Inputs.roundtrip
#print axioms Inputs.retraction
#print axioms Inputs.allowed
#print axioms program_subst
#print axioms rootIndex
#print axioms programRootIndex
#print axioms admission
#print axioms admission_free

namespace Controls

def padding : ClosedTerm Const E := IndexedContainerNativeVectorMethodReading.parameter 53 E

def inputs : Inputs [] N where
  raw := IndexedContainerNativeVectorMethodReading.parameter 50 _
  marker := original.zero
  branches := .lam (weaken padding)
  payloadSelection := IndexedContainerNativeVectorMethodReading.parameter 51 _
  fieldSelection := IndexedContainerNativeVectorMethodReading.parameter 52 _

def sourceZero : ClosedTerm Const (N ⇒ .prop) := .lam (.eq (.var .vz) (weaken original.zero))

def sourceZeroMember : ProofSyntax Const [] (.app sourceZero original.zero) := by
  apply ProofSyntax.impE (.eqPropER (.beta original.zero (.eq (.var .vz) (weaken original.zero))))
  apply ProofSyntax.castIndices rfl ?_ (.eqRefl original.zero)
  simp only [instantiate, HOL.subst, Subst.single, PredicateFixedPoint.subst_single_weaken]

theorem sourceZeroMember_free : sourceZeroMember.FunctionExtensionalityFree := by
  unfold sourceZeroMember
  exact ⟨True.intro,(ProofSyntax.functionExtensionalityFree_castIndices _ _ _).mpr True.intro⟩

def sourceAllowed := inputs.allowed sourceZero original.zero original.zero sourceZeroMember

theorem sourceAllowed_free : sourceAllowed.FunctionExtensionalityFree :=
  inputs.allowed_free sourceZero original.zero original.zero sourceZeroMember sourceZeroMember_free

def elementChoice : ClosedTerm Const (SelectionProofs.Selection (N ⇒ E)) :=
  IndexedContainerNativeVectorMethodReading.parameter 54 _
def arrayChoice : ClosedTerm Const (SelectionProofs.Selection (N ⇒ V ⇒ N ⇒ E)) :=
  IndexedContainerNativeVectorMethodReading.parameter 55 _

def originalProgramRoot := programRootIndex elementChoice arrayChoice inputs sourceZero padding
  original.zero padding original.zero original.nil padding sourceZeroMember

theorem originalProgramRoot_free : originalProgramRoot.FunctionExtensionalityFree :=
  programRootIndex_free _ _ _ _ _ _ _ _ _ _ _ sourceZeroMember_free

def providerPremises : List (ClosedFormula Const) := [
  SelectionProofs.principle inputs.payloadSelection,
  SelectionProofs.principle inputs.fieldSelection,
  ConstructorInjectivity.statement inputs.raw]

def representedRetraction : ProofSyntax Const providerPremises
    (GuardedRetraction.law inputs.decode inputs.encode (inputs.payload sourceZero)) :=
  inputs.retraction sourceZero (.hyp ⟨0,by decide⟩) (.hyp ⟨1,by decide⟩) (.hyp ⟨2,by decide⟩)

theorem representedRetraction_free : representedRetraction.FunctionExtensionalityFree :=
  inputs.retraction_free sourceZero _ _ _ True.intro True.intro True.intro

#print axioms sourceAllowed
#print axioms originalProgramRoot
#print axioms representedRetraction
#print axioms representedRetraction_free

end Controls

end Mettapedia.GSLT.LanguageDef.IndexedContainerNativeVectorRepresentedAdmission

end
