module

public import Mettapedia.GSLT.LanguageDef.IndexedVectorTreeStoredFieldGuards
public import Mettapedia.Logic.HOL.ConstructorArgumentMap
public import Mettapedia.Logic.HOL.ConstructorGuardSubstitution
public import Mettapedia.Logic.HOL.ContextualConstructorAdmissionTransport
public import Mettapedia.Logic.HOL.ConstructorAdmissionGuardTransport

/-!
# Recovery for the complete parsed stored Vector-tree constructor

The stored constructor lowers the complete solved/branch payload to the raw
signature. Its admission comes from the actual parsed field and position
programs. Original shape and padding evidence expose the payload guard;
primitive field recovery then fixes the whole admitted payload.
-/


@[expose] public section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace Mettapedia.GSLT.LanguageDef.IndexedVectorTreeStoredConstructorRecovery
open Mettapedia.Logic Mettapedia.Logic.HOL
open FiniteConstructorEncoding IndexedConstructorGuards
universe u v
variable {Base : Type u} {Const : Ty Base → Type v} {Γ Ξ : Ctx Base}
  {N A E : Ty Base} {Δ : List (Formula Const Γ)}

def storedConstructor (supplied : VectorTreeFieldEmbedding.Inputs Const Γ N A E) :
    Term Const Γ (N ⇒ payloadType (VectorTreeFieldEmbedding.storedSignature N E) ⇒ (N ⇒ E) ⇒ E) :=
  ConstructorArgumentMap.constructor supplied.raw (VectorTreePayloadMaps.lowerProgram supplied)

theorem storedConstructor_subst (supplied : VectorTreeFieldEmbedding.Inputs Const Γ N A E)
    (images : Subst Const Γ Ξ) :
    HOL.subst images (storedConstructor supplied) = storedConstructor (supplied.substitute images) := by
  rw [storedConstructor,ConstructorArgumentMap.constructor_subst,VectorTreePayloadMaps.lowerProgram_subst]
  rfl

def positions (supplied : VectorTreeFieldEmbedding.Inputs Const Γ N A E)
    (source : Term Const Γ (A ⇒ .prop)) (numbers : Term Const Γ (N ⇒ .prop))
    (zero one : ClosedTerm Const N) (successor : ClosedTerm Const (N ⇒ N)) (tags : Nat → Term Const Γ N) :
    PositionPrograms (IndexedVectorTreeStoredFieldGuards.inventory supplied source numbers zero one tags) :=
  (IndexedVectorTreeStoredFieldGuards.guards supplied source numbers zero one).positions IndexedVectorTreeStoredFieldGuards.codes Subst.id tags zero successor

def recursiveSignature (supplied : VectorTreeFieldEmbedding.Inputs Const Γ N A E)
    (source : Term Const Γ (A ⇒ .prop)) (numbers : Term Const Γ (N ⇒ .prop))
    (zero one : ClosedTerm Const N) (successor : ClosedTerm Const (N ⇒ N)) (tags : Nat → Term Const Γ N)
    (bottom : Term Const Γ E) : RecursiveSpacePredicate.Contextual Const Γ :=
  (positions supplied source numbers zero one successor tags).contextual bottom (storedConstructor supplied)

def domain (supplied : VectorTreeFieldEmbedding.Inputs Const Γ N A E)
    (source : Term Const Γ (A ⇒ .prop)) (numbers : Term Const Γ (N ⇒ .prop))
    (zero one : ClosedTerm Const N) (successor : ClosedTerm Const (N ⇒ N)) (tags : Nat → Term Const Γ N)
    (bottom : Term Const Γ E) :
    Term Const Γ (GuardedConstructorProjections.Admission N
      (payloadType (VectorTreeFieldEmbedding.storedSignature N E)) (N ⇒ E)) :=
  (recursiveSignature supplied source numbers zero one successor tags bottom).constructorAdmission

def recoverAdmitted (supplied : VectorTreeFieldEmbedding.Inputs Const Γ N A E)
    (source : Term Const Γ (A ⇒ .prop)) (numbers : Term Const Γ (N ⇒ .prop))
    (zero one : ClosedTerm Const N) (successor : ClosedTerm Const (N ⇒ N)) (tags : Nat → Term Const Γ N)
    (bottom : Term Const Γ E)
    (payloadChoice : ProofSyntax Const Δ (SelectionProofs.principle supplied.payloadSelection))
    (fieldChoice : ProofSyntax Const Δ (SelectionProofs.principle supplied.fieldSelection))
    (rawLaw : ProofSyntax Const Δ (ConstructorProjections.fieldInjective supplied.raw))
    (tag : Term Const Γ N) (payload : Term Const Γ (payloadType (VectorTreeFieldEmbedding.storedSignature N E)))
    (children : Term Const Γ (N ⇒ E))
    (present : ProofSyntax Const Δ (GuardedConstructorProjections.admitted
      (domain supplied source numbers zero one successor tags bottom) tag payload children)) :
    ProofSyntax Const Δ (.eq (.app (VectorTreePayloadMaps.raiseProgram supplied)
      (.app (VectorTreePayloadMaps.lowerProgram supplied) payload)) payload) :=
  VectorTreePayloadMaps.recover supplied source (IndexedVectorTreeStoredFieldGuards.branch numbers zero) payloadChoice fieldChoice rawLaw payload
    ((positions supplied source numbers zero one successor tags).admissionDataGuard bottom (storedConstructor supplied)
      (IndexedVectorTreeStoredFieldGuards.conditions supplied source numbers zero) (IndexedVectorTreeStoredFieldGuards.rowImplication Δ supplied source numbers zero one tags)
      tag payload children present)

theorem recoverAdmitted_free (supplied : VectorTreeFieldEmbedding.Inputs Const Γ N A E)
    (source : Term Const Γ (A ⇒ .prop)) (numbers : Term Const Γ (N ⇒ .prop))
    (zero one : ClosedTerm Const N) (successor : ClosedTerm Const (N ⇒ N)) (tags : Nat → Term Const Γ N)
    (bottom : Term Const Γ E)
    (payloadChoice : ProofSyntax Const Δ (SelectionProofs.principle supplied.payloadSelection))
    (fieldChoice : ProofSyntax Const Δ (SelectionProofs.principle supplied.fieldSelection))
    (rawLaw : ProofSyntax Const Δ (ConstructorProjections.fieldInjective supplied.raw))
    (tag : Term Const Γ N) (payload : Term Const Γ (payloadType (VectorTreeFieldEmbedding.storedSignature N E)))
    (children : Term Const Γ (N ⇒ E))
    (present : ProofSyntax Const Δ (GuardedConstructorProjections.admitted
      (domain supplied source numbers zero one successor tags bottom) tag payload children))
    (payloadFree : payloadChoice.FunctionExtensionalityFree) (fieldFree : fieldChoice.FunctionExtensionalityFree)
    (rawFree : rawLaw.FunctionExtensionalityFree) (presentFree : present.FunctionExtensionalityFree) :
    (recoverAdmitted supplied source numbers zero one successor tags bottom payloadChoice fieldChoice rawLaw
      tag payload children present).FunctionExtensionalityFree := by
  apply VectorTreePayloadMaps.recover_free
  · exact payloadFree
  · exact fieldFree
  · exact rawFree
  · exact (positions supplied source numbers zero one successor tags).admissionDataGuard_free bottom
      (storedConstructor supplied) (IndexedVectorTreeStoredFieldGuards.conditions supplied source numbers zero)
      (IndexedVectorTreeStoredFieldGuards.rowImplication Δ supplied source numbers zero one tags)
      (IndexedVectorTreeStoredFieldGuards.rowImplication_free Δ supplied source numbers zero one tags) tag payload children present presentFree

theorem selectionPrinciple_subst {type : Ty Base}
    (selection : Term Const Γ (SelectionProofs.Selection type)) (images : Subst Const Γ Ξ) :
    HOL.subst images (SelectionProofs.principle selection) =
      SelectionProofs.principle (HOL.subst images selection) := by
  simp only [SelectionProofs.principle,HOL.subst,SelectionProofs.subst_instanceFormula,subst_weaken,Subst.lift]

def shiftSelection {type : Ty Base}
    (selection : Term Const Γ (SelectionProofs.Selection type))
    (proof : ProofSyntax Const Δ (SelectionProofs.principle selection)) (images : Subst Const Γ Ξ)
    {assumptions : List (Formula Const Ξ)}
    (transport : ProofSyntax.OccurrenceMap (Δ.map (HOL.subst images)) assumptions) :
    ProofSyntax Const assumptions (SelectionProofs.principle (HOL.subst images selection)) :=
  .castIndices rfl (selectionPrinciple_subst selection images) (.mono transport (proof.subst images))

private theorem shiftSelection_free {type : Ty Base}
    (selection : Term Const Γ (SelectionProofs.Selection type))
    (proof : ProofSyntax Const Δ (SelectionProofs.principle selection)) (images : Subst Const Γ Ξ)
    {assumptions : List (Formula Const Ξ)}
    (transport : ProofSyntax.OccurrenceMap (Δ.map (HOL.subst images)) assumptions)
    (free : proof.FunctionExtensionalityFree) :
    (shiftSelection selection proof images transport).FunctionExtensionalityFree :=
  (ProofSyntax.functionExtensionalityFree_castIndices _ _ _).mpr
    ((ProofSyntax.functionExtensionalityFree_mono _ _).mpr
      ((ProofSyntax.functionExtensionalityFree_subst _ _).mpr free))

def payloadGuardAt (supplied : VectorTreeFieldEmbedding.Inputs Const Γ N A E)
    (source : Term Const Γ (A ⇒ .prop)) (numbers : Term Const Γ (N ⇒ .prop))
    (zero one : ClosedTerm Const N) (successor : ClosedTerm Const (N ⇒ N)) (tags : Nat → Term Const Γ N)
    (bottom : Term Const Γ E) (images : Subst Const Γ Ξ) {assumptions : List (Formula Const Ξ)}
    (transport : ProofSyntax.OccurrenceMap (Δ.map (HOL.subst images)) assumptions)
    (tag : Term Const Ξ N) (payload : Term Const Ξ (payloadType (VectorTreeFieldEmbedding.storedSignature N E)))
    (children : Term Const Ξ (N ⇒ E))
    (present : ProofSyntax Const assumptions (GuardedConstructorProjections.admitted
      (HOL.subst images (domain supplied source numbers zero one successor tags bottom)) tag payload children)) :
    ProofSyntax Const assumptions (ConstructorDataPredicates.guard (VectorTreeFieldEmbedding.storedSignature N E)
      (IndexedVectorTreeStoredFieldGuards.conditions (supplied.substitute images) (HOL.subst images source)
        (HOL.subst images numbers) zero) payload) := by
  have result := (positions supplied source numbers zero one successor tags).admissionDataGuardSubst
    bottom (storedConstructor supplied) (IndexedVectorTreeStoredFieldGuards.conditions supplied source numbers zero)
    (IndexedVectorTreeStoredFieldGuards.rowImplication Δ supplied source numbers zero one tags)
    images transport tag payload children present
  apply ProofSyntax.castIndices rfl ?_ result
  apply congrArg (fun conditions : ConstructorDataPredicates.Conditions Const Ξ
    (VectorTreeFieldEmbedding.storedSignature N E) => ConstructorDataPredicates.guard _ conditions payload)
  funext index
  exact IndexedVectorTreeStoredFieldGuards.conditions_subst supplied source numbers zero images index

theorem payloadGuardAt_free (supplied : VectorTreeFieldEmbedding.Inputs Const Γ N A E)
    (source : Term Const Γ (A ⇒ .prop)) (numbers : Term Const Γ (N ⇒ .prop))
    (zero one : ClosedTerm Const N) (successor : ClosedTerm Const (N ⇒ N)) (tags : Nat → Term Const Γ N)
    (bottom : Term Const Γ E) (images : Subst Const Γ Ξ) {assumptions : List (Formula Const Ξ)}
    (transport : ProofSyntax.OccurrenceMap (Δ.map (HOL.subst images)) assumptions)
    (tag : Term Const Ξ N) (payload : Term Const Ξ (payloadType (VectorTreeFieldEmbedding.storedSignature N E)))
    (children : Term Const Ξ (N ⇒ E))
    (present : ProofSyntax Const assumptions (GuardedConstructorProjections.admitted
      (HOL.subst images (domain supplied source numbers zero one successor tags bottom)) tag payload children))
    (free : present.FunctionExtensionalityFree) :
    (payloadGuardAt supplied source numbers zero one successor tags bottom images transport
      tag payload children present).FunctionExtensionalityFree := by
  unfold payloadGuardAt
  apply (ProofSyntax.functionExtensionalityFree_castIndices _ _ _).mpr
  exact (positions supplied source numbers zero one successor tags).admissionDataGuardSubst_free
    bottom (storedConstructor supplied) (IndexedVectorTreeStoredFieldGuards.conditions supplied source numbers zero)
    (IndexedVectorTreeStoredFieldGuards.rowImplication Δ supplied source numbers zero one tags)
    (IndexedVectorTreeStoredFieldGuards.rowImplication_free Δ supplied source numbers zero one tags)
    images transport tag payload children present free

def recovery (supplied : VectorTreeFieldEmbedding.Inputs Const Γ N A E)
    (source : Term Const Γ (A ⇒ .prop)) (numbers : Term Const Γ (N ⇒ .prop))
    (zero one : ClosedTerm Const N) (successor : ClosedTerm Const (N ⇒ N)) (tags : Nat → Term Const Γ N)
    (bottom : Term Const Γ E)
    (payloadChoice : ProofSyntax Const Δ (SelectionProofs.principle supplied.payloadSelection))
    (fieldChoice : ProofSyntax Const Δ (SelectionProofs.principle supplied.fieldSelection))
    (rawLaw : ProofSyntax Const Δ (ConstructorProjections.fieldInjective supplied.raw)) :
    ConstructorArgumentMap.Recovery Δ (VectorTreePayloadMaps.lowerProgram supplied) (VectorTreePayloadMaps.raiseProgram supplied)
      (domain supplied source numbers zero one successor tags bottom) := by
  intro Ξ images assumptions transport tag payload children present
  have raw : ProofSyntax Const assumptions (ConstructorProjections.fieldInjective (supplied.substitute images).raw) :=
    .castIndices rfl (ConstructorProjections.subst_fieldInjective images supplied.raw)
      (.mono transport (rawLaw.subst images))
  have recovered := VectorTreePayloadMaps.recover (supplied.substitute images) (HOL.subst images source)
    (IndexedVectorTreeStoredFieldGuards.branch (HOL.subst images numbers) zero)
    (shiftSelection supplied.payloadSelection payloadChoice images transport)
    (shiftSelection supplied.fieldSelection fieldChoice images transport) raw payload
    (payloadGuardAt supplied source numbers zero one successor tags bottom images transport tag payload children present)
  exact .castIndices rfl (by rw [VectorTreePayloadMaps.raiseProgram_subst,VectorTreePayloadMaps.lowerProgram_subst]) recovered

theorem recovery_free (supplied : VectorTreeFieldEmbedding.Inputs Const Γ N A E)
    (source : Term Const Γ (A ⇒ .prop)) (numbers : Term Const Γ (N ⇒ .prop))
    (zero one : ClosedTerm Const N) (successor : ClosedTerm Const (N ⇒ N)) (tags : Nat → Term Const Γ N)
    (bottom : Term Const Γ E)
    (payloadChoice : ProofSyntax Const Δ (SelectionProofs.principle supplied.payloadSelection))
    (fieldChoice : ProofSyntax Const Δ (SelectionProofs.principle supplied.fieldSelection))
    (rawLaw : ProofSyntax Const Δ (ConstructorProjections.fieldInjective supplied.raw))
    (payloadFree : payloadChoice.FunctionExtensionalityFree) (fieldFree : fieldChoice.FunctionExtensionalityFree)
    (rawFree : rawLaw.FunctionExtensionalityFree) :
    ConstructorArgumentMap.Recovery.Free
      (recovery supplied source numbers zero one successor tags bottom payloadChoice fieldChoice rawLaw) := by
  intro Ξ images assumptions transport tag payload children present free
  unfold recovery
  apply (ProofSyntax.functionExtensionalityFree_castIndices _ _ _).mpr
  apply VectorTreePayloadMaps.recover_free
  · exact shiftSelection_free _ _ _ _ payloadFree
  · exact shiftSelection_free _ _ _ _ fieldFree
  · exact (ProofSyntax.functionExtensionalityFree_castIndices _ _ _).mpr
      ((ProofSyntax.functionExtensionalityFree_mono _ _).mpr
        ((ProofSyntax.functionExtensionalityFree_subst _ _).mpr rawFree))
  · exact payloadGuardAt_free supplied source numbers zero one successor tags bottom images transport
      tag payload children present free

def fieldInjective (supplied : VectorTreeFieldEmbedding.Inputs Const Γ N A E)
    (source : Term Const Γ (A ⇒ .prop)) (numbers : Term Const Γ (N ⇒ .prop))
    (zero one : ClosedTerm Const N) (successor : ClosedTerm Const (N ⇒ N)) (tags : Nat → Term Const Γ N)
    (bottom : Term Const Γ E)
    (payloadChoice : ProofSyntax Const Δ (SelectionProofs.principle supplied.payloadSelection))
    (fieldChoice : ProofSyntax Const Δ (SelectionProofs.principle supplied.fieldSelection))
    (rawLaw : ProofSyntax Const Δ (ConstructorProjections.fieldInjective supplied.raw)) :
    ProofSyntax Const Δ (GuardedConstructorProjections.fieldInjective (storedConstructor supplied)
      (domain supplied source numbers zero one successor tags bottom)) :=
  ConstructorArgumentMap.fieldInjective supplied.raw (VectorTreePayloadMaps.lowerProgram supplied)
    (VectorTreePayloadMaps.raiseProgram supplied) (domain supplied source numbers zero one successor tags bottom) rawLaw
    (recovery supplied source numbers zero one successor tags bottom payloadChoice fieldChoice rawLaw)

theorem fieldInjective_free (supplied : VectorTreeFieldEmbedding.Inputs Const Γ N A E)
    (source : Term Const Γ (A ⇒ .prop)) (numbers : Term Const Γ (N ⇒ .prop))
    (zero one : ClosedTerm Const N) (successor : ClosedTerm Const (N ⇒ N)) (tags : Nat → Term Const Γ N)
    (bottom : Term Const Γ E)
    (payloadChoice : ProofSyntax Const Δ (SelectionProofs.principle supplied.payloadSelection))
    (fieldChoice : ProofSyntax Const Δ (SelectionProofs.principle supplied.fieldSelection))
    (rawLaw : ProofSyntax Const Δ (ConstructorProjections.fieldInjective supplied.raw))
    (payloadFree : payloadChoice.FunctionExtensionalityFree) (fieldFree : fieldChoice.FunctionExtensionalityFree)
    (rawFree : rawLaw.FunctionExtensionalityFree) :
    (fieldInjective supplied source numbers zero one successor tags bottom payloadChoice fieldChoice rawLaw).FunctionExtensionalityFree :=
  ConstructorArgumentMap.fieldInjective_free supplied.raw (VectorTreePayloadMaps.lowerProgram supplied)
    (VectorTreePayloadMaps.raiseProgram supplied) (domain supplied source numbers zero one successor tags bottom) rawLaw
    (recovery supplied source numbers zero one successor tags bottom payloadChoice fieldChoice rawLaw) rawFree
    (recovery_free supplied source numbers zero one successor tags bottom payloadChoice fieldChoice rawLaw
      payloadFree fieldFree rawFree)

#print axioms storedConstructor_subst
#print axioms recoverAdmitted
#print axioms recoverAdmitted_free
#print axioms payloadGuardAt
#print axioms payloadGuardAt_free
#print axioms recovery
#print axioms recovery_free
#print axioms fieldInjective
#print axioms fieldInjective_free
end Mettapedia.GSLT.LanguageDef.IndexedVectorTreeStoredConstructorRecovery
