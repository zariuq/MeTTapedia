module

public import Mettapedia.GSLT.LanguageDef.IndexedContainerNativeVectorRepresentedAdmission
public import Mettapedia.Logic.HOL.IndexedContainerFieldReadback
public import Mettapedia.Logic.HOL.RepresentedConstructorAdmission
public import Mettapedia.Logic.HOL.ContextualConstructorAdmissionTransport

public meta import Mettapedia.GSLT.LanguageDef.IndexedContainerNativeVectorRepresentedAdmission
import all Mettapedia.GSLT.LanguageDef.IndexedContainerNativeVectorRepresentedAdmission
public meta import Mettapedia.Logic.HOL.IndexedContainerFieldReadback
import all Mettapedia.Logic.HOL.IndexedContainerFieldReadback
public meta import Mettapedia.Logic.HOL.RepresentedConstructorAdmission
import all Mettapedia.Logic.HOL.RepresentedConstructorAdmission
public meta import Mettapedia.Logic.HOL.ContextualConstructorAdmissionTransport
import all Mettapedia.Logic.HOL.ContextualConstructorAdmissionTransport
import all Init.Core
import all Init.Prelude
import all Init.WF
import all Init.SizeOf
import all Init.WFTactics
import all Init.Data.Nat.Basic
import all Init.Data.Nat.Lemmas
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
import all Init.Data.String.PosRaw
import all Init.Data.String.Bootstrap
import all Init.Data.String.Termination
import all Init.Data.String.Compare
import all Init.Data.String.OrderInstances
import all Init.Data.Char.Basic
import all Init.Data.ByteArray.Basic
import all Init.Data.ByteArray.Lex
import all Init.Data.Array.Lex.Basic
import all Init.Data.UInt.Basic
import all Init.Data.Repr
import all Init.Control.Except
public section

/-!
# Whole-domain uniqueness for the represented original constructor

The generated source shape is eliminated at an arbitrary admitted payload.
Its retained payload-field guard supplies direct-image membership, from which
the source embedding recovers that field. Mapping the complete finite payload
down and back therefore fixes every admitted payload. The raw source
constructor law can then recover the original payload and child function.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000

namespace Mettapedia.GSLT.LanguageDef.IndexedContainerNativeVectorRepresentedUniqueness
open Mettapedia.Logic Mettapedia.Logic.HOL
open IndexedContainerNativeVectorMethodReading (Base Const N E original)
open IndexedContainerNativeVectorPositionReading
open IndexedContainerNativeVectorChildGuard
open IndexedContainerNativeVectorRepresentedAdmission
open FiniteConstructorEncoding MixedConstructorPayloadMaps

variable {Γ Ξ : Ctx Base} {A : Ty Base} {Δ : List (Formula Const Γ)}

def tagMember (predicate : Term Const Γ (E ⇒ .prop))
    (length : Term Const Γ N) (tag : Term Const Γ E) (shape : Term Const Γ N)
    (allowed : ProofSyntax Const Δ (sourceAllowed predicate length tag shape)) :
    ProofSyntax Const Δ (.app predicate tag) := by
  exact (guards.readEvidence code (parameterMap predicate) (arguments length tag shape) allowed).2.1

theorem tagMember_free (predicate : Term Const Γ (E ⇒ .prop))
    (length : Term Const Γ N) (tag : Term Const Γ E) (shape : Term Const Γ N)
    (allowed : ProofSyntax Const Δ (sourceAllowed predicate length tag shape))
    (free : allowed.FunctionExtensionalityFree) : (tagMember predicate length tag shape allowed).FunctionExtensionalityFree :=
  (guards.readEvidence_free code (parameterMap predicate) (arguments length tag shape) allowed free).2.1

theorem allowed_subst (predicate : Term Const Γ (E ⇒ .prop)) (images : Subst Const Γ Ξ) :
    HOL.subst images ((constructors predicate).allowed (occurrence predicate)) =
      (constructors (HOL.subst images predicate)).allowed (occurrence (HOL.subst images predicate)) := by
  change HOL.subst images (guards.compile code (parameterMap predicate)) =
    guards.compile code (parameterMap (HOL.subst images predicate))
  rw [guards.compile_subst]
  apply congrArg (guards.compile code)
  funext type index
  cases index with
  | vz => rfl
  | vs impossible => nomatch impossible

theorem leftInverse_subst (encode : Term Const Γ (A ⇒ E)) (decode : Term Const Γ (E ⇒ A))
    (images : Subst Const Γ Ξ) :
    HOL.subst images (ConstructorFieldRepresentation.leftInverse encode decode) =
      ConstructorFieldRepresentation.leftInverse (HOL.subst images encode) (HOL.subst images decode) := by
  simp only [ConstructorFieldRepresentation.leftInverse,HOL.subst,subst_weaken,Subst.lift]

theorem numeral_subst (images : Subst Const Γ Ξ) (number : Nat) :
    HOL.subst images (numeral Γ number) = numeral Ξ number := by
  induction number with
  | zero => exact subst_weakenCtx images original.zero
  | succ number previous =>
      change Term.app (HOL.subst images (weakenCtx Γ original.successor))
        (HOL.subst images (numeral Γ number)) = _
      rw [subst_weakenCtx,previous]
      rfl

theorem constructors_subst (predicate : Term Const Γ (E ⇒ .prop)) (images : Subst Const Γ Ξ) :
    (constructors predicate).subst images = constructors (HOL.subst images predicate) := by
  unfold constructors IndexedContainerPositionTerms.FieldGuards.constructors IndexedConstructorGuards.ConstructorPrograms.subst
  congr 1
  · funext number
    exact numeral_subst images number
  · funext selected
    fin_cases selected
    exact allowed_subst predicate images
  · funext selected
    fin_cases selected
    change HOL.subst images (reading.resultProgram code (parameterMap predicate)) =
      reading.resultProgram code (parameterMap (HOL.subst images predicate))
    rw [reading.resultProgram_subst]
    apply congrArg (reading.resultProgram code)
    funext type index
    cases index with
    | vz => rfl
    | vs impossible => nomatch impossible

theorem admission_subst (signature : RecursiveSpacePredicate.Contextual Const Γ) (images : Subst Const Γ Ξ) :
    HOL.subst images signature.constructorAdmission = (signature.subst images).constructorAdmission :=
  signature.constructorAdmission_subst images

@[irreducible] private def roundtripFromFields {lowerField upperField : Ty Base}
    (lower : Term Const Γ (lowerField ⇒ upperField)) (raise : Term Const Γ (upperField ⇒ lowerField))
    (payload : Term Const Γ (Payload N lowerField)) (length : Term Const Γ N)
    (element : Term Const Γ lowerField) (shape : Term Const Γ N)
    (field : ProofSyntax Const Δ (.eq (.app raise (.app lower element)) element))
    (same : ProofSyntax Const Δ (.eq payload (pack length element shape))) :
    ProofSyntax Const Δ (.eq (mapPayload raise (mapPayload lower payload)) payload) :=
  .eqTrans (mapPayload_congr raise _ _ (mapPayload_congr lower _ _ same))
    (.eqTrans (roundtrip_at lower raise length element shape field) (.eqSymm same))

private theorem roundtripFromFields_free {lowerField upperField : Ty Base}
    (lower : Term Const Γ (lowerField ⇒ upperField)) (raise : Term Const Γ (upperField ⇒ lowerField))
    (payload : Term Const Γ (Payload N lowerField)) (length : Term Const Γ N)
    (element : Term Const Γ lowerField) (shape : Term Const Γ N)
    (field : ProofSyntax Const Δ (.eq (.app raise (.app lower element)) element))
    (same : ProofSyntax Const Δ (.eq payload (pack length element shape)))
    (fieldFree : field.FunctionExtensionalityFree) (sameFree : same.FunctionExtensionalityFree) :
    (roundtripFromFields lower raise payload length element shape field same).FunctionExtensionalityFree := by
  unfold roundtripFromFields
  exact ⟨mapPayload_congr_free raise _ _ _ (mapPayload_congr_free lower _ _ same sameFree),
    roundtrip_at_free lower raise length element shape field fieldFree,sameFree⟩

@[irreducible] def shapeRoundtripCase (supplied : Inputs Γ A) (source : Term Const Γ (A ⇒ .prop))
    (tag : Term Const Γ N) (payload : Term Const Γ (Payload N E))
    (law : ProofSyntax Const Δ (ConstructorFieldRepresentation.leftInverse supplied.encode supplied.decode))
    (selected : Fin (constructors (supplied.payload source)).fields.length) :
    FieldCase Δ ((constructors (supplied.payload source)).fields.get selected)
      ((constructors (supplied.payload source)).shapeCasePredicate tag payload selected)
      (.eq (mapPayload supplied.encode (mapPayload supplied.decode payload)) payload) := by
  have only : selected = ⟨0,by change 0 < 1; decide⟩ := by
    apply Fin.ext
    change selected.val = 0
    have bound := selected.isLt
    change selected.val < 1 at bound
    omega
  cases only
  intro Ξ images fields
  let inventory := (constructors (supplied.payload source)).subst images
  let localAssumptions := applyArguments [N,E,N]
    (HOL.subst images ((constructors (supplied.payload source)).shapeCasePredicate tag payload ⟨0,by change 0 < 1; decide⟩)) fields ::
      Δ.map (HOL.subst images)
  have present : ProofSyntax Const localAssumptions
      (applyArguments [N,E,N] (inventory.shapeCasePredicate (HOL.subst images tag) (HOL.subst images payload) ⟨0,by change 0 < 1; decide⟩) fields) := by
    apply ProofSyntax.castIndices rfl ?_ (.hyp 0)
    change applyArguments [N,E,N]
      (HOL.subst images ((constructors (supplied.payload source)).shapeCasePredicate tag payload ⟨0,by change 0 < 1; decide⟩)) fields = _
    exact congrArg (fun condition : Term Const Ξ (handlerType [N,E,N]) => applyArguments [N,E,N] condition fields)
      ((constructors (supplied.payload source)).shapeCasePredicate_subst images tag payload ⟨0,by change 0 < 1; decide⟩)
  have parts := inventory.shapeCase_parts (HOL.subst images tag) (HOL.subst images payload) ⟨0,by change 0 < 1; decide⟩ fields present
  have allowed : ProofSyntax Const localAssumptions (sourceAllowed
      (HOL.subst images (supplied.payload source)) fields.1 fields.2.1 fields.2.2.1) := by
    apply ProofSyntax.castIndices rfl ?_ (.andEL parts)
    change applyArguments [N,E,N] (HOL.subst images ((constructors (supplied.payload source)).allowed (occurrence (supplied.payload source)))) fields = _
    rw [allowed_subst]
    rfl
  have member := tagMember (HOL.subst images (supplied.payload source)) fields.1 fields.2.1 fields.2.2.1 allowed
  have shiftedLaw : ProofSyntax Const localAssumptions
      (ConstructorFieldRepresentation.leftInverse (HOL.subst images supplied.encode) (HOL.subst images supplied.decode)) :=
    ProofSyntax.castIndices rfl (leftInverse_subst _ _ images) ((law.subst images).prepend _)
  have field : ProofSyntax Const localAssumptions (.eq
      (.app (HOL.subst images supplied.encode) (.app (HOL.subst images supplied.decode) fields.2.1)) fields.2.1) := by
    apply ConstructorPredicateRepresentation.recover (HOL.subst images supplied.encode) (HOL.subst images supplied.decode)
      (HOL.subst images source) fields.2.1 shiftedLaw
    apply ProofSyntax.castIndices rfl ?_ member
    exact congrArg (fun predicate => Term.app predicate fields.2.1) (ConstructorPredicateRepresentation.lift_subst images supplied.encode source)
  have same : ProofSyntax Const localAssumptions (.eq (HOL.subst images payload) (pack fields.1 fields.2.1 fields.2.2.1)) :=
    .andER (.andER parts)
  apply ProofSyntax.castIndices rfl ?_
    (roundtripFromFields (HOL.subst images supplied.decode) (HOL.subst images supplied.encode)
      (HOL.subst images payload) fields.1 fields.2.1 fields.2.2.1 field same)
  simp only [HOL.subst,mapPayload_subst]

@[irreducible] def shapeRoundtrip (supplied : Inputs Γ A) (source : Term Const Γ (A ⇒ .prop))
    (tag : Term Const Γ N) (payload : Term Const Γ (Payload N E))
    (law : ProofSyntax Const Δ (ConstructorFieldRepresentation.leftInverse supplied.encode supplied.decode))
    (shape : ProofSyntax Const Δ (.app (.app (constructors (supplied.payload source)).shapeProgram tag) payload)) :
    ProofSyntax Const Δ (.eq (mapPayload supplied.encode (mapPayload supplied.decode payload)) payload) :=
  (constructors (supplied.payload source)).shapeProgram_elim tag payload _
    (shapeRoundtripCase supplied source tag payload law) shape

theorem shapeRoundtripCase_free (supplied : Inputs Γ A) (source : Term Const Γ (A ⇒ .prop))
    (tag : Term Const Γ N) (payload : Term Const Γ (Payload N E))
    (law : ProofSyntax Const Δ (ConstructorFieldRepresentation.leftInverse supplied.encode supplied.decode))
    (free : law.FunctionExtensionalityFree)
    (selected : Fin (constructors (supplied.payload source)).fields.length)
    (images : Subst Const Γ Ξ)
    (fields : Arguments Const Ξ ((constructors (supplied.payload source)).fields.get selected)) :
    (shapeRoundtripCase supplied source tag payload law selected images fields).FunctionExtensionalityFree := by
  have only : selected = ⟨0,by change 0 < 1; decide⟩ := by
    apply Fin.ext
    change selected.val = 0
    have bound := selected.isLt
    change selected.val < 1 at bound
    omega
  cases only
  unfold shapeRoundtripCase
  apply (ProofSyntax.functionExtensionalityFree_castIndices _ _ _).mpr
  apply roundtripFromFields_free
  · apply ConstructorPredicateRepresentation.recover_free
    · simpa only [ProofSyntax.functionExtensionalityFree_castIndices,ProofSyntax.prepend,
        ProofSyntax.functionExtensionalityFree_mono,ProofSyntax.functionExtensionalityFree_subst] using free
    · apply (ProofSyntax.functionExtensionalityFree_castIndices _ _ _).mpr
      apply tagMember_free
      apply (ProofSyntax.functionExtensionalityFree_castIndices _ _ _).mpr
      apply IndexedConstructorGuards.ConstructorPrograms.shapeCase_parts_free
      exact (ProofSyntax.functionExtensionalityFree_castIndices _ _ _).mpr True.intro
  · apply IndexedConstructorGuards.ConstructorPrograms.shapeCase_parts_free
    exact (ProofSyntax.functionExtensionalityFree_castIndices _ _ _).mpr True.intro

theorem shapeRoundtrip_free (supplied : Inputs Γ A) (source : Term Const Γ (A ⇒ .prop))
    (tag : Term Const Γ N) (payload : Term Const Γ (Payload N E))
    (law : ProofSyntax Const Δ (ConstructorFieldRepresentation.leftInverse supplied.encode supplied.decode))
    (shape : ProofSyntax Const Δ (.app (.app (constructors (supplied.payload source)).shapeProgram tag) payload))
    (lawFree : law.FunctionExtensionalityFree) (shapeFree : shape.FunctionExtensionalityFree) :
    (shapeRoundtrip supplied source tag payload law shape).FunctionExtensionalityFree := by
  unfold shapeRoundtrip
  exact (constructors (supplied.payload source)).shapeProgram_elim_free tag payload _ _ shape
    (fun selected {_Ξ} images fields => shapeRoundtripCase_free supplied source tag payload law lawFree selected images fields) shapeFree

@[irreducible] def admittedRoundtrip (supplied : Inputs Γ A) (source : Term Const Γ (A ⇒ .prop)) (bottom : Term Const Γ E)
    (tag : Term Const Γ N) (payload : Term Const Γ (Payload N E)) (children : Term Const Γ (N ⇒ E))
    (law : ProofSyntax Const Δ (ConstructorFieldRepresentation.leftInverse supplied.encode supplied.decode))
    (admitted : ProofSyntax Const Δ (GuardedConstructorProjections.admitted
      (IndexedContainerNativeVectorConstructorAdmission.domain (supplied.payload source) supplied.construct bottom) tag payload children)) :
    ProofSyntax Const Δ (.eq (mapPayload supplied.encode (mapPayload supplied.decode payload)) payload) :=
  shapeRoundtrip supplied source tag payload law
    ((IndexedContainerNativeVectorConstructorAdmission.signature (supplied.payload source) supplied.construct bottom).admissionShape
      tag payload children admitted)

theorem admittedRoundtrip_free (supplied : Inputs Γ A) (source : Term Const Γ (A ⇒ .prop)) (bottom : Term Const Γ E)
    (tag : Term Const Γ N) (payload : Term Const Γ (Payload N E)) (children : Term Const Γ (N ⇒ E))
    (law : ProofSyntax Const Δ (ConstructorFieldRepresentation.leftInverse supplied.encode supplied.decode))
    (admitted : ProofSyntax Const Δ (GuardedConstructorProjections.admitted
      (IndexedContainerNativeVectorConstructorAdmission.domain (supplied.payload source) supplied.construct bottom) tag payload children))
    (lawFree : law.FunctionExtensionalityFree) (admittedFree : admitted.FunctionExtensionalityFree) :
    (admittedRoundtrip supplied source bottom tag payload children law admitted).FunctionExtensionalityFree := by
  unfold admittedRoundtrip
  exact shapeRoundtrip_free supplied source tag payload law _ lawFree
    ((IndexedContainerNativeVectorConstructorAdmission.signature (supplied.payload source) supplied.construct bottom).admissionShape_free
      tag payload children admitted admittedFree)

def compareAdmitted (supplied : Inputs Γ A) (source : Term Const Γ (A ⇒ .prop)) (bottom : Term Const Γ E)
    (firstTag secondTag : Term Const Γ N) (firstPayload secondPayload : Term Const Γ (Payload N E))
    (firstChildren secondChildren : Term Const Γ (N ⇒ E))
    (rawLaw : ProofSyntax Const Δ (ConstructorProjections.fieldInjective supplied.raw))
    (law : ProofSyntax Const Δ (ConstructorFieldRepresentation.leftInverse supplied.encode supplied.decode))
    (firstAdmitted : ProofSyntax Const Δ (GuardedConstructorProjections.admitted
      (IndexedContainerNativeVectorConstructorAdmission.domain (supplied.payload source) supplied.construct bottom) firstTag firstPayload firstChildren))
    (secondAdmitted : ProofSyntax Const Δ (GuardedConstructorProjections.admitted
      (IndexedContainerNativeVectorConstructorAdmission.domain (supplied.payload source) supplied.construct bottom) secondTag secondPayload secondChildren))
    (same : ProofSyntax Const Δ (.eq
      (ConstructorProjections.apply supplied.construct secondTag secondPayload secondChildren)
      (ConstructorProjections.apply supplied.construct firstTag firstPayload firstChildren))) :
    ProofSyntax Const Δ (.and (.eq secondPayload firstPayload) (.eq secondChildren firstChildren)) := by
  have parts := ConstructorPayloadTransport.compareLowered supplied.raw supplied.decode firstTag secondTag
    firstPayload secondPayload firstChildren secondChildren rawLaw same
  exact .andI (.eqTrans (.eqSymm (admittedRoundtrip supplied source bottom secondTag secondPayload secondChildren law secondAdmitted))
    (.eqTrans (mapPayload_congr supplied.encode _ _ (.andEL parts))
      (admittedRoundtrip supplied source bottom firstTag firstPayload firstChildren law firstAdmitted))) (.andER parts)

@[irreducible] def admissionShapeSubst (predicate : Term Const Γ (E ⇒ .prop))
    (construct : Term Const Γ IndexedContainerNativeVectorConstructorProgram.RawConstructor) (bottom : Term Const Γ E)
    (images : Subst Const Γ Ξ) {assumptions : List (Formula Const Ξ)}
    (tag : Term Const Ξ N) (payload : Term Const Ξ (Payload N E)) (children : Term Const Ξ (N ⇒ E))
    (present : ProofSyntax Const assumptions (GuardedConstructorProjections.admitted
      (HOL.subst images (IndexedContainerNativeVectorConstructorAdmission.domain predicate construct bottom)) tag payload children)) :
    ProofSyntax Const assumptions (.app (.app (HOL.subst images (constructors predicate).shapeProgram) tag) payload) :=
  (IndexedContainerNativeVectorConstructorAdmission.signature predicate construct bottom).admissionShapeSubst
    images tag payload children present

theorem admissionShapeSubst_free (predicate : Term Const Γ (E ⇒ .prop))
    (construct : Term Const Γ IndexedContainerNativeVectorConstructorProgram.RawConstructor) (bottom : Term Const Γ E)
    (images : Subst Const Γ Ξ) {assumptions : List (Formula Const Ξ)}
    (tag : Term Const Ξ N) (payload : Term Const Ξ (Payload N E)) (children : Term Const Ξ (N ⇒ E))
    (present : ProofSyntax Const assumptions (GuardedConstructorProjections.admitted
      (HOL.subst images (IndexedContainerNativeVectorConstructorAdmission.domain predicate construct bottom)) tag payload children))
    (free : present.FunctionExtensionalityFree) :
    (admissionShapeSubst predicate construct bottom images tag payload children present).FunctionExtensionalityFree := by
  unfold admissionShapeSubst
  exact (IndexedContainerNativeVectorConstructorAdmission.signature predicate construct bottom).admissionShapeSubst_free
    images tag payload children present free

private theorem shapeProgram_subst_forInputs (supplied : Inputs Γ A) (source : Term Const Γ (A ⇒ .prop))
    (images : Subst Const Γ Ξ) :
    HOL.subst images (constructors (supplied.payload source)).shapeProgram =
      (constructors ((supplied.substitute images).payload (HOL.subst images source))).shapeProgram := by
  have first := IndexedConstructorGuards.ConstructorPrograms.shapeProgram_subst
    (constructors (supplied.payload source)) images
  have second := congr_arg_heq
    (fun inventory : IndexedConstructorGuards.ConstructorPrograms Const Ξ => inventory.shapeProgram)
    (constructors_subst (supplied.payload source) images)
  have third := congrArg (fun predicate : Term Const Ξ (E ⇒ .prop) =>
    (show Term Const Ξ (N ⇒ Payload N E ⇒ .prop) from (constructors predicate).shapeProgram))
    (supplied.payload_subst source images)
  exact first.trans ((eq_of_heq second).trans third)

@[irreducible] private def transportProof {first second : Formula Const Γ}
    (same : first = second) (proof : ProofSyntax Const Δ first) : ProofSyntax Const Δ second :=
  proof.castIndices rfl same

private theorem transportProof_free {first second : Formula Const Γ}
    (same : first = second) (proof : ProofSyntax Const Δ first) (free : proof.FunctionExtensionalityFree) :
    (transportProof same proof).FunctionExtensionalityFree := by
  unfold transportProof
  exact (ProofSyntax.functionExtensionalityFree_castIndices rfl same proof).mpr free

@[irreducible] def admittedRoundtripSubst (supplied : Inputs Γ A) (source : Term Const Γ (A ⇒ .prop)) (bottom : Term Const Γ E)
    (images : Subst Const Γ Ξ) {assumptions : List (Formula Const Ξ)}
    (tag : Term Const Ξ N) (payload : Term Const Ξ (Payload N E)) (children : Term Const Ξ (N ⇒ E))
    (law : ProofSyntax Const assumptions (ConstructorFieldRepresentation.leftInverse
      (HOL.subst images supplied.encode) (HOL.subst images supplied.decode)))
    (present : ProofSyntax Const assumptions (GuardedConstructorProjections.admitted
      (HOL.subst images (IndexedContainerNativeVectorConstructorAdmission.domain (supplied.payload source) supplied.construct bottom))
      tag payload children)) :
    ProofSyntax Const assumptions (.eq
      (mapPayload (HOL.subst images supplied.encode) (mapPayload (HOL.subst images supplied.decode) payload)) payload) := by
  apply ProofSyntax.castIndices rfl ?_ (shapeRoundtrip (supplied.substitute images) (HOL.subst images source) tag payload
    (ProofSyntax.castIndices rfl (congrArg₂ ConstructorFieldRepresentation.leftInverse
      (supplied.encode_subst images) (supplied.decode_subst images)) law)
    (transportProof
      (congrArg (fun program : Term Const Ξ (N ⇒ Payload N E ⇒ .prop) => Term.app (Term.app program tag) payload)
        (shapeProgram_subst_forInputs supplied source images))
      (admissionShapeSubst (supplied.payload source) supplied.construct bottom images tag payload children present)))
  · rw [supplied.encode_subst,supplied.decode_subst]

theorem admittedRoundtripSubst_free (supplied : Inputs Γ A) (source : Term Const Γ (A ⇒ .prop)) (bottom : Term Const Γ E)
    (images : Subst Const Γ Ξ) {assumptions : List (Formula Const Ξ)}
    (tag : Term Const Ξ N) (payload : Term Const Ξ (Payload N E)) (children : Term Const Ξ (N ⇒ E))
    (law : ProofSyntax Const assumptions (ConstructorFieldRepresentation.leftInverse
      (HOL.subst images supplied.encode) (HOL.subst images supplied.decode)))
    (present : ProofSyntax Const assumptions (GuardedConstructorProjections.admitted
      (HOL.subst images (IndexedContainerNativeVectorConstructorAdmission.domain (supplied.payload source) supplied.construct bottom))
      tag payload children)) (lawFree : law.FunctionExtensionalityFree) (presentFree : present.FunctionExtensionalityFree) :
    (admittedRoundtripSubst supplied source bottom images tag payload children law present).FunctionExtensionalityFree := by
  unfold admittedRoundtripSubst
  apply (ProofSyntax.functionExtensionalityFree_castIndices _ _ _).mpr
  apply shapeRoundtrip_free
  · exact (ProofSyntax.functionExtensionalityFree_castIndices _ _ _).mpr lawFree
  · apply transportProof_free
    exact admissionShapeSubst_free (supplied.payload source) supplied.construct bottom images tag payload children present presentFree

def fieldInjective (supplied : Inputs Γ A) (source : Term Const Γ (A ⇒ .prop)) (bottom : Term Const Γ E)
    (rawLaw : ProofSyntax Const Δ (ConstructorProjections.fieldInjective supplied.raw))
    (law : ProofSyntax Const Δ (ConstructorFieldRepresentation.leftInverse supplied.encode supplied.decode)) :
    ProofSyntax Const Δ (GuardedConstructorProjections.fieldInjective supplied.construct
      (IndexedContainerNativeVectorConstructorAdmission.domain (supplied.payload source) supplied.construct bottom)) := by
  apply RepresentedConstructorAdmission.fieldInjective supplied.raw supplied.decode supplied.encode _ rawLaw
  intro Ξ images assumptions transport tag payload children present
  apply admittedRoundtripSubst supplied source bottom images tag payload children _ present
  exact ProofSyntax.castIndices rfl (leftInverse_subst _ _ images) ((law.subst images).mono transport)

theorem fieldInjective_free (supplied : Inputs Γ A) (source : Term Const Γ (A ⇒ .prop)) (bottom : Term Const Γ E)
    (rawLaw : ProofSyntax Const Δ (ConstructorProjections.fieldInjective supplied.raw))
    (law : ProofSyntax Const Δ (ConstructorFieldRepresentation.leftInverse supplied.encode supplied.decode))
    (rawFree : rawLaw.FunctionExtensionalityFree) (lawFree : law.FunctionExtensionalityFree) :
    (fieldInjective supplied source bottom rawLaw law).FunctionExtensionalityFree := by
  unfold fieldInjective
  apply RepresentedConstructorAdmission.fieldInjective_free
  · exact rawFree
  · intro Ξ images assumptions transport tag payload children present presentFree
    apply admittedRoundtripSubst_free
    · simpa only [ProofSyntax.functionExtensionalityFree_castIndices,
        ProofSyntax.functionExtensionalityFree_mono,ProofSyntax.functionExtensionalityFree_subst] using lawFree
    · exact presentFree

def fromSource (supplied : Inputs Γ A) (source : Term Const Γ (A ⇒ .prop)) (bottom : Term Const Γ E)
    (payloadChoice : ProofSyntax Const Δ (SelectionProofs.principle supplied.payloadSelection))
    (fieldChoice : ProofSyntax Const Δ (SelectionProofs.principle supplied.fieldSelection))
    (sourceLaw : ProofSyntax Const Δ (ConstructorInjectivity.statement supplied.raw)) :
    ProofSyntax Const Δ (GuardedConstructorProjections.fieldInjective supplied.construct
      (IndexedContainerNativeVectorConstructorAdmission.domain (supplied.payload source) supplied.construct bottom)) :=
  fieldInjective supplied source bottom (supplied.fieldInjectivity sourceLaw) (supplied.roundtrip payloadChoice fieldChoice sourceLaw)

theorem fromSource_free (supplied : Inputs Γ A) (source : Term Const Γ (A ⇒ .prop)) (bottom : Term Const Γ E)
    (payloadChoice : ProofSyntax Const Δ (SelectionProofs.principle supplied.payloadSelection))
    (fieldChoice : ProofSyntax Const Δ (SelectionProofs.principle supplied.fieldSelection))
    (sourceLaw : ProofSyntax Const Δ (ConstructorInjectivity.statement supplied.raw))
    (payloadFree : payloadChoice.FunctionExtensionalityFree) (fieldFree : fieldChoice.FunctionExtensionalityFree)
    (sourceFree : sourceLaw.FunctionExtensionalityFree) :
    (fromSource supplied source bottom payloadChoice fieldChoice sourceLaw).FunctionExtensionalityFree :=
  fieldInjective_free supplied source bottom _ _ (supplied.fieldInjectivity_free sourceLaw sourceFree)
    (supplied.roundtrip_free payloadChoice fieldChoice sourceLaw payloadFree fieldFree sourceFree)

#print axioms tagMember
#print axioms shapeRoundtrip
#print axioms fieldInjective
#print axioms fromSource_free
end Mettapedia.GSLT.LanguageDef.IndexedContainerNativeVectorRepresentedUniqueness

end
