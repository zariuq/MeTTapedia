module

public import Mettapedia.Languages.MeTTa.SpaceTheory.HELiveRawEvaluation
public import Mettapedia.GSLT.LanguageDef.Collections.TypedCalls.HERawInferenceFamilies
public import Mettapedia.GSLT.LanguageDef.Collections.TypedCalls.HEInferenceFamilyReplay
import all Init.Data.Repr
import Std.Data.String.ToNat
import all Init.Data.String.Basic

@[expose] public section

/-!
# Recursive inference serves reached HE typed reads

A compound operator synthesizes its arrow using a reached raw binding.
The same inference serves a compound cast. A shallow comparison cannot
be used to reject a type, offer a tuple, or resume the pending call.
-/

set_option autoImplicit false
set_option maxRecDepth 2200
set_option maxHeartbeats 2200000

noncomputable section

namespace Mettapedia.Languages.MeTTa.SpaceTheory.HELiveRawInferenceControls

open Mettapedia.GSLT.LanguageDef.Collections.TypedCalls
open Mettapedia.Languages.MeTTa.HE
open Mettapedia.Languages.MeTTa.OSLFCore (Atom)
open Mettapedia.Machines.ReadOnlyQuery (run)
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.DialectsAsStrategies.HEOnTheStep
open Spec.Eval (SelectedTypePolicy)
open Spec.Eval.Completed (scopedLookup)
open Spec.Eval.Entry (Value)
open HELiveRawReturns (Session Site)
open HELiveRawBodies
open HERawTypedPreparation (CastReads Presents)
open TypeReadSupply (Supply)

def object : RawReducedTypes.UndefinedObject := ⟨"compound-inference"⟩
def source (depth : Nat) := HERawInferenceFamilies.source object RawBindingReconciliation.structural depth
  (fun kind key => .grounded (.custom kind key)) "type-query" (· == ·) 4

def maker : Atom := .symbol "maker"
def operand : Atom := .symbol "operand"
def green : Atom := .symbol "Green"
def box (type_ : Atom) : Atom := .expression [.symbol "Box",type_]
def nullary (result : Atom) : Atom := .expression [.symbol "->",result]
def funType (formal range : Atom) : Atom := .expression [.symbol "->",formal,range]
def typed (subject type_ : Atom) : Atom := .expression [.symbol ":",subject,type_]
def makerType : Atom := funType (box (.var "T")) (nullary (.var "T"))
def compound : Atom := .expression [maker,operand]
def tupleHead : Atom := .symbol "CallableData"
def snapshot (arrow : Atom) (tuple : Bool := false) : HEImportedSymbolTypes.Snapshot :=
  ⟨⟨⟨Space.ofList ([typed maker arrow,typed operand (box green)] ++ (if tuple then [typed maker tupleHead] else [])),[]⟩,
    fun _ => Space.empty⟩,2⟩
def visible := snapshot makerType
def initialSupply : Supply := ⟨[],0⟩
def limits : HEPullRawCast.Limits := ⟨12,16⟩
def signature : SelectedTypePolicy := ⟨nullary green,[],green,rfl⟩
def authored : HERawTypedPreparation.Site := ⟨[],[],.active,.ofAtom compound,[],Atom.undefinedType⟩
def request := applicability authored [] Bindings.empty
def selectionPlan (depth allowance : Nat) :=
  HEPullRawApplicability.plan (source depth) limits request allowance initialSupply
def selected : HEPullRawApplicability.Offer := .invoke signature Bindings.empty
def state : Session Unit Nat := {ambient := (),names := initialSupply,parentScope := fun _ => some []}
def site : Site Unit Nat := ⟨0,.head ⟨authored,signature⟩,(),[],[],none,none⟩
def reads (depth : Nat) : Unit → CastReads Unit := fun _ =>
  ⟨RawBindingScopeExit.Frame,source depth,limits,fun _ => visible.read,none⟩
def env : Environment Unit Unit where
  view _ _ := visible.visible.node.toSpace visible.visible.source
  services := {contextPayload := fun _ => .custom "Space" "here",nativeCall := fun _ _ _ _ _ _ _ _ => False}
  dispatch := {executable := fun _ => False,outcome := fun _ _ _ => False}
  lookup := scopedLookup
  equations := fun _ _ _ _ _ => none
  classes := fun _ _ => RawBindingReconciliation.structural

private theorem empty_record : Presents Bindings.empty [] := by
  refine ⟨List.nodup_nil,?_,fun _ => rfl⟩
  intro _ member
  cases member

def chosenSupply := (run visible.read (selectionPlan 30 24)).answer.2

theorem a_raw_recursive_range_selects_the_live_compound_operator :
    Instruction env .ready (reads 30) 8 (.select site authored []) state
      [.pending (.offer site authored [] selected)] {state with names := chosenSupply} := by
  have known : HEPullRawApplicability.Reads visible.read (source 30) limits request initialSupply [selected] chosenSupply := by
    apply (HEPullRawApplicability.read_exact ..).mpr
    exact ⟨24,by cbv⟩
  exact Instruction.select (env := env) (policy := .ready) (casts := reads 30) (bounds := 8)
    (site := site) (written := authored) (before := state) (record := Bindings.empty)
    (visible := []) rfl empty_record known

theorem the_unfinished_compound_operator_cannot_offer_a_word :
    (run visible.read (selectionPlan 0 24)).answer.1 = .unavailable ∧
    ∀ word names, ¬(reads 0 ()).Selects () request initialSupply names word := by
  constructor
  · cbv
  · intro word names selectedWord
    have missing : (run visible.read ((HEPullRawApplicability.ports (source 0) limits request).operators
        initialSupply request.input.caller request.input.operator)).answer.1 = none := by cbv
    change HEPullRawApplicability.Reads visible.read (source 0) limits request initialSupply word names at selectedWord
    cases selectedWord with
    | operatorFailure ready _ | searched ready _ _ =>
      have read := congrArg Prod.fst ready
      rw [missing] at read
      cases read

def castRequest : HEPullRawCast.Request := ⟨[],[],.ofAtom compound,nullary green,Bindings.empty⟩
def castPlan (depth : Nat) := HEPullRawCast.plan (source depth) limits castRequest 28 initialSupply
def castSupply := (run visible.read (castPlan 30)).answer.2

theorem the_same_recursive_source_serves_a_compound_cast :
    (reads 30 ()).Casts () castRequest initialSupply castSupply [(castRequest.original,Bindings.empty)] ∧
      (run visible.read (castPlan 0)).answer.1 = .unavailable := by
  constructor
  · change HEPullRawCast.Read _ _ _ _ _ _ _
    apply (HEPullRawCast.read_exact ..).mpr
    exact ⟨28,.selected (.matched (nullary green) Bindings.empty []),by cbv,rfl⟩
  · cbv

theorem a_tuple_type_does_not_finish_an_unavailable_application_family :
    let withTuple := snapshot makerType true
    (run withTuple.read (HEImportedPullApplicability.completeTypes (source 30) initialSupply compound)).answer.1 =
      some [.type (.expression [tupleHead,box green]),.type (nullary green)] ∧
    (run withTuple.read (HEImportedPullApplicability.completeTypes (source 0) initialSupply compound)).answer.1 = none := by cbv

theorem an_actual_nested_mismatch_is_a_type_error :
    let formal := box Atom.atomType
    let wrongArrow := funType formal (nullary green)
    let reached := snapshot wrongArrow
    (run reached.read (HEImportedPullApplicability.completeTypes (source 30) initialSupply compound)).answer.1 =
      some [.failure wrongArrow (mkError compound (.badArgType 1 formal (box green)))] := by cbv

theorem the_outer_metatype_gate_needs_no_reduced_comparison :
    let reached := snapshot (funType Atom.atomType (nullary green))
    (run reached.read (HEImportedPullApplicability.completeTypes (source 0) initialSupply compound)).answer.1 =
      some [.type (nullary green)] := by cbv

theorem a_captured_undefined_object_has_the_sources_intrinsic_type :
    (run visible.read (HEImportedPullApplicability.completeTypes (source 0) initialSupply (.grounded object.token))).answer.1 =
      some [.type (.symbol "Type")] := by cbv

theorem more_comparison_depth_replays_the_complete_live_type_read :
    run visible.read (HEImportedPullApplicability.completeTypes (source 37) initialSupply compound) =
      run visible.read (HEImportedPullApplicability.completeTypes (source 30) initialSupply compound) := by
  have complete : (run visible.read (HEImportedPullApplicability.completeTypes (source 30) initialSupply compound)).answer.1 =
      some [.type (nullary green)] := by cbv
  exact HERawInferenceFamilies.completed_imported_family_replays object RawBindingReconciliation.structural
    30 7 (fun kind key => .grounded (.custom kind key)) "type-query" (· == ·) 4 visible initialSupply compound complete

#print axioms a_raw_recursive_range_selects_the_live_compound_operator
#print axioms the_unfinished_compound_operator_cannot_offer_a_word
#print axioms the_same_recursive_source_serves_a_compound_cast
#print axioms a_tuple_type_does_not_finish_an_unavailable_application_family
#print axioms an_actual_nested_mismatch_is_a_type_error
#print axioms the_outer_metatype_gate_needs_no_reduced_comparison
#print axioms a_captured_undefined_object_has_the_sources_intrinsic_type
#print axioms more_comparison_depth_replays_the_complete_live_type_read

end Mettapedia.Languages.MeTTa.SpaceTheory.HELiveRawInferenceControls

end
