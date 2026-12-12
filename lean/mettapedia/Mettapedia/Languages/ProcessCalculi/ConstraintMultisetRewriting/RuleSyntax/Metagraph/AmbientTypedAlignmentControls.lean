module

public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.AmbientTypedPublication
public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.AmbientOccurrenceRetention
public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.BagReordering
public import Mettapedia.GSLT.LanguageDef.WellSortedChecker

@[expose] public section

/-!
# A bound name stays literal in the transported choice

The source is typed under a name binder. Both the outer order and
the capability slot change. The choice is recovered from typing and
bag equality alone. A pending substitution at Name shows why the
object premise cannot be dropped.
-/

set_option autoImplicit false

namespace Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.AmbientMobility.NestedAlignment.TypedControls

open Mettapedia.OSLF.MeTTaIL.Syntax (Pattern TypeExpr)
open Mettapedia.OSLF.MeTTaIL.CanonicalBags (Same canon same_refl same_subst_congr)
open Mettapedia.GSLT.LanguageDef.WellSorted (HasType FreeTypeContext checkHasType_sound isObjectPattern)
open Mettapedia.Languages.ProcessCalculi.Ambient.Comm (ambientCoreCalc)
open Mettapedia.Languages.ProcessCalculi.Ambient.Encoding (nameType procType)
open Mettapedia.GSLT.Compilation.Hosting.Nested.Ambients (toProcess)
open Mettapedia.GSLT.Compilation.EvaluationWirePaths (wire)
open RuleDomains RulePositions Publication
open RuleDomains.ClosedValues (ground)
open Search (search observations result)

def free : FreeTypeContext := fun _ => some nameType
def bound : List TypeExpr := [nameType]
def idle : Pattern := .apply "AZero" []
def cap : Pattern := .apply "AIn" [.bvar 0,idle]
def mover : Pattern := ambient (.fvar "ship") (bag [cap,idle])
def movedView : Pattern := ambient (.fvar "ship") (bag [idle,cap])
def receiver : Pattern := ambient (.bvar 0) (bag [idle])
def original := [mover,receiver]
def reached := [receiver,movedView]
def permit (_ _ _ _ : Pattern) := true

private theorem original_typed : ∀ p ∈ original, TypedObject free bound p := by
  intro p found
  simp only [original,List.mem_cons,List.mem_nil_iff,or_false] at found
  rcases found with rfl | rfl
  · exact ⟨checkHasType_sound (by decide_cbv),by decide_cbv⟩
  · exact ⟨checkHasType_sound (by decide_cbv),by decide_cbv⟩

private theorem moved_same : Same mover movedView :=
  ambient_same (List.Perm.swap (canon idle) (canon cap) [])

private theorem same_bag : BagSame original reached := by
  have ship : canon mover = canon movedView := moved_same
  simpa only [BagSame,original,reached,List.map_cons,List.map_nil,ship] using
    (List.Perm.swap (canon receiver) (canon movedView) [])

theorem deriving_the_maps_moves_the_bound_name_choice :
    ∃ t : Transport original reached,
      t.key .inward (0,1,0) = (1,0,1) ∧ observations permit original .inward = observations permit reached .inward := by
  obtain ⟨t,law⟩ := typed_choice_transport permit (by unfold Respects; intros; rfl) original_typed same_bag
  obtain ⟨choices,observed⟩ := law .inward
  have old : (0,1,0) ∈ search permit original .inward := by decide +kernel
  have found : t.key .inward (0,1,0) ∈ search permit reached .inward := by
    rw [← choices]
    exact Finset.mem_map.mpr ⟨_,old,rfl⟩
  have sole : search permit reached .inward = {(1,0,1)} := by decide +kernel
  rw [sole] at found
  exact ⟨t,Finset.mem_singleton.mp found,observed⟩

private def targetWorld : AmbientWorld :=
  .mk [] [] [.mk [.bvar 0] [idle] [],.mk [.fvar "ship"] [idle,cap] []]

def output := bag [ambient (.bvar 0) (bag [ambient (.fvar "ship") (bag [idle,idle]),idle])]
def targetStore : Store Nat := ⟨{0},fun _ => wire (bag reached)⟩

theorem the_reached_writer_can_publish_the_transported_choice (can : Write Nat → Bool)
    (yes : can (.put (0,[]) (wire output)) = true) :
    Fires (E := CollectionPublication.E) (.parts anywhere (CollectionPublication.program
      (Search.rule permit .inward (1,0,1)))) ground
      ⟨(),[],targetStore.live,targetStore.label⟩
      ⟨(),[(wire (bag reached),wire (bag reached))],targetStore.live,
        Function.update targetStore.label 0 (wire output)⟩ can := by
  have picked : result permit original .inward (0,1,0) = some output := by decide +kernel
  have valid : ground.Models (a := ()) (b := ()) () [] := by intro pair hit; cases hit
  obtain ⟨t,v,at_,selected,_,path,route,steps⟩ := publish_typed_choice permit (by unfold Respects; intros; rfl)
    original_typed same_bag .inward (0,1,0) output picked targetWorld .hole rfl
    targetStore 0 (Finset.mem_singleton_self _) rfl [] valid can
  have sole : search permit reached .inward = {(1,0,1)} := by decide +kernel
  rw [sole] at at_
  have correct := Finset.mem_singleton.mp at_
  rw [correct] at selected steps
  have recomputed : result permit reached .inward (1,0,1) = some output := by decide +kernel
  have answer := Option.some.inj (selected.symm.trans recomputed)
  have rootPath : path = [] := (Option.some.inj route).symm
  subst path
  subst v
  exact steps yes

def pending : Pattern := .subst (.fvar "held") (bag [cap,idle])
def pending' : Pattern := .subst (.fvar "held") (bag [idle,cap])

/-- Merely typing a raw pending substitution does not justify using
canonical equality for the literal header read. -/
theorem typing_alone_does_not_make_a_raw_name_literal :
    HasType ambientCoreCalc free bound pending nameType ∧ HasType ambientCoreCalc free bound pending' nameType ∧
      Same pending pending' ∧ pending ≠ pending' ∧ isObjectPattern pending = false := by
  refine ⟨.subst (domain := procType) (.fvar rfl) (checkHasType_sound (by decide_cbv)),
    .subst (domain := procType) (.fvar rfl) (checkHasType_sound (by decide_cbv)),?_,by decide_cbv,rfl⟩
  exact same_subst_congr (same_refl _) (bags_same (List.Perm.swap (canon idle) (canon cap) []))

section Live

open LivePublication (Selected structural CrossingCheck)
open LiveAddressed StrategyReads
open Mettapedia.Machines.ReadOnlyQuery (map)
open Mettapedia.Algorithms.Compression.FramedTree (Tree)

local instance : DecidableEq Tree := RuleDomains.Interchange.Ground.structuralEq

def carried := ambient (.fvar "ship") (bag [idle,idle])
def originalChoice : Selected original .inward (0,1,0) :=
  ⟨⟨.bvar 0,[idle],mover⟩,carried,rfl⟩
def reachedChoice : Selected reached .inward (1,0,1) :=
  ⟨⟨.bvar 0,[idle],movedView⟩,carried,rfl⟩

def allowedBy (o : Nat) : Q Nat Bool :=
  map (·.isSome) (TracedFiringPolicy.full (o,[]))

def readiness : TracedFiringPolicy.Strategy Nat Unit where
  config := .pure ()
  descend := fun _ _ _ _ => .pure true
  contracts := fun _ _ _ => allowedBy 1

def crossing : CrossingCheck := fun _ _ => allowedBy 2
def writer (_ : Write Nat) : Q Nat Bool := allowedBy 3
def addr : Address Nat := (0,[])

def originalWorld : Checked.World Unit :=
  ⟨[],⟨{0,1,2,3,4},fun j => if j = 0 then wire (bag original) else wire idle⟩,[]⟩

def rewriteParent : Write Nat := .put addr (wire (bag reached))
def reordered : Checked.World Unit :=
  ⟨[],(stage (fun _ => true) originalWorld.storage [rewriteParent]).getD originalWorld.storage,[]⟩

def oldItem := originalChoice.item addr readiness crossing writer
def newItem := reachedChoice.item addr readiness crossing writer

theorem live_reordering_reselects_before_it_commits :
    reordered.storage.read addr = some (wire (bag reached)) ∧
      (Checked.fire oldItem () originalWorld).isSome ∧
      (Checked.fire oldItem () reordered).isNone ∧
      (Checked.fire newItem () reordered).isSome := by
  refine ⟨?_,?_,?_,?_⟩ <;> decide +kernel

def afterErase (which : Nat) : Checked.World Unit :=
  ⟨[],(stage (fun _ => true) reordered.storage [.erase which]).getD reordered.storage,[]⟩

theorem crossingEdit :
    Batch (fun _ => true) reordered.storage [.erase 2] (afterErase 2).storage :=
  (batch_exact ..).mp (by rfl)

theorem writerEdit :
    Batch (fun _ => true) reordered.storage [.erase 3] (afterErase 3).storage :=
  (batch_exact ..).mp (by rfl)

theorem unrelatedEdit :
    Batch (fun _ => true) reordered.storage [.erase 4] (afterErase 4).storage :=
  (batch_exact ..).mp (by rfl)

def remembered := Checked.remember newItem reordered.storage
def expected := wire (bag reached)

theorem revocations_and_unrelated_edits_have_distinct_replay :
    validate (afterErase 2).storage remembered.gate.reads [.erase 2] = false ∧
      (Checked.resumeAt newItem () (afterErase 2) remembered crossingEdit expected).isNone ∧
    validate (afterErase 3).storage remembered.gate.reads [.erase 3] = true ∧
      (Checked.resumeAt newItem () (afterErase 3) remembered writerEdit expected).isNone ∧
    validate (afterErase 4).storage remembered.gate.reads [.erase 4] = true ∧
      (Checked.resumeAt newItem () (afterErase 4) remembered unrelatedEdit expected).isSome := by
  refine ⟨?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel

def onlyOldMover (r : Search.Read) (_ : Pattern) : Q Nat Bool :=
  .pure (decide (r.mover = mover))

theorem a_write_of_the_same_value_is_not_a_saved_crossing_grant :
    (Checked.fire (originalChoice.item addr readiness onlyOldMover writer) () originalWorld).isSome ∧
      (Checked.fire (reachedChoice.item addr readiness onlyOldMover writer) () reordered).isNone := by
  refine ⟨?_,?_⟩ <;> decide +kernel

def capPath := (CollectionWire.resolve (bag reached) [1,1,1]).getD []
def idlePath := (CollectionWire.resolve (bag reached) [1,1,0]).getD []
def replaceCap : Write Nat := .put (0,capPath) (wire cap)
def replaceIdle : Write Nat := .put (0,idlePath) (wire idle)
def recreateParent : List (Write Nat) := [.erase 0,.insert 0 expected]

def afterWrites (es : List (Write Nat)) : Checked.World Unit :=
  ⟨[],(stage (fun _ => true) reordered.storage es).getD reordered.storage,[]⟩

theorem replacementBatch :
    Batch (fun _ => true) reordered.storage [replaceCap] (afterWrites [replaceCap]).storage :=
  (batch_exact ..).mp (by rfl)

theorem siblingBatch :
    Batch (fun _ => true) reordered.storage [replaceIdle] (afterWrites [replaceIdle]).storage :=
  (batch_exact ..).mp (by rfl)

theorem recreateBatch :
    Batch (fun _ => true) reordered.storage recreateParent (afterWrites recreateParent).storage :=
  (batch_exact ..).mp (by rfl)

theorem selected_capability_replacement_is_not_retention :
    capPath ≠ [] ∧ capPath ≠ idlePath ∧
      (afterWrites [replaceCap]).storage.read addr = some expected ∧
      (Checked.resumeAt newItem () (afterWrites [replaceCap]) remembered
        replacementBatch expected).isSome ∧
      (reachedChoice.resumeHistorical addr readiness crossing writer () (afterWrites [replaceCap])
        reordered.storage remembered replacementBatch).isNone ∧
      (reachedChoice.resumeHistorical addr readiness crossing writer () (afterWrites [replaceIdle])
        reordered.storage remembered siblingBatch).isSome := by
  refine ⟨?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel

theorem equal_parent_recreation_is_not_retention :
    (afterWrites recreateParent).storage.read addr = some expected ∧
      (Checked.resumeAt newItem () (afterWrites recreateParent) remembered
        recreateBatch expected).isSome ∧
      (reachedChoice.resumeHistorical addr readiness crossing writer () (afterWrites recreateParent)
        reordered.storage remembered recreateBatch).isNone := by
  refine ⟨?_,?_,?_⟩ <;> decide +kernel

def bodyMembers := [cap,idle]
def internalOrder : Equiv.Perm (Fin bodyMembers.length) := Equiv.swap ⟨0,by decide⟩ ⟨1,by decide⟩
def internalLocation : Address Nat :=
  (0,(CollectionWire.resolve (bag original) [0,1]).getD [])
def interiorMoved : Checked.World Unit :=
  ⟨[],(BagReordering.publish? originalWorld.storage internalLocation bodyMembers none internalOrder
    (fun _ => true)).getD originalWorld.storage,[]⟩
def movedOnlyBody := [movedView,receiver]
def movedOnlyChoice : Selected movedOnlyBody .inward (0,1,1) :=
  ⟨⟨.bvar 0,[idle],movedView⟩,carried,rfl⟩

set_option maxRecDepth 8192 in
theorem witnessed_body_permutation_reselects_the_same_move :
    Batch (fun _ => true) originalWorld.storage
      [BagReordering.edit internalLocation bodyMembers none internalOrder] interiorMoved.storage ∧
    interiorMoved.storage.read addr = some (wire (bag movedOnlyBody)) ∧
    (Checked.fire oldItem () interiorMoved).isNone ∧
    (Checked.fire (movedOnlyChoice.item addr readiness crossing writer) () interiorMoved).isSome ∧
    (Checked.fire (movedOnlyChoice.item addr readiness onlyOldMover writer) () interiorMoved).isNone ∧
    originalChoice.next = movedOnlyChoice.next := by
  refine ⟨((BagReordering.publish_exact ..).mp (by rfl)).2,?_,?_,?_,?_,?_⟩ <;> decide +kernel

end Live

end Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.AmbientMobility.NestedAlignment.TypedControls

end
