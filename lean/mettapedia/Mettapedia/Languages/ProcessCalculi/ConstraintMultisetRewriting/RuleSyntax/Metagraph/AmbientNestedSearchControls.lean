module

public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.AmbientNestedSearch
import all Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.AmbientNestedSearch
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
import all Init.Data.Char.Basic
import all Init.Data.ByteArray.Basic
import all Mathlib.Data.List.Sort
import all Mathlib.Logic.Equiv.Defs

@[expose] public section

/-!
# Reorder inside each selected compartment

Entry changes a capability index without changing its two outer slots.
Departure changes both the child and the capability index without
changing the holder's slot.
-/

set_option autoImplicit false
set_option maxHeartbeats 600000

namespace Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.AmbientMobility.NestedAlignment.Controls

open Mettapedia.OSLF.MeTTaIL.Syntax (Pattern)
open Mettapedia.OSLF.MeTTaIL.CanonicalBags (Same canon same_refl canon_apply canon_collection perm_of_sortLex_eq)
open Search (Grant child result observations search)

def idle : Pattern := .apply "AZero" []
def peer : Pattern := .apply "AOpen" [.fvar "other",idle]
def dock : Pattern := .fvar "dock"
def ship : Pattern := .fvar "ship"
def signal (d : Direction) : Pattern := .apply d.capability [dock,idle]
def swap : Equiv.Perm Nat := Equiv.swap 0 1
def id_ : Equiv.Perm Nat := Equiv.refl Nat

protected theorem cap_refl (p : Option Pattern) :
    Option.Rel CapSame (p.bind capabilityParts) (p.bind capabilityParts) := by
  cases p.bind capabilityParts with
  | none => exact .none
  | some a => exact .some ⟨rfl,rfl,same_refl a.2.2⟩
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.AmbientMobility.NestedAlignment.Controls (cap_refl)

private theorem swap_align (a a' b b' : Pattern) (h : Same a a') (g : Same b b') :
    Aligns swap [a,b] [b',a'] := by
  change canon a = canon a' at h
  change canon b = canon b' at g
  refine ⟨?_,fun i => ?_⟩
  · simpa only [BagSame,List.map_cons,List.map_nil,h,g] using (List.Perm.swap (canon b') (canon a') [])
  · match i with
    | 0 => exact congrArg some h
    | 1 => exact congrArg some g
    | k+2 => simp [swap,Equiv.swap_apply_def]

protected theorem swap_views (name a a' b b' : Pattern) (h : Same a a') (g : Same b b')
    (c : Option.Rel CapSame (capabilityParts a) (capabilityParts a'))
    (f : Option.Rel CapSame (capabilityParts b) (capabilityParts b')) :
    Views swap (some (ambient name (bag [a,b]))) (some (ambient name (bag [b',a']))) := by
  refine .some ⟨rfl,swap_align a a' b b' h g,fun i => ?_⟩
  match i with
  | 0 => exact c
  | 1 => exact f
  | k+2 => simp [swap,Equiv.swap_apply_def]
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.AmbientMobility.NestedAlignment.Controls (swap_views)

protected theorem world_swap (name a b : Pattern) :
    Views swap (some (ambient name (bag [a,b]))) (some (ambient name (bag [b,a]))) :=
  swap_views name a a b b (same_refl a) (same_refl b) (cap_refl (some a)) (cap_refl (some b))
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.AmbientMobility.NestedAlignment.Controls (world_swap)

def approaching := ambient ship (bag [signal .inward,idle])
def approaching' := ambient ship (bag [idle,signal .inward])
def receiver := ambient dock (bag [idle,peer])
def receiver' := ambient dock (bag [peer,idle])
def oldIn := [approaching,receiver]
def newIn := [approaching',receiver']

protected theorem approach_same : Same approaching approaching' :=
  ambient_same (swap_align _ _ _ _ (same_refl _) (same_refl _)).permutation
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.AmbientMobility.NestedAlignment.Controls (approach_same)

protected theorem receiver_same : Same receiver receiver' :=
  ambient_same (swap_align _ _ _ _ (same_refl _) (same_refl _)).permutation
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.AmbientMobility.NestedAlignment.Controls (receiver_same)

def enterTransport : Transport oldIn newIn where
  outer := id_
  body := fun _ => swap
  deeper := fun _ _ => id_
  root := ⟨by
    change (List.map canon oldIn).Perm (List.map canon newIn)
    simp only [oldIn,newIn,List.map_cons,List.map_nil,show canon approaching = canon approaching' from approach_same,
      show canon receiver = canon receiver' from receiver_same]
    exact .refl _,fun i => by
      match i with
      | 0 => exact congrArg some approach_same
      | 1 => exact congrArg some receiver_same
      | k+2 => rfl⟩
  box i := by
    match i with
    | 0 => exact world_swap ship (signal .inward) idle
    | 1 => exact world_swap dock idle peer
    | k+2 => exact .none
  member i j := by
    match i,j with
    | 0,0 | 0,1 | 1,0 | 1,1 => exact .none
    | 0,k+2 | 1,k+2 => simp [id_,swap,child,parts,bag,ambient,oldIn,newIn,approaching,approaching',
        receiver,receiver',Equiv.swap_apply_def,Views]
    | k+2,_ => exact .none

def leaving := ambient ship (bag [signal .outward,idle])
protected def leaving' := ambient ship (bag [idle,signal .outward])
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.AmbientMobility.NestedAlignment.Controls (leaving')
def holder := ambient dock (bag [leaving,peer])
def holder' := ambient dock (bag [peer,leaving'])
def oldOut := [holder]
def newOut := [holder']

protected theorem leaving_same : Same leaving leaving' :=
  ambient_same (swap_align _ _ _ _ (same_refl _) (same_refl _)).permutation
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.AmbientMobility.NestedAlignment.Controls (leaving_same)

protected theorem holder_body :
    Aligns swap [leaving,peer] [peer,leaving'] :=
  swap_align _ _ _ _ leaving_same (same_refl _)
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.AmbientMobility.NestedAlignment.Controls (holder_body)

protected theorem holder_same : Same holder holder' := ambient_same holder_body.permutation
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.AmbientMobility.NestedAlignment.Controls (holder_same)

protected theorem leaving_cap : Option.Rel CapSame (capabilityParts leaving) (capabilityParts leaving') :=
  .none
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.AmbientMobility.NestedAlignment.Controls (leaving_cap)

def exitTransport : Transport oldOut newOut where
  outer := id_
  body := fun _ => swap
  deeper := fun _ _ => swap
  root := ⟨by
    simp only [BagSame,oldOut,newOut,List.map_cons,List.map_nil,show canon holder = canon holder' from holder_same]
    exact .refl _,fun i => by cases i; exact congrArg some holder_same; rfl⟩
  box i := by
    cases i
    · exact swap_views dock leaving leaving' peer peer leaving_same (same_refl _) leaving_cap (cap_refl (some peer))
    · exact .none
  member i j := by
    match i,j with
    | 0,0 => exact world_swap ship (signal .outward) idle
    | 0,1 => exact .none
    | 0,k+2 => simp [id_,swap,Equiv.swap_apply_def,child,parts,oldOut,newOut,holder,holder',ambient,bag,Views]
    | k+1,_ => exact .none

def permit (_ _ _ _ : Pattern) := true
private theorem permit_respects : Respects permit := by unfold Respects; intros; rfl

theorem entry_relocates_only_the_chosen_body_slot :
    enterTransport.key .inward (0,1,0) = (0,1,1) ∧
      (0,1,0) ∈ search permit oldIn .inward ∧
      (0,1,0) ∉ search permit newIn .inward ∧
      (0,1,1) ∈ search permit newIn .inward ∧
      observations permit oldIn .inward = observations permit newIn .inward := by
  exact ⟨by decide_cbv,by decide +kernel,by decide +kernel,by decide +kernel,
    observations_transport permit permit_respects enterTransport _⟩

theorem exit_relocates_child_then_its_capability :
    exitTransport.key .outward (0,0,0) = (0,1,1) ∧
      (0,0,0) ∈ search permit oldOut .outward ∧
      (0,0,0) ∉ search permit newOut .outward ∧
      (0,1,1) ∈ search permit newOut .outward ∧
      observations permit oldOut .outward = observations permit newOut .outward := by
  exact ⟨by decide_cbv,by decide +kernel,by decide +kernel,by decide +kernel,
    observations_transport permit permit_respects exitTransport _⟩

def literalMover (_ _ mover _ : Pattern) := decide (mover = approaching)

theorem a_grant_that_observes_nested_order_can_distinguish :
    (result literalMover oldIn .inward (0,1,0)).isSome ∧
    (result literalMover newIn .inward (0,1,1)).isNone ∧ ¬ Respects literalMover := by
  refine ⟨by decide_cbv,by decide_cbv,fun lawful => ?_⟩
  have different : literalMover idle idle approaching idle ≠ literalMover idle idle approaching' idle := by decide_cbv
  exact different (lawful (same_refl _) (same_refl _) approach_same (same_refl _))

def otherSignal := Pattern.apply "AIn" [dock,peer]
def twoSignals := [ambient ship (bag [signal .inward,otherSignal]),receiver]
def twoSignals' := [ambient ship (bag [otherSignal,signal .inward]),receiver]

private theorem bag_conserves_same {xs ys : List Pattern} (s : Same (bag xs) (bag ys)) : BagSame xs ys := by
  unfold Same bag at s
  simp only [canon_collection,Pattern.collection.injEq,true_and,and_true] at s
  exact perm_of_sortLex_eq s

private theorem ambient_body_same {name p q : Pattern} (s : Same (ambient name p) (ambient name q)) : Same p q := by
  unfold Same ambient at s
  unfold Same
  simpa only [canon_apply,Pattern.apply.injEq,List.map_cons,List.map_nil,List.cons.injEq,and_true,true_and] using s

theorem a_stale_slot_can_fire_the_wrong_continuation :
    (result permit twoSignals' .inward (0,1,0)).isSome ∧
      (result permit twoSignals .inward (0,1,0)).map canon ≠
        (result permit twoSignals' .inward (0,1,0)).map canon ∧
      (result permit twoSignals .inward (0,1,0)).map canon =
        (result permit twoSignals' .inward (0,1,1)).map canon := by
  let newShip := ambient ship (bag [idle,otherSignal])
  let wrongShip := ambient ship (bag [peer,signal .inward])
  let expected := bag [ambient dock (bag [newShip,idle,peer])]
  let stale := bag [ambient dock (bag [wrongShip,idle,peer])]
  have first : result permit twoSignals .inward (0,1,0) = some expected := by decide_cbv
  have wrong : result permit twoSignals' .inward (0,1,0) = some stale := by decide_cbv
  have shifted : result permit twoSignals' .inward (0,1,1) = some expected := by decide_cbv
  rw [first,wrong,shifted]
  refine ⟨rfl,?_,rfl⟩
  intro same
  have root : Same expected stale := Option.some.inj same
  have docks : Same (ambient dock (bag [newShip,idle,peer])) (ambient dock (bag [wrongShip,idle,peer])) :=
    List.singleton_perm_singleton.mp (bag_conserves_same root)
  have children : ([canon newShip] ++ [canon idle,canon peer]).Perm
      ([canon wrongShip] ++ [canon idle,canon peer]) := bag_conserves_same (ambient_body_same docks)
  have ships : Same newShip wrongShip :=
    List.singleton_perm_singleton.mp ((List.perm_append_right_iff _).mp children)
  have contents : BagSame [idle,otherSignal] [peer,signal .inward] :=
    bag_conserves_same (ambient_body_same ships)
  have absent := contents.mem_iff.mp (by simp : canon idle ∈ [idle,otherSignal].map canon)
  simp [idle,peer,signal,Direction.capability,canon_apply] at absent

def rawName := bag [idle,peer]
def rearrangedRawName := bag [peer,idle]
def rawMover := ambient ship (bag [.apply "AIn" [rawName,idle]])

/-- Untyped input can put a collection where an ambient name was
expected. Its canonical value does not determine the raw test. -/
theorem raw_name_reads_cannot_be_replaced_by_canonical_equality :
    Same (ambient rawName (bag [])) (ambient rearrangedRawName (bag [])) ∧
      (result permit [rawMover,ambient rawName (bag [])] .inward (0,1,0)).isSome ∧
      (result permit [rawMover,ambient rearrangedRawName (bag [])] .inward (0,1,0)).isNone := by
  refine ⟨?_,by decide_cbv,by decide_cbv⟩
  unfold Same
  decide_cbv

end Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.AmbientMobility.NestedAlignment.Controls

end
