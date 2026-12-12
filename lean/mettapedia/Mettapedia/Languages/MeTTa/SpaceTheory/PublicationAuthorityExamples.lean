module

public import Mettapedia.Languages.MeTTa.SpaceTheory.EnteredPublication

import all Mettapedia.Languages.MeTTa.SpaceTheory.EnteredPublication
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
# A prepared firing does not carry a write facet

This firing takes two occurrences of the same definition, separated by an ordinary atom.
Both were found legitimately. Only the actual facet of the live module permits their removal.
An identical store in another instance and a stale occurrence snapshot both refuse the firing.
-/

set_option autoImplicit false

namespace Mettapedia.Languages.MeTTa.SpaceTheory.PublicationAuthority.Examples

open Mettapedia.Languages.MeTTa.OSLFCore (Atom)
open Mettapedia.Languages.MeTTa.Seal (Config Rights)
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting
open RuleSyntax.ComputedConditions (Condition RuleWithCondition)
open Mettapedia.Machines.TIsa.Derivation (Store Matcher)
open Mettapedia.Machines.TIsa.Derivation.Conditions
open FiringSchedule (Publication event)

def seals := HeadSealing.Registry.one (⟨7, "predict"⟩ : HeadSealing.Address Nat) 9

def protectedHeads : SealedHeads seals where
  names := fun home => if home = 7 then ["predict"] else []
  includes := by
    intro home name brand given
    have address := (HeadSealing.Registry.one_exact.mp given).1
    have inst := congrArg HeadSealing.Address.instanceId address
    have symbol := congrArg HeadSealing.Address.head address
    change home = 7 at inst
    change name = "predict" at symbol
    simp [inst, symbol]

def held (rights : Rights) : Config Atom := ⟨fun _ => [.cap 9 rights], 10, 0⟩

def law : Atom := .expression [.symbol "=", .expression [.symbol "predict"], .symbol "warm"]

def before : Store Atom := ⟨[(0, law), (1, .symbol "note"), (2, law)], 3⟩

def matcher : Matcher Atom Atom Nat :=
  ⟨0, fun register p value => if p = value then some register else none, fun _ p => some p⟩

def condition : Condition Nat Atom := ⟨.symbol "ready", 0, []⟩

def answers : Answers Nat Atom Atom Nat := ⟨⟨fun _ _ result => result⟩, fun _ _ => [.symbol "ready"]⟩

def rule : RuleWithCondition Nat Atom :=
  ⟨⟨PUnit.unit, ⟨[law, law], [], [], [], [.symbol "finished"]⟩, []⟩, [condition]⟩

def plan : SpecializedAsks matcher answers := SpecializedAsks.compile matcher answers (fun _ => true) [(rule, 0)]

def run (receiver : Nat) (live : Nat → Store Atom) (rights : Rights) : FiringSchedule.Packet Nat Atom Atom Nat :=
  FiringSchedule.follow (FiringCursor.compiled matcher answers [rule] plan) 64
    (permit protectedHeads (held rights) 3 [0] receiver 7 live) [.publish, .pass] (.run 1 before)

theorem facet_allows_both_disjoint_takes :
    (run 7 (fun _ => before) Rights.sealOnly).effects.map Publication.taken = [[0, 2]] ∧
      (run 7 (fun _ => before) Rights.sealOnly).rest.outcome? =
        some (.quiescent ⟨[(1, .symbol "note"), (3, .symbol "finished")], 4⟩) := by
  decide +kernel

theorem opening_facet_is_not_write_permission :
    (run 7 (fun _ => before) Rights.unsealOnly).effects = [] ∧
      (run 7 (fun _ => before) Rights.unsealOnly).todo = [.publish, .pass] := by
  decide +kernel

theorem identical_store_in_other_instance_refused :
    (run 8 (fun _ => before) Rights.sealOnly).effects = [] := by decide +kernel

theorem changing_snapshot_refuses_even_the_writer :
    (run 7 (fun _ => before.add (.symbol "later")) Rights.sealOnly).effects = [] := by decide +kernel

def equation : Atom := .expression [.symbol "=e", .symbol "Cold", .symbol "Warm"]

def addsEquation := event before (⟨⟨0, [], [], [], [equation]⟩, []⟩ : PointedMatch Atom Nat)

theorem equation_edit_needs_facet_even_without_taking_a_definition :
    permit protectedHeads (held Rights.unsealOnly) 3 [0] 7 7 (fun _ => before) addsEquation = false := by
  decide +kernel

section Handback

open Mettapedia.GSLT.Contracts.ReadWindowCuts (Cut)
open Mettapedia.Machines.VersionedValidation
open EnteredTheory

def history : History 1 Unit Unit := fun _ _ => ()
def query : Query Nat Atom Nat Atom Unit Unit := fun key => .pure (answers.list key.condition key.2)
def version := countingVersion history id

def readWorld : World 1 Nat Atom Atom Nat Unit Unit Unit :=
  ⟨matcher, answers.table, [rule], query, history, id, version, countingVersion_isVersioning,
    0, StampedAsks.capture plan, fun _ _ => true⟩

def receiver : EnteredPublication.Receiver 1 Nat :=
  ⟨fun _ => seals, fun _ => protectedHeads,
    fun snapshot => held (if snapshot.val = 0 then Rights.sealOnly else Rights.unsealOnly), fun _ _ => before⟩

def liveWorld := EnteredPublication.managed readWorld receiver 3 [0] 7 7
def paused := liveWorld.advance 0 [] (begin 0 .compiled (.run 1 before) [.publish, .pass])

/-- Keep the same continuation and read authority. Only the live facet differs. The
authorized writer publishes both takes; after losing that facet the same call is refused. -/
theorem handback_checks_current_facet :
    let retained := handback paused
    let active := liveWorld.advance 64 [] retained
    let refused := liveWorld.advance 64 [] (edit retained (1 : Cut 1))
    active.packet.effects.map Publication.taken = [[0, 2]] ∧
      refused.packet.effects.isEmpty = true ∧ refused.packet.todo = [.publish, .pass] ∧
      refused.snapshot = retained.snapshot := by
  decide +kernel

#print axioms handback_checks_current_facet

end Handback

end Mettapedia.Languages.MeTTa.SpaceTheory.PublicationAuthority.Examples

end
