module

public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.AmbientMobilitySearch

@[expose] public section

/-!
# Search results are the existing contained firings

Searching uses direct reads at the witness slots. For each admitted
choice, the same result can be obtained from the contained movement
relation, keeping the actual selected capability and participants.
-/

set_option autoImplicit false

namespace Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.AmbientMobility.Search

open Mettapedia.OSLF.MeTTaIL.Syntax (Pattern)
open Mettapedia.OSLF.Framework.RedexPosition (subtermAt plug)
open Mettapedia.GSLT.Compilation.Hosting.Nested (Context)
open Mettapedia.GSLT.Compilation.Hosting.Nested.Ambients (toProcess)
open Mettapedia.GSLT.Compilation.EvaluationWirePaths (wire)
open Mettapedia.Algorithms.Compression.FramedTree (Tree)
open RuleDomains RulePositions Publication
open RuleDomains.ClosedValues (ground)
open CollectionGradeGeometry (memberAt afterTake)
open ContainedCollectionMovement (Entry Departure enter exit enter_exact exit_exact replaceMember)
open BagOccurrencePairs (remainingSlot remaining_read)

private theorem replace_bag (xs : List Pattern) (i : Nat) (v : Pattern) (lt : i < xs.length) :
    replaceMember (bag xs) (.slot i) v = some (bag (xs.set i v)) := by
  simp [bag,replaceMember,lt]

theorem entry_replay (g : Grant) (xs : List Pattern) (i j k : Nat) (r : Read) (v : Pattern)
    (chosen : offered g xs .inward (i,j,k) = some (r,v)) :
    ∃ e : Entry, e ∈ enter (advance .inward r.name k) g (.member r.mover) .member (.slot j) [1] (bag xs) ∧
      e.move.origin = .slot i ∧ e.move.selected = r.mover ∧ e.move.delivered = v ∧
      e.next = patch xs (i,j,k) r v .inward := by
  obtain ⟨read,carry,allowed⟩ := (offered_exact ..).mp chosen
  obtain ⟨apart,mover,receiver,reached,body⟩ := roles_in.mp read
  have shape := (parts_exact ..).mp body
  let destination := bag (v :: r.members)
  let m : CollectionMovement.Move := ⟨.slot i,r.mover,v,bag (xs.eraseIdx i),destination⟩
  let entry : Entry := ⟨m,receiver,bag r.members,patch xs (i,j,k) r v .inward⟩
  have move : m ∈ CollectionMovement.moves (advance .inward r.name k) g (bag xs) (bag r.members)
      (.member r.mover) .member :=
    (CollectionMovement.moves_exact ..).mpr ⟨CollectionMovement.take_bag_at_index xs i _ mover rfl,carry,allowed,rfl⟩
  have target : subtermAt receiver [1] = some (bag r.members) := by rw [shape]; rfl
  have changed : plug receiver [1] destination = some (ambient r.name destination) := by rw [shape]; rfl
  have kept := (remaining_read xs apart).trans reached
  refine ⟨entry,(enter_exact ..).mpr ⟨reached,target,move,?_,_,changed,?_⟩,rfl,rfl,rfl,rfl⟩
  · intro eq
    exact apart (CollectionMovement.MemberId.slot.inj eq)
  · change replaceMember (bag (xs.eraseIdx i)) (afterTake (.slot i) (.slot j))
      (ambient r.name destination) = some (patch xs (i,j,k) r v .inward)
    rw [BagOccurrencePairs.afterTake_slot]
    exact replace_bag _ _ _ (List.getElem?_eq_some_iff.mp kept).1

theorem departure_replay (g : Grant) (xs : List Pattern) (i j k : Nat) (r : Read) (v : Pattern)
    (chosen : offered g xs .outward (i,j,k) = some (r,v)) :
    ∃ e : Departure, e ∈ exit (advance .outward r.name k) g (.member r.mover) .member (.slot i) [1] (bag xs) ∧
      e.pick.origin = .slot j ∧ e.pick.value = r.mover ∧ e.carried = v ∧
      e.next = patch xs (i,j,k) r v .outward := by
  obtain ⟨read,carry,allowed⟩ := (offered_exact ..).mp chosen
  obtain ⟨mover,holder,reached,body⟩ := roles_out.mp read
  have shape := (parts_exact ..).mp body
  let remaining := bag (r.members.eraseIdx j)
  let changed := ambient r.name remaining
  let dep : Departure := ⟨⟨.slot j,r.mover,remaining⟩,v,holder,bag r.members,
    bag (xs.set i changed),patch xs (i,j,k) r v .outward⟩
  have source : subtermAt holder [1] = some (bag r.members) := by rw [shape]; rfl
  have rebuilt : plug holder [1] remaining = some changed := by rw [shape]; rfl
  exact ⟨dep,(exit_exact ..).mpr ⟨reached,source,CollectionMovement.take_bag_at_index _ _ _ mover rfl,
    carry,allowed,⟨changed,rebuilt,replace_bag _ _ _ (List.getElem?_eq_some_iff.mp reached).1⟩,rfl⟩,rfl,rfl,rfl,rfl⟩

def rule (g : Grant) (d : Direction) (chosen : Key) : Pattern → List Pattern
  | .collection .hashBag xs none => (result g xs d chosen).toList
  | _ => []

/-- The selected search result is a local rule of the existing
publisher. The caller still grants the write at its reached address. -/
theorem publish {O : Type} [DecidableEq O] (g : Grant) (d : Direction) (chosen : Key)
    (w : AmbientWorld) (ctx : Context Pattern) (xs : List Pattern) (reads : toProcess w = bag xs)
    (u : Pattern) (hit : result g xs d chosen = some u)
    (s : Store O) (root : O) (live : root ∈ s.live)
    (host : s.label root = wire (toProcess (ctx.fill w)))
    (k : EquationStore Tree) (valid : ground.Models (a := ()) (b := ()) () k) (can : Write O → Bool) :
    ∃ path, CollectionWire.resolve (toProcess (ctx.fill w)) (position ctx) = some path ∧
      (can (.put (root,path) (wire u)) = true →
        Fires (E := CollectionPublication.E) (.parts anywhere (CollectionPublication.program (rule g d chosen))) ground
          ⟨(),k,s.live,s.label⟩
          ⟨(),k++[(wire (toProcess w),wire (toProcess w))],s.live,
            Function.update s.label root (wire (embed ctx w u))⟩ can) := by
  apply publishLocal ctx w (rule g d chosen) u _ s root live host k valid can
  rw [reads]
  exact Option.mem_toList.mpr hit

end Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.AmbientMobility.Search

end
