module

public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.AmbientMobility
import all Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.AmbientMobility

@[expose] public section

/-!
# Publish the ambient step where it occurs

The source world context determines a path through the existing
collection value. A local accepted result reflects to the source
capability step in that context. The same positional edit publishes
the result with one ordinary Transform firing.
-/

set_option autoImplicit false

namespace Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.AmbientMobility

open Mettapedia.OSLF.MeTTaIL.Syntax (Pattern)
open Mettapedia.OSLF.MeTTaIL.CanonicalBags
  (Same same_refl same_apply_congr same_collection_congr forall₂_same_of_map)
open Mettapedia.OSLF.Framework.RedexPosition (Position childAt children withChildAt subtermAt plug)
open Mettapedia.GSLT.Compilation.Hosting.Nested (Fires Context)
open Mettapedia.GSLT.Compilation.Hosting.Nested.Ambients (AmbientRule toProcess)
open Mettapedia.Algorithms.Compression.FramedTree (Tree)
open Mettapedia.GSLT.Compilation.EvaluationWirePaths (wire)
open RuleDomains RulePositions Publication
open RuleDomains.ClosedValues (ground)

def position : Context Pattern → Position
  | .hole => []
  | .inside _ atoms _ inner => atoms.length :: 1 :: position inner

def boundaryName (w : AmbientWorld) :=
  w.boundary.headD (.apply "AZero" [])

def embed (ctx : Context Pattern) (w : AmbientWorld) (p : Pattern) : Pattern :=
  match ctx with
  | .hole => p
  | .inside _ atoms beside inner =>
    bag (atoms ++ ambient (boundaryName (inner.fill w)) (embed inner w p) :: toProcess.ambientsOf beside)

private theorem bag_child (xs ys : List Pattern) (x : Pattern) :
    childAt (bag (xs++x::ys)) xs.length = some x := by
  change (xs++x::ys)[xs.length]? = _
  rw [List.getElem?_append_right (Nat.le_refl _),Nat.sub_self]
  rfl

private theorem bag_put (xs ys : List Pattern) (x u : Pattern) :
    withChildAt (bag (xs++x::ys)) xs.length u = some (bag (xs++u::ys)) := by
  simp [bag,withChildAt,List.set_append_right]

theorem embed_input (ctx : Context Pattern) (w : AmbientWorld) :
    embed ctx w (toProcess w) = toProcess (ctx.fill w) := by
  induction ctx with
  | hole => rfl
  | inside _ _ _ inner ih => simp only [embed,ih]; rfl

theorem reaches (ctx : Context Pattern) (w : AmbientWorld) :
    subtermAt (toProcess (ctx.fill w)) (position ctx) = some (toProcess w) := by
  induction ctx with
  | hole => rfl
  | inside _ atoms other inner ih =>
    change subtermAt (bag (atoms ++ ambient (boundaryName (inner.fill w))
      (toProcess (inner.fill w)) :: toProcess.ambientsOf other)) (atoms.length::1::position inner) = _
    rw [subtermAt,bag_child]
    exact ih

theorem fills (ctx : Context Pattern) (w : AmbientWorld) (p : Pattern) :
    plug (toProcess (ctx.fill w)) (position ctx) p = some (embed ctx w p) := by
  induction ctx with
  | hole => rfl
  | inside _ atoms other inner ih =>
    let name := boundaryName (inner.fill w)
    let old := ambient name (toProcess (inner.fill w))
    let suffix := toProcess.ambientsOf other
    change plug (bag (atoms++old::suffix)) (atoms.length::1::position inner) p = _
    have inside : plug old (1::position inner) p = some (ambient name (embed inner w p)) := by
      change (plug (toProcess (inner.fill w)) (position inner) p).bind
        (fun u => some (ambient name u)) = _
      rw [ih]
      rfl
    rw [plug,bag_child]
    simp only [Option.bind_some,inside]
    exact bag_put atoms suffix old (ambient name (embed inner w p))

theorem embed_readback (ctx : Context Pattern) {w v : AmbientWorld} (sameBoundary : w.boundary = v.boundary)
    {p : Pattern} (local_ : Same p (toProcess v)) : Same (embed ctx w p) (toProcess (ctx.fill v)) := by
  induction ctx with
  | hole => exact local_
  | inside _ atoms other inner ih =>
    have name : boundaryName (inner.fill w) = boundaryName (inner.fill v) := by
      cases inner
      · exact congrArg (fun b => b.headD (.apply "AZero" [])) sameBoundary
      · rfl
    have part : Same (ambient (boundaryName (inner.fill w)) (embed inner w p))
        (ambient (boundaryName (inner.fill v)) (toProcess (inner.fill v))) :=
      same_apply_congr _ (.cons (name ▸ same_refl _) (.cons ih .nil))
    apply same_collection_congr
    exact List.rel_append (R := Same) (forall₂_same_of_map rfl) (.cons part (forall₂_same_of_map rfl))

/-- Local rules of a world reuse one publisher and one world position
law. Program selection and physical authority are separate premises. -/
theorem publishLocal {O : Type} [DecidableEq O] (ctx : Context Pattern) (w : AmbientWorld)
    (rule : Pattern → List Pattern) (next : Pattern) (chosen : next ∈ rule (toProcess w))
    (storage : Store O) (root : O) (live : root ∈ storage.live)
    (host : storage.label root = wire (toProcess (ctx.fill w)))
    (k : EquationStore Tree) (valid : ground.Models (a := ()) (b := ()) () k) (can : Write O → Bool) :
    ∃ path, CollectionWire.resolve (toProcess (ctx.fill w)) (position ctx) = some path ∧
      (can (.put (root,path) (wire next)) = true →
        RuleDomains.Fires (E := CollectionPublication.E) (.parts anywhere (CollectionPublication.program rule)) ground
          ⟨(),k,storage.live,storage.label⟩
          ⟨(),k++[(wire (toProcess w),wire (toProcess w))],storage.live,
            Function.update storage.label root (wire (embed ctx w next))⟩ can) := by
  obtain ⟨path,layout,atPort⟩ := CollectionWire.read_exact (reaches ctx w)
  have rebuild := CollectionWire.put_exact (position ctx) next layout (fills ctx w next)
  exact ⟨path,layout,fun auth => CollectionPublication.put storage k can rule _ _ chosen
    (root,path) _ valid live (host ▸ atPort) (host ▸ rebuild) auth⟩

def localResult (s : Scene) (p : Crossing) : Direction → Pattern
  | .inward => (entered s p).next
  | .outward => (departed s p).next

def localRule (s : Scene) (p : Crossing) (g : Pattern → Pattern → Pattern → Pattern → Bool) :
    Direction → Pattern → List Pattern
  | .inward, t => (arrivals p g s.atoms.length (s.atoms.length+1) t).map ContainedCollectionMovement.Entry.next
  | .outward, t => (departures p g s.atoms.length p.receiverAtoms.length t).map ContainedCollectionMovement.Departure.next

def Allowed (s : Scene) (p : Crossing) (g : Pattern → Pattern → Pattern → Pattern → Bool) : Direction → Prop
  | .inward => g (toProcess (s.before p .inward)) (toProcess p.receiver)
      ((entered s p).move.selected) ((entered s p).move.delivered) = true
  | .outward => g (departed s p).source (toProcess (s.before p .outward))
      (departed s p).pick.value (departed s p).carried = true

/-- Every returned local result has the source contractum's shape,
and a refused grant has no result. This is for the selected pair in
the displayed representative, not for unselected syntax in a space. -/
theorem results_exact (s : Scene) (p : Crossing) (g : Pattern → Pattern → Pattern → Pattern → Bool)
    (d : Direction) (u : Pattern) :
    u ∈ localRule s p g d (toProcess (s.before p d)) ↔ u = localResult s p d ∧ Allowed s p g d := by
  cases d
  · constructor
    · intro hit
      obtain ⟨e,mem,rfl⟩ := List.mem_map.mp hit
      obtain ⟨rfl,allowed⟩ := (arrival_exact ..).mp mem
      exact ⟨rfl,allowed⟩
    · rintro ⟨rfl,allowed⟩
      exact List.mem_map_of_mem (realizes_entry s p g allowed)
  · constructor
    · intro hit
      obtain ⟨e,mem,rfl⟩ := List.mem_map.mp hit
      obtain ⟨rfl,allowed⟩ := (departure_exact ..).mp mem
      exact ⟨rfl,allowed⟩
    · rintro ⟨rfl,allowed⟩
      exact List.mem_map_of_mem (realizes_departure s p g allowed)

theorem readback (s : Scene) (p : Crossing) (d : Direction) (ctx : Context Pattern) :
    Same (embed ctx (s.before p d) (localResult s p d)) (toProcess (ctx.fill (s.after p d))) := by
  cases d
  · exact embed_readback ctx (w := s.before p .inward) (v := s.after p .inward) rfl (entry_readback s p)
  · exact embed_readback ctx (w := s.before p .outward) (v := s.after p .outward) rfl (departure_readback s p)

/-- One published replacement realizes the already selected source
reaction at any surrounding world depth. Neither a heated intermediate
nor a stand-in for an ambient is inserted into the host store. -/
theorem publish {O : Type} [DecidableEq O] (s : Scene) (p : Crossing) (d : Direction) (ctx : Context Pattern)
    (g : Pattern → Pattern → Pattern → Pattern → Bool) (admitted : Allowed s p g d)
    (storage : Store O) (root : O) (live : root ∈ storage.live)
    (host : storage.label root = wire (toProcess (ctx.fill (s.before p d))))
    (k : EquationStore Tree) (valid : ground.Models (a := ()) (b := ()) () k) (can : Write O → Bool) :
    ∃ path, CollectionWire.resolve (toProcess (ctx.fill (s.before p d))) (position ctx) = some path ∧
      (can (.put (root,path) (wire (localResult s p d))) = true →
        RuleDomains.Fires (E := CollectionPublication.E) (.parts anywhere (CollectionPublication.program
          (localRule s p g d))) ground ⟨(),k,storage.live,storage.label⟩
          ⟨(),k++[(wire (toProcess (s.before p d)),wire (toProcess (s.before p d)))],storage.live,
            Function.update storage.label root (wire (embed ctx (s.before p d) (localResult s p d)))⟩ can) := by
  have local_ := (results_exact s p g d _).mpr ⟨rfl,admitted⟩
  exact publishLocal ctx (s.before p d) (localRule s p g d) _ local_ storage root live host k valid can

end Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.AmbientMobility

end
