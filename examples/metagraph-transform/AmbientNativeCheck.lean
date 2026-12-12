import Lean.Data.Json
import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.AmbientOpeningControls
import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.AmbientMobilitySearch

/-! # Selected ambient firings for a native Transform comparison

Keep the literal body order: a consumer must apply the next choice to the
reached presentation, not a canonically sorted intermediate. The fixture
exports input shapes and observations, not the native replacement rules. -/

set_option autoImplicit false

namespace AmbientNativeCheck

open Lean
open Mettapedia.OSLF.MeTTaIL.Syntax (Pattern)
open Mettapedia.GSLT.Compilation.Hosting.Nested
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph
open AmbientMobility (ambient bag Direction)

private inductive Operation where
  | release | inward | outward

private def Operation.name : Operation → String
  | .release => "open"
  | .inward => "in"
  | .outward => "out"

private inductive Intervening where
  | none | revoke | unrelated

private def Intervening.name : Intervening → String
  | .none => "none"
  | .revoke => "revoke"
  | .unrelated => "unrelated"

private structure Move where
  op : Operation
  i : Nat
  j : Nat
  k : Nat
  boundary : String
  during : Intervening := .none

private def Move.livePermit (m : Move) : Option Pattern :=
  match m.during with
  | .revoke => none
  | _ => some (.fvar m.boundary)

private def Move.proposal (m : Move) (current : Pattern) : Option Pattern :=
  match m.op with
  | .release =>
      let permit (_ opener _ : Pattern) :=
        match opener with
        | .apply "AOpen" [wanted,_] => m.livePermit == some wanted
        | _ => false
      AmbientOpening.release permit m.i m.j current
  | .inward | .outward =>
      match current with
      | .collection .hashBag members none =>
          let d : Direction := match m.op with | .outward => .outward | _ => .inward
          (AmbientMobility.Search.roles members m.i m.j d).bind fun selection =>
            let permit := m.livePermit == some selection.name
            AmbientMobility.Search.result (fun _ _ _ _ => permit) members d (m.i,m.j,m.k)
      | _ => none

-- The constructors and finite bags of this ground fragment are inert
-- atoms in the fixture. The test does not lower open terms or binders.
mutual
  private def wire : Pattern → Option Json
    | .fvar symbol => some (toJson symbol)
    | .apply head children => (wireList children).map fun tail => Json.arr ((toJson head :: tail).toArray)
    | .collection .hashBag members none => (wireList members).map fun tail => Json.arr ((toJson "bag" :: tail).toArray)
    | _ => none

  private def wireList : List Pattern → Option (List Json)
    | [] => some []
    | head::tail => do return (← wire head) :: (← wireList tail)
end

private def printable (p : Pattern) : IO Json :=
  match wire p with
  | some value => pure value
  | none => throw (IO.userError "outside the ground ambient fixture grammar")

private structure Step where
  move : Move
  shape : Pattern
  applies : Bool

private def Step.emit (step : Step) (current : Pattern) (sealed : Bool) : IO (Json × Pattern) := do
  let found := step.move.proposal current
  unless found.isSome == step.applies do
    throw (IO.userError s!"wrong oracle applicability for {step.move.op.name}")
  let newer := if sealed then current else found.getD current
  let answer ← if sealed then pure Json.null else found.elim (pure Json.null) printable
  let kind := if found.isNone then "none" else if sealed then "refused" else "published"
  let m := step.move
  let entry ← printable step.shape
  let reached ← printable newer
  return (Json.mkObj [("op", toJson m.op.name), ("i", toJson m.i), ("j", toJson m.j), ("k", toJson m.k),
    ("permit", toJson m.boundary), ("during", toJson m.during.name), ("shape", entry),
    ("answer", answer), ("kind", toJson kind), ("reached", reached)], newer)

private def trace (label : String) (start : Pattern) (steps : List Step) (sealed := false) : IO Json := do
  let mut current := start
  let mut records := #[]
  for step in steps do
    let (entry,next) ← step.emit current sealed
    records := records.push entry
    current := next
  return Json.mkObj [("name", toJson label), ("start", ← printable start),
    ("sealed", toJson sealed), ("steps", Json.arr records)]

private def mustPropose (m : Move) (p : Pattern) : IO Pattern :=
  match m.proposal p with
  | some r => pure r
  | none => throw (IO.userError s!"missing reference {m.op.name} proposal")

private def world (name : String) (xs : List Pattern) : Pattern := ambient (.fvar name) (bag xs)
private def capability (op name : String) (continuation : Pattern) : Pattern := .apply op [.fvar name,continuation]

def main : IO Unit := do
  let first : Move := ⟨.release,0,1,0,"a",.none⟩
  let second : Move := ⟨.release,1,2,0,"b",.none⟩
  let enter : Move := ⟨.inward,1,3,0,"m",.none⟩
  let start := Ambients.toProcess Readiness.start
  let opened₁ ← mustPropose first start
  let opened₂ ← mustPropose second opened₁
  let release ← trace "two-opens-then-enter" start
    [⟨enter,opened₂,false⟩, ⟨first,start,true⟩, ⟨enter,opened₂,false⟩, ⟨second,opened₁,true⟩,
      ⟨{enter with boundary := "wrong"},opened₂,false⟩, ⟨{enter with during := .revoke},opened₂,false⟩,
      ⟨{enter with during := .unrelated},opened₂,true⟩]
  let sealed ← trace "sealed-enclosure" opened₂ [⟨enter,opened₂,true⟩] true

  let enter' : Move := ⟨.inward,0,2,1,"m",.none⟩
  let exit' : Move := ⟨.outward,1,0,0,"m",.none⟩
  let k := world "k" [Readiness.zero,capability "AIn" "m" (capability "AOut" "m" Readiness.zero)]
  let m := world "m" []
  let start' := bag [k,m,m,Readiness.zero]
  let entered ← mustPropose enter' start'
  let roundTrip ← trace "duplicate-receiver-round-trip" start'
    [⟨enter',start',true⟩, ⟨{exit' with during := .revoke},entered,false⟩, ⟨exit',entered,true⟩]

  let openOne : Move := ⟨.release,2,0,0,"a",.none⟩
  let box := Ambients.ambientOf Readiness.aWorld
  let op := Readiness.openCap "a"
  let copies := bag [box,op,op,box,m]
  let duplicates ← trace "duplicate-opener-and-box" copies [⟨openOne,copies,true⟩]
  IO.println (Json.arr #[release,sealed,roundTrip,duplicates]).compress

end AmbientNativeCheck

def main : IO Unit := AmbientNativeCheck.main
