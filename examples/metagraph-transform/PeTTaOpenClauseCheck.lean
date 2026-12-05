import Mettapedia.Languages.MeTTa.SpaceTheory.PeTTaOpenClauseOrder

/-! Run the three order criteria and the actual cell matcher on the two
separating examples. A visit budget counts original attempts, not hits. -/
namespace OpenClauseCheck
open Mettapedia.Languages.MeTTa.OSLFCore (Atom)
open Mettapedia.Languages.MeTTa.PeTTa
open ValuePatternLanguage.Cells (pair overlapCells)
open ListView (tellArguments unifierReading patternReading)
open Mettapedia.Languages.MeTTa.SpaceTheory
open PeTTaStoredApplication (Slot)
open ValuePatternProbes (Axis Answer)
open PeTTaOpenClauseOrder (Frames attempt)
def s (n : String) := Atom.symbol n
def x (n : String) := Atom.var n
def cell (a b : Atom) := Atom.expression [s "cons",a,b]
def slot (n : Nat) (p : Atom) : Slot := (n,⟨"f",[p],s ("body"++toString n)⟩)
def require (b : Bool) (why : String) : IO Unit := unless b do throw <| IO.userError why
def ids (word : List PeTTaOpenClauseOrder.Offer) := word.map Prod.fst
def obs (word : List PeTTaOpenClauseOrder.Offer) :=
  word.map fun (rank,b) => (rank,b.val)
def permit : PeTTaClausePostings.Allow := fun _ _ _ _ => true
def hash_ : ValuePatternProbes.Key → Fin 7
  | .symbol name => ⟨name.length%7,Nat.mod_lt _ (by decide)⟩
  | .arity n => ⟨n%7,Nat.mod_lt _ (by decide)⟩

def trials : IO Unit := do
  let simple := [slot 0 (s "a"),slot 1 (s "b")]
  let dotted := [slot 0 (cell (x "x") (s "b")),slot 1 (cell (s "a") (x "y"))]
  let wrapped := [slot 0 (.expression [s "tag",s "a"]),slot 1 (.expression [s "tag",s "b"])]
  let input := [x "CALLER"]
  let .some anchored := unifierReading.tell unifierReading.empty (x "CALLER",pair (s "a") (s "b"))
    | throw <| IO.userError "could not construct concrete non-list tail"
  let empty : Frames := fun _ => patternReading.empty
  let onCell : Frames := fun _ => anchored
  let axes : List PeTTaClausePostings.Probe :=
    [⟨0,[]⟩,⟨0,[Axis.port 0]⟩,⟨0,[Axis.port 1]⟩,⟨0,[.first]⟩,⟨0,[.rest]⟩,⟨0,[.rest,.port 0]⟩]
  for word in [simple,dotted,wrapped] do
    for vs in [input,[s "a"],[s "different"],[.expression [s "tag",x "CALLER"]],[],[.expression []]] do
      for frames in [empty,onCell] do
        for plan in [word,word.reverse] do
          let source := plan.filterMap (attempt frames vs)
          let get := fun q => PeTTaOpenClauseOrder.observeOpen q vs
          for coords in [axes,axes.reverse,[]] do
            let tables := PeTTaClausePostings.compiled hash_ permit (PeTTaRelativeClauseOrder.shape plan) coords
            let reached := PeTTaClausePostings.collect hash_ tables plan (attempt frames vs) get
            require (obs reached == obs source) "index changed open source order or the actual returned binding list"
  require ((ValuePatternLanguage.overlap [cell (x "x") (s "b")] [cell (s "a") (x "y")]).isNone) "not proper-list disjoint"
  require (overlapCells [cell (x "x") (s "b")] [cell (s "a") (x "y")] == some [pair (s "a") (s "b")]) "wrong cell witness"
  require ((PeTTaOpenClauseOrder.fixedOrder simple.reverse).isNone && (PeTTaOpenClauseOrder.fixedOrder dotted.reverse).isSome)
    "anchored-cell order is not the proper-value order"
  require (!PeTTaOpenClauseOrder.freeOrder simple.reverse && PeTTaOpenClauseOrder.freeOrder simple) "open call did not distinguish order"
  require (ids (dotted.filterMap (attempt onCell input))==[0,1] &&
    ids (dotted.reverse.filterMap (attempt onCell input))==[1,0]) "improper anchored call"
  require (ids (simple.filterMap (attempt empty input))==[0,1] &&
    ids (simple.reverse.filterMap (attempt empty input))==[1,0]) "original alternatives did not bind independently"
  let q : PeTTaClausePostings.Probe := ⟨0,[.port 1]⟩
  let tables := PeTTaClausePostings.compiled hash_ permit (PeTTaRelativeClauseOrder.shape wrapped) [q]
  require (PeTTaClausePostings.question q input==.absent && PeTTaOpenClauseOrder.observeOpen q input==.pending &&
    (PeTTaClausePostings.collect hash_ tables wrapped (attempt empty input) (fun k => PeTTaClausePostings.question k input)).isEmpty &&
    ids (wrapped.filterMap (attempt empty input))==[0,1]) "rigid-missing vs live-unknown descendant"
  let closed := [s "a"]
  require (ids (simple.filterMap (attempt empty closed)) == ids (simple.reverse.filterMap (attempt empty closed)) &&
    ids ((simple.take 1).filterMap (attempt empty closed)) == [0] &&
    ((simple.reverse.take 1).filterMap (attempt empty closed)).isEmpty) "one attempted clause is not one emitted answer"
  IO.println "216 scheduled open comparisons preserved order and bindings; improper, unknown-prefix and attempt-budget controls passed."

end OpenClauseCheck
def main : IO Unit := OpenClauseCheck.trials

