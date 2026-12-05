import Mettapedia.Languages.MeTTa.SpaceTheory.HELiveEquationCommit
import Mettapedia.Languages.MeTTa.SpaceTheory.HEAddressedEquationControls

/-! Run the selected-firing checker on HE's original duplicate declaration
frontier. Expected verdicts refer to publication of that branch, not guest failures. -/
open Mettapedia.Algorithms.Compression.FramedTree (Tree)
open Mettapedia.Languages.MeTTa.HE
open Spec.Eval Spec.Eval.Steps
open Mettapedia.Languages.MeTTa.SpaceTheory
open HEAddressedEquationBranch HELiveEquationCommit
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph
open RuleDomains Publication StrategyReads
open Mettapedia.Machines.ReadOnlyQuery (run)
set_option autoImplicit false
local instance : DecidableEq Tree := RuleDomains.Interchange.Ground.structuralEq

private def b : Branch := ⟨HEAddressedEquationControls.call,FrontierControls.work 0,
  [FrontierControls.work 3],Completed.Frame.empty,Completed.Policy.unmarked⟩
theorem original_unifier : HEAddressedEquationBranch.ready b.policy b.call b.head b.frame :=
  ⟨rfl,.ordinary (.identical rfl)⟩

private def stop : Tree := .leaf [false]
private def go : Tree := .leaf [true]
private def other : Tree := .leaf [true,true]
private def host : Nat := FrontierControls.context.atoms.length
private def dst : Address Nat := (host,[1])
private def start (flag : Tree) := roots FrontierControls.context (.node [] [flag,b.old,b.old,go])
private def gate (strict : Bool) : TracedFiringPolicy.Strategy Nat Unit where
  config := .pure ()
  descend := fun _ tag n i => .pure (tag.isEmpty && n == 4 && i == 1)
  contracts := fun _ _ _ => .read ((host,[0]),.value) fun v =>
    .pure (if strict then decide (v = some (.value go)) else decide (v ≠ some (.value stop)))
private def writer (w : Write Nat) : Q Nat Bool := .read ((host,[3]),.value) fun v =>
  .pure (match w with
    | .put loc next => decide (loc = dst ∧ next = b.next ∧ v = some (.value go))
    | _ => false)

private inductive Verdict where | originNotRetained | notPublished | published
  deriving DecidableEq, Repr

private def exercise (name : String) (flag : Tree) (strict : Bool) (at_ : Address Nat) (edits : List (Write Nat))
    (expected : Verdict) (stable : Bool) : IO Unit := do
  let s := start flag
  let plan := candidate b 0 at_ (gate strict) writer
  let saved := LiveAddressed.Checked.remember plan s
  match h : stage (fun _ => true) s edits with
  | none => throw (IO.userError (name ++ ": invalid fixture edits"))
  | some t =>
    let world : LiveAddressed.Checked.World Nat := ⟨[],t,[]⟩
    let physical := (batch_exact ..).mp h
    let checked := publish? b id at_ (gate strict) writer world saved physical
    let fresh := LiveAddressed.Checked.fire plan 0 world
    let valid := validate t saved.gate.reads edits
    unless valid == stable do throw (IO.userError (name ++ ": wrong validation"))
    let outcome ← match checked with
      | none => do
        -- Reusing the number with identical contents fools the value-only check.
        if name == "recycled origin" then
          unless fresh.isSome && t.read (0,[]) == s.read (0,[]) do throw (IO.userError name)
        pure Verdict.originNotRetained
      | some none => do
        unless fresh.isNone do throw (IO.userError (name ++ ": fresh runner unexpectedly published"))
        pure Verdict.notPublished
      | some (some out) => do
        let some oracle := apply? t (.put at_ b.next) | throw (IO.userError (name ++ ": missing edit"))
        unless out.storage.live == oracle.live && (List.range (host+1)).all (fun o => out.storage.label o == oracle.label o) &&
            out.storage.read at_ == some b.next && out.storage.read (host,[2]) == some b.old &&
            out.log.map Prod.fst == [0] do throw (IO.userError (name ++ ": stale copy or wrong origin"))
        let some reference := fresh | throw (IO.userError (name ++ ": missing fresh runner"))
        unless out.knowledge == reference.knowledge && out.log == reference.log do throw (IO.userError name)
        pure Verdict.published
    unless outcome == expected do throw (IO.userError (name ++ ": " ++ reprStr outcome))

def main : IO Unit := do
  let tuple := compareWord FrontierControls.context b.call [] 0 24 id dst (tickets id dst (b.head::b.tail))
  unless tuple == some true do throw (IO.userError "the independent HE matcher did not produce both original occurrences")
  exercise "original" go true dst [] .published true
  exercise "irrelevant atom removed" go true dst [.erase 1] .published true
  exercise "other equal occurrence removed" go true dst [.erase 3] .published true
  exercise "selected occurrence removed" go true dst [.erase 0] .originNotRetained true
  exercise "recycled origin" go true dst [.erase 0,.insert 0 b.decl] .originNotRetained true
  exercise "changed guard with same result" go false dst [.put (host,[0]) other] .published false
  exercise "now held" go true dst [.put (host,[0]) stop] .notPublished false
  exercise "now demanded" stop true dst [.put (host,[0]) go] .published false
  exercise "writer revoked" go true dst [.put (host,[3]) stop] .notPublished true
  exercise "replaced original control" go true dst [.put dst stop] .notPublished false
  exercise "held equal sibling" go true (host,[2]) [] .notPublished true
  IO.println "11 HE commit cases: retained origin, current demand and exact writer; fresh execution and full copy checked."

