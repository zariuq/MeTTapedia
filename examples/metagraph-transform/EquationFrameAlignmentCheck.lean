import Mettapedia.Languages.MeTTa.SpaceTheory.PeTTaNestedFrameControls
import Mettapedia.Languages.MeTTa.SpaceTheory.PeTTaHeadOccurrenceControls
import Mettapedia.Languages.MeTTa.SpaceTheory.PositionedHeadComparison

/-! Compare the two-table implementation with both a finite exhaustive
permutation oracle and a swap-based complete-word reference. This counts
accepted observations, not the native cost of recording them. -/
open Mettapedia.Logic.LP
open Mettapedia.Languages.MeTTa.PeTTa
open Mettapedia.Languages.MeTTa.SpaceTheory
open UnificationRenaming (rename)
open IntrinsicTypeFacts (TypeTerm signature named)
open ClauseHeadFrameAlignment
open ClauseHeadFrameControls
open ClauseHeadEvidenceControls (World)
open Mettapedia.Languages.MeTTa.OSLFCore (Atom)

private def expect (msg : String) (ok : Bool) : IO Unit := unless ok do throw (IO.userError msg)

private def alphabet := [0,1,2]
private def subst (perm : List Nat) (x : Nat) := perm[x]?.getD x

private def spec (xs ys : List (Packet Nat)) : Bool :=
  if xs.length != ys.length then false else
  let paired := xs.zip ys
  let termEq := alphabet.permutations.any fun p =>
    subst p 0 == 0 && paired.all fun (a,b) =>
      a.terms.label == b.terms.label &&
      decide (a.terms.fields.map (List.map (rename (subst p))) = b.terms.fields)
  let calls := alphabet.permutations.any fun p =>
    subst p 0 == 1 && paired.all fun (a,b) => a.lineage.map (subst p) == b.lineage
  termEq && calls

private def small (x y z : Nat) : Packet Nat :=
  ⟨[x,y],⟨(7,.beforeBody,0),[[.var x],[IndependentTypeOutput.row [.var y,.var z]]]⟩⟩

private def finiteCheck : IO Unit := do
  let some base := seed [(0,0)] [(0,1)] | throw (IO.userError "inconsistent fixture interface")
  let mut total := 0; let mut accepted := 0
  for x in alphabet do
    for y in alphabet do
      for z in alphabet do
        let a := small x y z
        for u in alphabet do
          for v in alphabet do
            for w in alphabet do
              for paired in [[(a,small u v w)],[(a,small u v w),(small y x z,small v u w)],
                  [(a,small u v w),(small z y x,small v u w)]] do
                let l := paired.map Prod.fst; let r := paired.map Prod.snd
                let answer := spec l r
                expect "finite-permutation differential" ((scan base l r).isSome == answer)
                expect "swap differential" (PeTTaFrameAlignmentReference.reference [(0,0)] [(0,1)] l r == answer)
                total := total+1
                if answer then accepted := accepted+1
  expect "positive and negative controls" (0 < accepted && accepted < total)
  IO.println s!"{total} finite two-sorted comparisons: {accepted} agree, {total-accepted} rejected"

private def app (h : String) (xs : List Atom) := Atom.expression (.symbol h :: xs)
private def eqn := app "=" [app "f" [app "head-choice" []],app "let"
  [.var "u",app "add-atom" [.symbol "&events",app "published" []],.symbol "yes"]]
private def atoms : List Atom := [.symbol "a",.symbol "b",eqn,.symbol "c",.symbol "d",.symbol "e",.symbol "f",eqn]
private def records : PeTTaHeadOccurrenceEvidence.Records ClauseHeadEvidenceControls.Goal Empty := fun i =>
  if i=2 ∨ i=7 then some ⟨eqn,ClauseHeadEvidenceControls.sample⟩ else none

private def unaryCall (ticket : Nat) : Invocation := ⟨[],ticket,named "f",[.var 40],[.var 40],none⟩

private def unaryRun (base : Nat) (call : Invocation) (cs : List (Nat × Plan)) :=
  let services := ClauseHeadEvidenceControls.engine (Sum.inr : String → ClauseHeadFrameControls.E)
  let offers := MainlineClauseExecution.offer 96
    (ClauseHeadEvidence.enriched (fun w => Here.mk call w) call.observed services) (fun _ => ClauseHeadEvidence.marked cs)
    call.retained call.head call.args call.destination
  Mettapedia.Machines.OrderedProtocol.Offers.observe (fun value _ => value)
    (fun d s => MainlineOpenApplication.Exit.constraintDelay s.world d) offers ⟨[],base⟩

private def verdict : Result → String
  | .accepted _ => "agree" | .unchecked => "unchecked" | .mismatch => "mismatch"

private def reachedCheck : IO Unit := do
  let some pinned := PeTTaHeadOccurrenceEvidence.capture records 0 atoms | throw (IO.userError "missing compilation")
  expect "sparse original declaration origins" (pinned.map Prod.fst == [2,7])
  let original := unaryRun 100 (unaryCall 8) pinned
  let marked := original.effects.filterMap (fun x => match x with | .inl e => some e | _ => none)
  let some e := marked[2]? | throw (IO.userError "missing original event")
  let c := unaryCall 17
  let some a := (unaryRun 800 c pinned).answers.head? | throw (IO.userError "missing independent answer")
  let claim : ClauseHeadComparison.Claim (Cut World) := ⟨2,800,⟨["first"],[]⟩,a.bindings⟩
  let recorded : ClauseHeadEvidence.Event (Cut World) := ⟨e.slot,e.site,e.firstName,⟨e.cut.world,[]⟩,e.projection⟩
  let chk := fun mark proposal => verdict (PeTTaOpenedBranchComparison.compare fixed records atoms
    e.cut.invocation c mark proposal)
  expect "actual freshened proposal" (chk recorded claim == "agree")
  expect "wrong world" (chk recorded {claim with cut := ⟨[],[]⟩} == "mismatch")
  expect "other duplicate" (chk recorded {claim with slot := 7} == "mismatch")
  expect "missing occurrence" (chk recorded {claim with slot := 9} == "unchecked")
  expect "missing projection" (chk {recorded with projection := none} claim == "unchecked")
  expect "not a body cut" (chk {recorded with site := .goal 0 .redo} claim == "unchecked")
  IO.println "pinned original body: 1 agreement, 2 mismatches and 3 unchecked controls"
  let dst : Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.Publication.Address Nat := (0,[0])
  let node := Mettapedia.Algorithms.Compression.FramedTree.Tree.leaf []
  let store : Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.Publication.Store Nat :=
    ⟨{0},fun _ => .node [] [node,node]⟩
  let policy : Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.LiveFiringPolicy.Strategy Nat :=
    ⟨[],fun _ _ _ i => i == 0,fun _ _ => true⟩
  let located := fun pos => ({recorded with cut := Cut.mk (pos, e.cut.world) []} :
    ClauseHeadEvidence.Event (Cut ((Nat × List Nat) × World)))
  let positionCheck := fun src actual target =>
    verdict (PositionedHeadComparison.compareAt policy store actual fixed records atoms e.cut.invocation c
      (located src) {claim with cut := Cut.mk (target,["first"]) []})
  expect "authorized position" (positionCheck dst node dst == "agree")
  expect "not the same addressed sibling" (positionCheck dst node (0,[1]) == "mismatch")
  expect "held position" (positionCheck (0,[1]) node (0,[1]) == "unchecked")
  expect "different original redex" (positionCheck dst (.leaf [true]) dst == "unchecked")
  IO.println "strategy: authorized location, wrong sibling, held sibling, stale redex controls passed"

def main : IO Unit := do
  finiteCheck
  reachedCheck
  let some l := word 100 8 9 | throw (IO.userError "left word declined")
  let some r := word 800 17 42 | throw (IO.userError "right word declined")
  let some all_ := scan fixed l r | throw (IO.userError "rejected original words")
  for i in [:l.length+1] do
    let some pre := scan fixed (l.take i) (r.take i) | throw (IO.userError "prefix mismatch")
    let some post := scan pre (l.drop i) (r.drop i) | throw (IO.userError "suffix mismatch")
    expect "retained variable map" (post.vars.forward.toList.all (fun (x,y) => all_.vars.forward[x]? == some y) &&
      post.vars.forward.size == all_.vars.forward.size)
    expect "retained call map" (post.calls.forward.toList.all (fun (x,y) => all_.calls.forward[x]? == some y) &&
      post.calls.forward.size == all_.calls.forward.size)
  IO.println s!"{l.length} original events; all {l.length+1} splits agree; {all_.vars.forward.size} variable pairs, {all_.calls.forward.size} call pairs"

