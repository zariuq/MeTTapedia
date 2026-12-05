import Lean.Data.Json
import Algorithms.MeTTa.Simple.Parser
import Mettapedia.Languages.MeTTa.SpaceTheory.HEIndexedEmissionVisit
import Mettapedia.Languages.MeTTa.SpaceTheory.HEEquationMemberVisits
import Mettapedia.Languages.MeTTa.SpaceTheory.HEEquationPrivateSharing

/-! Check the portable receipt vectors on actual bounded HE candidate
blocks. The native traversal is an input being checked, not an order chosen
by this program. This oracle neither interprets the returned guest bodies
nor recovers occurrence identity from equal output terms. -/
open Lean
open Algorithms.MeTTa.Simple.Parser (SExpr)
open Mettapedia.Languages.MeTTa.OSLFCore (Atom)
open Mettapedia.Languages.MeTTa.HE
open Spec.Eval Spec.Eval.Steps
open Mettapedia.Languages.MeTTa.SpaceTheory
open HEStampedEquationOrigins
open HEAddressedEquationBranch (Call)
open EquationVisits

structure Op where
  stopAfter : Option Nat
  denyCandidate : Option Nat
  deriving FromJson
structure ExpectedOffer where
  ordinal : Nat
  sourceRank : Nat
  body : String
  deriving FromJson
structure Expected where
  visits : List Nat
  word : List ExpectedOffer
  terminal : String
  coverage : String
  canonicalOrder : List Nat
  deriving FromJson
structure Sample where
  id : String
  entryAtoms : List String
  query : String
  operation : Op
  expected : Expected
  deriving FromJson
structure CutBlock where
  rank : Nat
  count : Nat
  deriving FromJson
structure Boundary where
  id : String
  base : String
  checked : List Nat
  «end» : String
  last : Option CutBlock := none
  matcherDepth : Nat
  observer : String
  want : String
  ranks : List Nat
  deriving FromJson
structure MemberItem where
  ordinal : Nat
  member : String
  rank : Nat
  body : String
  deriving FromJson
structure MemberCall where
  entryMembers : List String
  reason : String
  word : List MemberItem
  deriving FromJson
structure MembersFixture where
  query : String
  members : Json
  lookups : List MemberCall
  deriving FromJson
structure Suite where
  format : String
  visitorLookups : List Sample
  coverageControls : List Boundary
  memberLookup : MembersFixture
  deriving FromJson

private partial def atom : SExpr → Atom
  | .atom x => if x.startsWith "$" then .var (x.drop 1).toString else
      match x.toInt? with | some i => .grounded (.int i) | none => .symbol x
  | .list xs => .expression (xs.map atom)

private def parse (s : String) : IO Atom := do
  let stx ← IO.ofExcept ((Algorithms.MeTTa.Simple.Parser.parseSExprWithDetailed MeTTailCore.MeTTaSyntax.petta s).mapError (·.render))
  return atom stx

private def expect (ok : Bool) (label : String) : IO Unit := unless ok do throw (IO.userError label)

private def source (s : Sample) : IO (Entries × Call) := do
  let as ← s.entryAtoms.mapM parse
  let q ← parse s.query
  return (as.zipIdx.map (fun (t,i) => (2*i+1,t)),⟨[],[],Entry.Value.ofAtom q,.symbol "T",Completed.Frame.empty,[]⟩)

-- The fixture contains just two first-operand buckets. Unknown terms do
-- not acquire an exact key by the choice of hash function.
private def hash_ (s : IndexedEquationFrontier.Shape) : Fin 2 := if s.2.2="wanted" then 0 else 1

private def terminal : String → Option CutBlock → Option End
  | "producer-exhausted",none => some .exhausted
  | "visitor-stop",p => some (.cut .visitorStop (p.map (fun v => (v.rank,v.count))))
  | "interrupted",p => some (.cut .interrupted (p.map (fun v => (v.rank,v.count))))
  | "declined",p => some (.cut .declined (p.map (fun v => (v.rank,v.count))))
  | _,_ => none

private def checkStatus (s : Sample) (before : List Nat) (end_ : End) (d : Nat)
    (word : List Nat) (want : String) (ordered : Bool) : IO (List (Nat × Offer)) := do
  let (es,c) ← source s
  let f := HEIndexedEmissionVisit.matcher es c [] 0 d
  let skip := HEIndexedEmissionVisit.excludes hash_ es c.original.erase d
  let actual := assess es.length f skip before end_
  if end_ = .exhausted then
    let posted := HEIndexedEmissionVisit.closeWithPosting (IndexedEquationFrontier.compile hash_ (space es)) es c [] 0 d before
    let identify := fun (e : Nat × Offer) => (e.1,e.2.slot,ContextualData.equationWorkData e.2.work)
    let project : Status Offer → Nat × List (Nat × Nat × Atom) := fun v => match v with
      | .unchecked => (0,[])
      | .prefix_ _ xs => (1,xs.map identify)
      | .complete xs => (2,xs.map identify)
    expect (project actual == project posted) "prepared coverage differs from domain scan"
  match actual with
  | .unchecked => expect (want=="not-covered" && word.isEmpty) s.id; return []
  | .prefix_ _ xs => expect (want=="prefix-only" && xs.map Prod.fst == word) s.id; return xs
  | .complete xs =>
    let some canonical := HEEquationEmission.captureAtEmission es c [] 0 d | throw (IO.userError ("unresolved canonical "++s.id))
    let ids := canonical.map (·.work.position)
    expect (want=="complete-bag" || want=="complete-declaration-order" || want=="different-declaration-order") s.id
    expect (xs.map Prod.fst == word && ids == s.expected.canonicalOrder && word.mergeSort == ids) s.id
    if ordered then expect ((word == ids) == (want=="complete-declaration-order")) s.id
    else expect (want=="complete-bag") s.id
    for (i,o) in xs do expect (o.work.position==i && o.slot==2*i+1) ("wrong source coordinate "++s.id)
    return xs

private def visit (s : Sample) : IO Unit := do
  let checks := s.expected.visits.filter (fun i => some i != s.operation.denyCandidate)
  let (before,last) ← match s.operation.stopAfter with
    | none => pure (checks,none)
    | some k => do
      let some i := checks.getLast? | throw (IO.userError "empty stop")
      expect (k == s.expected.word.length && k>0) s.id
      pure (checks.dropLast,some (CutBlock.mk i 1))
  let some end_ := terminal s.expected.terminal last | throw (IO.userError "unknown terminal")
  let xs ← checkStatus s before end_ 32 (s.expected.word.map ExpectedOffer.sourceRank) s.expected.coverage false
  for ((_,o),e) in xs.zip s.expected.word do
    let body ← parse e.body
    expect (o.work.body == body) ("wrong unevaluated body "++s.id)
  expect (s.expected.word.map ExpectedOffer.ordinal == List.range xs.length) ("wrong ordinal "++s.id)

private def membersCheck (fixture : MembersFixture) : IO Unit := do
  let q ← parse fixture.query
  let c : Call := ⟨[],[],Entry.Value.ofAtom q,.symbol "T",Completed.Frame.empty,[]⟩
  for original in fixture.lookups do
    let mut reports : List (String × Status Offer) := []
    for m in original.entryMembers do
      let code : List String ← IO.ofExcept (fixture.members.getObjValAs? _ m)
      let es := (← code.mapM parse).zipIdx.map (fun (t,i) => (i,t))
      let f := HEIndexedEmissionVisit.matcher es c [] 0 32
      reports := reports ++ [(m,assess es.length f (HEIndexedEmissionVisit.excludes hash_ es q 32)
        (List.range es.length) .exhausted)]
    let plan := original.entryMembers
    let .complete word := EquationMemberVisits.assess plan reports | throw (IO.userError "incomplete member frontier")
    expect (word.length==original.word.length && original.reason=="producer-exhausted") "wrong member length"
    for (((m,rank,o),claim),emitted) in (word.zip original.word).zipIdx do
      expect (claim.ordinal==emitted && m==claim.member && rank==claim.rank &&
        o.work.body == (← parse claim.body)) "wrong member-qualified emission"
    -- Each member's local ranks start at zero. End of the first alone
    -- cannot establish exhaustion of the remaining imports.
    for bad in [reports.take 1,reports.reverse,reports++reports,("wrong member",.complete [])::reports.drop 1] do
      let .unchecked := EquationMemberVisits.assess plan bad | throw (IO.userError "invalid member history accepted")
    let [first,second,third] := reports | throw (IO.userError "expected three members")
    let .complete middle := second.2 | throw (IO.userError "missing middle word")
    let stop := (second.1,Verdict.prefix_ Reason.visitorStop (middle.take 1))
    let .prefix_ .visitorStop prefixWord := EquationMemberVisits.assess plan [first,stop]
      | throw (IO.userError "legitimate partial member was lost")
    expect (prefixWord.map Prod.fst == [first.1,first.1,second.1]) "partial member includes wrong offers"
    let .unchecked := EquationMemberVisits.assess plan [first,stop,third] | throw (IO.userError "reported visits after stop")
  IO.println s!"{fixture.lookups.length} composed member histories, including partial-member and stale-member controls."

private def nameControls : IO Unit := do
  let real := Space.ofList []
  let a := EquationBatchAllocation.allocate real ["caller"] 0
  let b := EquationBatchAllocation.allocate real ["caller"] 18
  let alphabet : List HEEquationPrivateSharing.Mixed := [.inl "caller",.inr (0,"x"),.inr (1,"x"),.inr (1,"y")]
  let rec words : Nat → List (List HEEquationPrivateSharing.Mixed)
    | 0 => [[]]
    | n+1 => (words n).flatMap (fun t => alphabet.map (·::t))
  let mut total := 0; let mut rejected := 0
  for n in [:6] do
    for us in words n do
      let simple := HEEquationPrivateSharing.canShare (HEEquationPrivateSharing.privates us)
      let l := us.map (HEEquationPrivateSharing.mixed (HEEquationPrivateSharing.global a))
      let r := us.map (HEEquationPrivateSharing.mixed (HEEquationPrivateSharing.local_ b))
      let oracle := Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.NameAlignment.align
        ({"caller"} : Finset String) l r
      expect (simple == oracle.isSome) "private/caller partition differential"
      total := total+1
      if !simple then rejected := rejected+1
  expect (rejected>0 && rejected<total) "no sharing boundary"
  IO.println s!"{total} private-use words against a caller-fixing permutation; {rejected} rejected."

private def coverageSweep : IO Unit := do
  let values : List (Option (List Nat)) := [none,some [],some [7],some [7,7]]
  let rec words : Nat → List (List Nat)
    | 0 => [[]]
    | n+1 => (words n).flatMap (fun t => [0,1,2].map (·::t))
  let mut total := 0; let mut accepted := 0
  for x in values do
    for y in values do
      for z in values do
        let f := fun (i : Nat) => ([x,y,z][i]?).join
        let skip := fun i => f i == some []
        let oracle := run f [0,1,2]
        for n in [:4] do
          for observed in words n do
            let reference : Status Nat := match run f observed,oracle with
              | some w,some all_ => if w.Perm all_ then .complete w else .unchecked
              | _,_ => .unchecked
            let actual := assess 3 f skip observed .exhausted
            expect (actual == reference) "complete frontier differs from full labelled occurrence multiset"
            total := total+1
            if let .complete _ := actual then accepted := accepted+1
  expect (accepted>0 && accepted<total) "no coverage separation"
  IO.println s!"{total} finite completion checks against independent labelled-bag comparison; {accepted} accepted."

def main (args : List String) : IO Unit := do
  let [path] := args | throw (IO.userError "expected emission-vectors.json")
  let data : Suite ← IO.ofExcept (Json.parse (← IO.FS.readFile path) >>= fromJson?)
  expect (data.format == "metta-equation-emission/1") "wrong vector format"
  data.visitorLookups.forM visit
  for sample in data.coverageControls do
    let some s := data.visitorLookups.find? (fun v => v.id==sample.base) | throw (IO.userError sample.base)
    let some end_ := terminal sample.end sample.last | throw (IO.userError sample.end)
    let _ ← checkStatus s sample.checked end_ sample.matcherDepth sample.ranks sample.want (sample.observer=="declaration-word")
  membersCheck data.memberLookup
  nameControls
  coverageSweep
  IO.println s!"{data.visitorLookups.length} original indexed lookup words; {data.coverageControls.length} coverage and cut controls."

