import Lean.Data.Json
import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.RulePreparedSearch
import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.RuleObservationControls
import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.RuleDirectoryHeap
import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.RuleChoiceMultiplicity

/-! Compare stored-rule discovery and publication with portable labelled
observations. States and collected proofs are compared with multiplicity;
no serialized native handle numbers or enumeration order are prescribed. -/
namespace ReflectionVectors
open Lean
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting
open RuleSyntax RuleSyntax.Metagraph RuleDomains GroundLiveDispatcher Publication RulePositions
open RuleDomains.ClosedValues (T)
open RuleObservationControls (sym spelling capturing hosts)
open Mettapedia.Algorithms.Compression.FramedTree (Tree)
local instance : DecidableEq Tree := RuleDomains.Interchange.Ground.structuralEq

structure Fact where
  id : Nat
  value : String
  deriving FromJson
structure Expect where
  origin : Nat
  take : List Nat
  read : List Nat
  make : List Nat
  seen : List (List Nat)
  state : List Fact
  deriving FromJson
structure Quantity where
  word : String
  count : Nat
  deriving FromJson
structure Case where
  name : String
  atoms : List String
  take : List String
  read : List String
  make : List String
  placements : List (Option Nat)
  absent : List String
  counts : List Quantity
  collect : List String
  sites : List Nat
  deniedSites : List Nat
  deniedWrites : List Nat
  fresh : List Nat
  expected : List Expect
  deriving FromJson
structure Hit where
  origin : Nat
  occurrence : Nat
  start : Nat
  length : Nat
  dest : Nat
  seen : List Nat
  deriving FromJson
structure CaptureCase where
  name : String
  word : String
  letter : String
  copies : Nat
  port : Nat
  required : Nat
  sites : List Nat
  fresh : List Nat
  codec : Bool
  expected : List Hit
  deriving FromJson
structure WireCase where
  mutation : String
  depth : Nat
  valid : Bool
  deriving FromJson
structure EditCase where
  name : String
  editSite : Nat
  editPath : List Nat
  worker : Nat
  pin : Option String
  editGrant : Bool
  readGrant : Bool
  published : Bool
  value : Option String
  deriving FromJson
structure Suite where
  version : Nat
  programs : List Case
  captures : List CaptureCase
  wires : List WireCase
  edits : List EditCase
  deriving FromJson

structure Observation where
  origin : Nat
  taken : List (Slot Nat)
  read : List (Slot Nat)
  made : List (Slot Nat)
  seen : List (Finset (Slot Nat))
  contents : List (Nat × Tree)
  deriving DecidableEq
def root (i : Nat) : Slot Nat := .site (i,[])
def object (atoms : List String) : State T Nat :=
  ⟨(),[],Finset.range atoms.length, fun i => sym (atoms[i]?.getD "")⟩
def declared (v : Case) : Clause Unit :=
  let checks := v.absent.map (fun x => Check.predicate .none (sym x)) ++ v.counts.map (fun q => .count (sym q.word) q.count)
  ⟨⟨(),⟨v.take.map sym,v.read.map sym,[],checks,v.make.map sym⟩,v.collect.map sym⟩,
    v.placements.map (fun | none => .fresh | some i => .atTake i),[],[]⟩

def observe (result : Address Nat × Request Nat × State T Nat) : Observation :=
  let (a,r,t) := result
  ⟨a.1,r.selection.taken,r.selection.read,r.selection.made,r.seen,t.present.sort.map (fun i => (i,t.label i))⟩

def expect (v : Case) (e : Expect) : Except String Observation := do
  if e.make.length != v.placements.length || !(e.state.map Fact.id).Pairwise (· < ·) then
    throw "invalid expected destinations or unordered state identities"
  if e.seen.any (fun xs => !xs.Nodup) then throw "a collected occurrence set repeats an identity"
  return ⟨e.origin,e.take.map root,e.read.map root,
    v.placements.zipWith (fun p i => if p.isSome then .output (i,[]) else root i) e.make,
    e.seen.map (fun xs => (xs.map root).toFinset),e.state.map (fun f => (f.id,sym f.value))⟩

def kindKey : Tree → Fin 2
  | .leaf _ => 0
  | .node _ _ => 1

def prepared (s : State T Nat) (m : Policy) :=
  RulePreparedSearch.prepare kindKey m s (RuleOccurrenceBuckets.walk m s) (RuleOccurrenceBuckets.walk_exact m s)

def program (v : Case) : Except String Bool := do
  let c := declared v
  let found := RuleSearch.enumerate v.fresh.toFinset (FixedRuleReflection.bank RuleData.unit [c,c])
    (fun a => !v.deniedSites.contains a.1) (v.sites.map FixedRuleReflection.root) top none
    (fun w => !v.deniedWrites.contains w.address.1) (object v.atoms)
  let expected ← v.expected.mapM (expect v)
  let also := RulePreparedSearch.search (prepared (object v.atoms) top).probe v.fresh.toFinset
    (FixedRuleReflection.bank RuleData.unit [c,c]) (fun a => !v.deniedSites.contains a.1)
    (v.sites.map FixedRuleReflection.root) top none (fun w => !v.deniedWrites.contains w.address.1) (object v.atoms)
  return decide (found.map observe = (expected : Multiset Observation)) && decide (also.map observe = (expected : Multiset Observation))

structure CaptureWitness where
  origin : Nat
  occurrence : Nat
  start : Nat
  length : Nat
  dest : Nat
  seen : Finset (Slot Nat)
  deriving DecidableEq
def captureResult (needle : Char) (x : Address Nat × Request Nat × State T Nat) : Option CaptureWitness := do
  let (a,r,t) := x
  let [.site (o,[0])] := r.selection.read | none
  let [.site (out,[])] := r.selection.made | none
  let [cap] := r.captures | none
  let [seen] := r.seen | none
  if t.label out ≠ sym (String.singleton needle) || cap.value ≠ t.label out then none else
    some ⟨a.1,o,cap.start,cap.length,out,seen⟩

def captureCase (v : CaptureCase) : Except String Bool := do
  let [ch] := v.letter.toList | throw "capture letter must be one Unicode scalar"
  let c := capturing v.word ch v.port v.required
  let found := RuleSearch.enumerate v.fresh.toFinset (FixedRuleReflection.bank RuleData.unit [c,c])
    (fun _ => true) (v.sites.map FixedRuleReflection.root) anywhere (if v.codec then some spelling else none)
    (fun _ => true) (hosts v.word v.copies)
  if v.expected.any (fun h => !h.seen.Nodup) then throw "a captured set repeats an occurrence"
  let expect : List (Option CaptureWitness) := v.expected.map fun h =>
    some ⟨h.origin,h.occurrence,h.start,h.length,h.dest,(h.seen.map (fun o => Slot.site (o,[0]))).toFinset⟩
  let also := RulePreparedSearch.search (prepared (hosts v.word v.copies) anywhere).probe v.fresh.toFinset
    (FixedRuleReflection.bank RuleData.unit [c,c]) (fun _ => true) (v.sites.map FixedRuleReflection.root) anywhere
    (if v.codec then some spelling else none) (fun _ => true) (hosts v.word v.copies)
  return decide (found.map (captureResult ch) = (expect : Multiset _)) && decide (also.map (captureResult ch) = (expect : Multiset _))

def fieldEdit (t : Tree) (p : Path) (v : Tree) : Except String Tree :=
  match replace? t p v with | none => .error "mutation did not reach a field" | some changed => .ok changed

def wire (v : WireCase) : Except String Bool := do
  let c := RuleSelfEditControls.worker
  let data := (RuleData.clause RuleData.unit).write c
  let .node tag fields := data | throw "expected a record"
  let specimen ← match v.mutation with
    | "unchanged" => pure data
    | "extra-field" => pure (.node tag (fields++[sym "extra"]))
    | "wrong-head" => pure (.node [] fields)
    | "wrong-frame" => pure (.node tag (fields.set 0 (sym "broken")))
    | "truncated" => pure (.node tag fields.dropLast)
    | "inert" => pure (sym "data")
    | "noncanonical-slot" => fieldEdit data [7,0,0] (.leaf [false])
    | "invalid-regex" | "malformed-capture" =>
      let rich := (RuleData.clause RuleData.unit).write (capturing "a" 'a' 0 1)
      if v.mutation == "invalid-regex" then fieldEdit rich [8,0,1] (.node [true,false,true] [])
      else fieldEdit rich [9,0,1] (.leaf [])
    | _ => throw "unknown wire test"
  let shell : RuleDirectoryHeap.Shell := List.replicate v.depth ([true],[sym "sibling"],[])
  let bank : Store Nat := ⟨{0},fun _ => RuleDirectoryHeap.nest shell specimen⟩
  let path : Address Nat := (0,RuleDirectoryHeap.through shell)
  return (LiveRuleDispatch.read? RuleData.unit bank (fun _ => true) path).isSome == v.valid

def editCase (v : EditCase) : Except String Bool := do
  let before := RuleSelfEditControls.initial
  let loc : Address Nat := (v.editSite,v.editPath)
  let changed := GroundLiveDispatcher.run? (RuleHistory.self before) RuleSelfEditControls.access
    (RuleSelfEditControls.code 0) RuleSelfEditControls.selfPolicy none (fun _ => v.editGrant)
    before (RuleSelfEditControls.replaceAt loc)
  -- A refusal returns no successor; the caller retains its original store.
  let now := changed.getD before
  let site := RuleSelfEditControls.code v.worker
  let r := RuleSelfEditControls.replaceAt (RuleSelfEditControls.code 2)
  let ctx := { RuleObservationControls.ctx with
    policy := fun _ => RuleSelfEditControls.selfPolicy
    authority := fun _ _ => v.readGrant }
  let out ← match v.pin with
    | none => pure (GroundLiveDispatcher.run? (ctx.repository now) (ctx.authority now) site
        (ctx.policy now) none (ctx.writes now) now r)
    | some "old" => pure (PinnedRuleUse.commit? ctx now (site,RuleSelfEditControls.worker) r)
    | some "new" => pure (PinnedRuleUse.commit? ctx now (site,RuleSelfEditControls.updated) r)
    | some _ => throw "unknown pinned body"
  let expected ← match v.value with
    | none => pure none
    | some "old" => pure (some RuleSelfEditControls.old)
    | some "new" => pure (some RuleSelfEditControls.new_)
    | some _ => throw "unknown expected self-edit value"
  return changed.isSome == v.published && decide (out.map (fun s => s.label 2) = expected)

def suite (v : Suite) : Except String Nat := do
  if v.version != 1 || v.programs.isEmpty || v.captures.isEmpty || v.wires.isEmpty || v.edits.isEmpty then throw "unsupported or incomplete reflection suite"
  for c in v.programs do unless ← program c do throw s!"firing: {c.name}"
  for c in v.captures do unless ← captureCase c do throw s!"capture: {c.name}"
  for c in v.wires do unless ← wire c do throw s!"codec: {c.mutation}"
  for c in v.edits do unless ← editCase c do throw s!"edit: {c.name}"
  return v.programs.length+v.captures.length+v.wires.length+v.edits.length
end ReflectionVectors

def main (args : List String) : IO Unit := do
  let [file] := args | throw (IO.userError "expected one reflection vector file")
  let json ← IO.ofExcept (Lean.Json.parse (← IO.FS.readFile file))
  let v ← IO.ofExcept (Lean.fromJson? (α := ReflectionVectors.Suite) json)
  let n ← IO.ofExcept (ReflectionVectors.suite v)
  IO.println s!"{n} stored-rule vectors passed"
