module

public import Mettapedia.GSLT.Compilation.Correctness.FormationActionProofTargets
public import Mettapedia.GSLT.Compilation.Correctness.InferenceVisitControls
public import Mettapedia.Validation.GSLT.FormationActions
meta import Mettapedia.GSLT.Compilation.Correctness.FormationActionProofTargets
meta import Mettapedia.GSLT.Compilation.Correctness.InferenceVisitControls
meta import Mettapedia.Validation.GSLT.FormationActions

/-!
# Transport of alternative readings along two extensions

The competing readings of Give, Under, Grow and Trim share their
authored names. The receiving ordinals follow the selected constructors,
including the two local calls in Under. A separate example introduces
two genuinely equal clauses at distinct receiving positions.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Validation.GSLT.FormationActions.Search

open Mettapedia.OSLF.MeTTaIL.Syntax (Pattern)
open Mettapedia.GSLT.LanguageDef.ModuleSource
open Mettapedia.GSLT.Compilation.Correctness
open Mettapedia.GSLT.Compilation.Correctness.FormationLaws
open AuthoredStages.Structural (Table)
open Patterns.Closed (Proposal)
open Transport
open Inventory (Inputs stage word receipt)

/-- Copy just the first ordinary clause. The repeated judgment
declaration itself would make lookup ambiguous. -/
def doubled (files : Inputs) : Inputs :=
  let copy (p : Owned.Placement Judgments.Blocks) :=
    let xs := p.declaration.inferences
    {p with declaration.inferences := xs ++ xs.take 1}
  {files with main.declarations :=
    files.main.declarations.map fun row => (row.1,row.2.map copy)}

open Identification in
def duplicates : Except String Bool := do
  let P ← Identification.stage original false false
  let Q ← Inventory.stage (doubled (file receiving true false)) "Pairs"
  let wrong ← Identification.stage receiving true true
  let plans := Plan.search P Q identify.symbols
  let moves := Plan.arrows P Q identify.symbols
  let indices := moves.map fun f => (List.range P.rules.length).map f.index
  let expected := [[1,2,0,4],[1,2,3,4]]
  return plans.map (·.rules) == expected && indices == expected &&
    plans.all (fun d => d.heads == [1,0]) &&
    (Plan.search P wrong identify.symbols).isEmpty

#guard duplicates.toOption == some true

open Identification in
def apartProof (P : Stage) (y : Pattern) : Option (Certified P) := do
  let i ← Judgments.Meaning.declIndex P.heads "conv"
  let x := lit "A"
  let q : P.goal := ⟨(0:Nat),[],(i,args original x y)⟩
  let proposal := proof original P.program x y "Apart"
  match made : Patterns.Closed.issue P.program .empty 1 [] proposal with
  | none => none
  | some c =>
    if valid : P.replay c q then
      some (Certified.ofReceipt (P := P) [] q c rfl (Patterns.Closed.issue_checked made) valid)
    else none

open Identification in
/-- Both images of the formation clause are available for the test
A versus C. Identifying A and B loses both images for A versus B. -/
def distinguished : Option Bool := do
  let P ← (Identification.stage original false false).toOption
  let Q ← (Inventory.stage (doubled (file receiving false false)) "Pairs").toOption
  let i :: _ := List.finRange (Plan.count P) | none
  let survives ← apartProof P (lit "C")
  let lost ← apartProof P (lit "B")
  let targets := Plan.proofTargets P Q identify.symbols [] 0
  return targets survives i == [0,3] && (targets lost i).isEmpty

#guard distinguished == some true

/-- Only the equation labels of fresh application instances need
renaming here. The given address map is the identity on the raw equations. -/
def symbols (P Q : Stage) : Table where
  equations := (P.base.family.signature.equations.zip Q.base.family.signature.equations).map
    fun (x,y) => (x.name,y.name)

def crossing (P Q : Stage) (d : Plan) (src dst : Nat) :=
  let crossed := {d with rules := d.rules.set src dst}
  !(crossed.read P Q).isSome

def inclusion (P Q : Stage) (expected : List Nat) : Except String (Arrow P Q) := do
  let ts := symbols P Q
  let [d] := Plan.search P Q ts | do
    let js := (List.finRange (Plan.count P)).map (Plan.ruleTargets P Q ts [])
    throw s!"expected a unique declaration plan for {ts.equations}, found targets {js}"
  unless d.rules == expected do throw s!"received different rule positions {d.rules}"
  let [f] := Plan.arrows P Q ts | do
    let ok := ts.verify P.base.family.signature Q.base.family.signature
    throw s!"the declaration plan has no object action for {ts.equations}, symbols verified {ok}"
  unless (List.range P.rules.length).map f.index == expected do throw "the read arrow moved"
  let giveAt := if P.original.length == 9 then 2 else 3
  let localAt := giveAt + 3
  unless crossing P Q d giveAt (f.index giveAt + 1) && crossing P Q d localAt (f.index localAt + 1) &&
      crossing P Q d P.original.length (Q.original.length+1) do
    throw "a crossed constructor survived"
  unless (Plan.search P Q ts [1,0]).isEmpty do throw "an equation changed its source address"
  return f

/-- The order of equation choices depends on the number of eligible
constructors. Find the visit by both actual operands at its law. -/
def growth (P : Stage) (left right : Pattern) : Except String Nat := do
  let [i] := (List.finRange P.promoted.length).filter fun i =>
    let r := P.promoted.get i
    r.position == 0 && r.rule.left == left && r.rule.right == right
    | throw "no unique growth reading for the supplied operands"
  return P.number i

def redBlue (P Q : Stage) (f : Arrow P Q) : Except String Unit := do
  let mixed : Proposal := .apply 4 [] [.apply 2 [] [],.apply 3 [] []]
  let give ← receipt f "both" [] mixed
  unless word give == [(true,5),(true,3),(true,4)] do throw "Give readings changed"
  if (receipt f "both" [] (.apply 4 [] [.apply 2 [] [],.apply 2 [] []])).isOk then
    throw "two copies of the Red reading proved a Blue request"
  let under ← receipt f "underScope" [] (.apply 8 [] [.hyp 0])
  unless word under == [(true,9),(false,0)] do throw "local assumption moved"
  if (receipt f "underScope" [] (.apply 7 [] [.hyp 0])).isOk then
    throw "different local collection readings were conflated"
  let tuple := Pattern.apply "Here" []
  let lit (n : Nat) := Pattern.collection .vec (List.replicate n (.apply "First" [])) none
  let left := Pattern.apply "Blue" [lit 1]
  let right := Pattern.apply "Red" [lit 2]
  let src ← growth P left right
  let dst ← growth Q left right
  let proof : Proposal := .apply src [tuple] [.apply 0 [] [],.apply 1 [] []]
  let grow ← receipt f "conv" [left,right,tuple] proof
  unless word grow == [(true,dst),(true,1),(true,2)] do
    throw "Grow moved to the wrong diagonal proofs"

def chain (docs : Inputs) : Except String Unit := do
  let P ← stage docs "Syntax"
  let Q ← stage docs "Extended"
  let R ← stage docs "Reuse"
  let orig := List.range' 1 9
  let first ← inclusion P Q (orig ++ List.range' 11 6)
  let second ← inclusion Q R (List.range 11 ++ List.range' 12 6)
  let direct ← inclusion P R (orig ++ List.range' 12 6)
  let via := first.comp second
  unless (List.range P.rules.length).all (fun i => via.index i == direct.index i) do
    throw "direct and composite images disagree"
  redBlue P Q first
  redBlue P R via
  redBlue P R direct

def verify : Except String Unit := do
  let some reader := ModuleGrammar.Notation.moduleReader | throw "no grammar"
  let some docs := reader.packed ⟨[],InferenceVisits.Controls.text⟩ 4096 ModuleGrammar.Proofs.decode
    | throw "incomplete packed chart"
  if docs.isEmpty then throw "missing input"
  for pair in docs do chain pair.2

end Mettapedia.Validation.GSLT.FormationActions.Search
