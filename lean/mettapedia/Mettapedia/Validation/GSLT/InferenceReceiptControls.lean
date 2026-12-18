module

public import Mettapedia.Validation.GSLT.InferenceReceipt
public import Mettapedia.Validation.GSLT.FormationInd
public import Mettapedia.Validation.GSLT.FormationActionSearchControls

/-!
# Shared children and distinct readings of a single equation
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Validation.GSLT.InferenceReceipt

open Mettapedia.GSLT.Compilation.Correctness
open Mettapedia.GSLT.Compilation.Correctness.FormationLaws
open Mettapedia.GSLT.LanguageDef.ModuleSource
open Mettapedia.OSLF.MeTTaIL Syntax
open LbnfDecode (Decode)
open Mettapedia.Languages.MeTTa.PLeaTTa.Source (Atom Runtime.parseProgram)

open Transport (Stage Certified)
open FormationActions.Inventory (stage word)
open Mettapedia.Languages.MeTTa.PLeaTTa.Source.Runtime (parseSExpr parseProgram)

structure Table where
  theory : Stage
  order : Order theory.program

def table (raw : ModuleGrammar.Files Mettapedia.Languages.MeTTa.OSLFCore.Atom)
    (pick text : String) : Decode Table := do
  let some docs := ModuleGrammar.Proofs.decode raw | throw "judgments did not decode"
  let S ← stage docs pick
  return ⟨S,← align S.program (← parseProgram text)⟩

namespace Table

variable (t : Table)

def interpret (head : String) (args : List Pattern) (proof sub : String) : Decode (Certified t.theory) := do
  read t.theory t.order 1 head args (← parseSExpr proof) (← parseSExpr sub)

def vector (color : String) (n : Nat) : Pattern :=
  .apply color [.collection .vec (List.replicate n (.apply "First" [])) none]

def first (c : String) := vector c 1
def second (c : String) := vector c 2
def here : Pattern := .apply "Here" []

def readProof (head : String) (proof sub : String) : Decode (List (Bool × Nat)) := do
  let args := if head == "conv" then [first "Blue",second "Red",here] else []
  let c ← t.interpret head args proof sub
  if (t.interpret head [first "Red",second "Red",here] proof sub).isOk then
    throw "changing the requested conclusion was accepted"
  return word c.proof

/-- Two uses of Grow share the source diagonal and have different
right diagonals. Both edges select the same authored equation. -/
def mixed (proof sub : String) : Decode Nat := do
  let receipt ← t.readProof "mixed" proof sub
  let [(true,root),(true,a),(true,i),(true,j),(true,b),(true,k),(true,l)] := receipt
    | throw "unexpected shape of the mixed proof"
  unless i = k && j != l && a != b do throw "the two applications were confused"
  let p := t.theory.program
  let some one := p.conversions[a-p.original.length]? | throw "no first law"
  let some two := p.conversions[b-p.original.length]? | throw "no second law"
  unless one.position = two.position && one.rule.left = two.rule.left &&
      one.rule.right != two.rule.right && one.rule.left = first "Blue" &&
      one.rule.right = second "Red" && two.rule.right = second "Green" do
    throw "the two applications did not retain the chosen endpoints"
  unless p.inferences[root]?.map (·.name) == some "TwoColors" do throw "wrong parent"
  let wrong := [proof.replace "(parents 3 5)" "(parents 5 3)",
    proof.replace "(parents 3 5)" "(parents 3 3)",
    proof.replace "(parents 1 4)" "(parents 1 2)",
    proof.replace "(parents 1 2)" "(parents 6 2)"]
  if wrong.any (fun w => (t.interpret "mixed" [] w sub).isOk) then
    throw "an altered citation was accepted"
  if (t.interpret "mixed" [] proof (sub.replace "\"Here\"" "\"There\"")).isOk then
    throw "a substitution at another index was accepted"
  return wrong.length + 3

def localProofs (data : List (String × String)) (colors : List String) : Decode Nat := do
  let sites ← data.mapM fun (proof,sub) => do
    let [(true,i),(false,0)] ← t.readProof "underScope" proof sub | throw "missing local proof"
    let some r := t.theory.rules[i]? | throw "unknown local inference"
    let [.fresh _ _ [.assuming h [.call k]]] := r.premises | throw "changed local premises"
    let [.apply label _] := h.args | throw "the local operation was lost"
    unless k = h do throw "the local answer changed its operation"
    let other := if label = "Red" then "Blue" else "Red"
    let wrong := proof.replace s!"\"{label}\" @" s!"\"{other}\" @"
    if (t.interpret "underScope" [] wrong sub).isOk then throw "changed hypothesis accepted"
    if (t.interpret "underScope" [] (proof.replace "binding @" "binding @1") sub).isOk then
      throw "a local name escaped"
    return label
  unless sites.Perm colors do throw "missing or duplicated local alternative"
  return 3 * colors.length

/-- Compare the complete submitted source and target proofs. The two
scope proofs have one and the same closed conclusion. Exchanging them
must fail even though each replays separately. -/
def images (u : Table) (before after : List (String × String)) : Decode Nat := do
  let symbols := FormationActions.Search.symbols t.theory u.theory
  let [f] := Transport.Plan.arrows t.theory u.theory symbols
    | throw "expected a unique image of the supplied declarations"
  let requests := [("both",[]),("conv",[first "Blue",second "Red",here]),
                   ("underScope",[]),("underScope",[])]
  unless before.length = requests.length ∧ after.length = requests.length do
    throw "the number of supplied proofs changed"
  for (head,args) in requests, (p,ps) in before, (q,qs) in after do
    let x ← t.interpret head args p ps
    let y ← u.interpret head args q qs
    unless Certified.imageMatches f x y do throw s!"a different proof of {head} was transported"
  let some (p,ps) := before[2]? | throw "first scope missing"
  let some (q,qs) := after[3]? | throw "second scope missing"
  let x ← t.interpret "underScope" [] p ps
  let y ← u.interpret "underScope" [] q qs
  if Certified.imageMatches f x y then throw "two distinct scoped proofs were identified"
  return requests.length + 1

end Table

end Mettapedia.Validation.GSLT.InferenceReceipt
