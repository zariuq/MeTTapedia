module

public import Mettapedia.GSLT.Compilation.Correctness.FormationActionFunctor
public import Mettapedia.Validation.GSLT.FormationActionControls
public import Mettapedia.Validation.GSLT.FormationLaws

/-!
# Checking the real formation inclusions and their supplied proofs
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Validation.GSLT.FormationActions.Inventory

open Mettapedia.OSLF.MeTTaIL Syntax
open Mettapedia.GSLT.LanguageDef.ModuleSource
open Mettapedia.GSLT.Compilation.Correctness
open Mettapedia.GSLT.Compilation.Correctness.FormationLaws
open Patterns.Closed
open Transport

open ModuleGrammar (Files)
open Judgments.Meaning (declIndex Model)
open Mettapedia.Languages.MeTTa.OSLFCore (Atom)
open Mettapedia.Validation.GSLT.FormationLaws
open AuthoredCompilation (Family)

abbrev Inputs := Files ModuleGrammar.Proofs.Authored

def stage (files : Inputs) (name : String) : Except String Stage := do
  let p ← prepare (selectEntry files (some name))
  let some s := Stage.check p | throw s!"{name} changed its collection readings"
  return s

/-- Each inclusion keeps the original inference ordinals. New
inferences move the interval of promoted equations. -/
def inclusion (P Q : Stage) : Plan := {
  symbols := {
    equations := (P.promoted.zip Q.promoted).map fun (s,t) => (s.rule.name,t.rule.name)}
  rules := List.range P.original.length ++ ((List.range P.promoted.length).map (Q.original.length+·)) }

def word {M : Model} : Receipt M → List (Bool × Nat)
  | .localAt i => [(false,i)]
  | .rule i _ _ cs => (true,i) :: cs.flatMap word

theorem sent {P Q : Stage} (f : Arrow P Q) (n : Nat) (c : P.receipt) :
    word (f.forward n c) = (word c).map fun (step,i) => (step,if step then f.index i else i) := by
  induction c using Arrow.forward.induct (P := P) with
  | case1 => rw [Arrow.forward,word,word]; rfl
  | case2 i a k cs ih =>
    erw [Arrow.forward,word,word,List.flatMap_map,List.map_cons,List.map_flatMap]
    exact congrArg (List.cons _) (List.flatMap_congr fun x m => ih x m)

def receipt {P Q : Stage} (f : Arrow P Q) (head : String)
    (args : List Pattern) (proof : Proposal) : Except String Q.receipt := do
  let some i := declIndex P.heads head | throw s!"unknown judgment {head}"
  let q : P.goal := ⟨(0:Nat),[],(i,args)⟩
  let some result := f.submit [] q proof 1 1 | throw s!"failed transport of {head}"
  match made : Patterns.Closed.issue P.program .empty 1 [] proof with
  | none => throw "source evidence lost"
  | some c =>
    if valid : P.replay c q then
      let x := Certified.ofReceipt (P := P) [] q c rfl (issue_checked made) valid
      let some y := x.move f | throw "the proof action dropped a replayed occurrence"
      unless word y.proof == word result do throw "different emitted premise sequences"
      return result
    else throw "source replay disagrees"

/-- Replay the original operational proof including its exact typed
visit word. This is the side condition of the Checked law. -/
def advance {P Q : Stage} (f : Arrow P Q) : Except String Unit := do
  let j := Patterns.Closed.query (.base "Phase") (.base "Phase")
  let src := Controls.lit "Start"
  let dst := Controls.lit "Done"
  let [(w,y,offers)] := P.base.family.search .empty j src 1
    | throw "expected a single source movement"
  unless y == dst do throw "unexpected movement result"
  let some xs := offers.mapM
    (ResolvedCollections.accept P.base.family.source.literals P.base.family.reading)
    | throw "invalid source visit"
  let mapped := f.base.select xs
  unless mapped.length == 1 && (Q.base.family.replay .empty
      (Family.question f.symbols j) (f.term src) (f.base.syntaxMap.rules.carry w)
      (f.term dst) (mapped.map (·.offer))).run 1 do throw "moved step did not replay"

open Mettapedia.Validation.GSLT.FormationLaws.Controls in
def equations (P Q : Stage) : Except String Unit := do
  let some f := (inclusion P Q).read P Q | throw "invalid formation map"
  let b := Q.original.length
  let eq := receipt f "convertible"
  let samples : List (String × List Pattern × Proposal × List Nat) := [
    ("same",[left,right,here],same P.program here,[b,0,1]),
    ("computed",[right,left,here],Controls.checked P.program,[b+2,1,0]),
    ("cited",[left,aliasTerm,here],cited P.program 3,[b+3,4,5,0,3]),
    ("wrapped",[wrap left,wrap right,here],byName P.program "WrapCongruence"
      [left,right,here] [same P.program here],[6,b,0,1])]
  for (label,args,proof,sites) in samples do
    let result ← eq args proof
    unless word result == sites.map (true,·) do throw s!"incorrect receiving order for {label}"
  advance f
  if (eq [left,other,here] (cross P.program here)).isOk ||
      (eq [right,aliasTerm,here] (cited P.program 4)).isOk then
    throw "a refused source receipt survived"
  let reversed := Controls.law P.program 3 [finished,here]
    [byName P.program "PermitDone",byName P.program "PermitStart",leftForm P.program,aliasForm P.program]
  if (eq [left,aliasTerm,here] reversed).isOk then throw "two guards changed places"

def extensions (files : Inputs) : Except String Unit := do
  let base ← stage files "Base"
  let extra ← stage files "Extended"
  let both ← stage files "Joined"
  equations base base
  equations base extra
  equations base both
  if ((inclusion extra both).read extra both).isSome then
    throw "the proposed map dropped Extra"

open Mettapedia.Validation.GSLT.FormationLaws.Beta in
def binders (files : Inputs) : Except String Unit := do
  let P ← stage files "Witness"
  let Q ← stage files "Irrelevance"
  let some f := (inclusion P Q).read P Q | throw "missing beta inclusion"
  let ask := receipt f "eq"
  let proof ← ask (Beta.query Beta.one zero ty) (beta P.program P.original.length Beta.one zero ty)
  let before := [Q.original.length,4,5,3,12,0].map (true,·)
  let suffix := [3,11,3,11].map (true,·)
  unless word proof == before ++ [(false,0)] ++ suffix do
    throw "lost the local hypothesis or moved a beta premise"
  if (ask (Beta.query zero Beta.one uni) (beta P.program P.original.length zero Beta.one uni)).isOk then
    throw "the ill-typed redex escaped into the extension"

def fromGrammar (files : Files Atom) (inspect : Inputs → Except String Unit) : Except String Unit := do
  let some inputs := ModuleGrammar.Proofs.decode files | throw "judgment input did not decode"
  inspect inputs

#print axioms sent

end Mettapedia.Validation.GSLT.FormationActions.Inventory
