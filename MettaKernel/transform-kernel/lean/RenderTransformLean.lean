import Mettapedia.Languages.MeTTa.PLeaTTa.Source.Reader
import Mettapedia.Logic.TierZero.Adequacy.LeanPres
import Mettapedia.Logic.TierZero.LogicalFramework.Render

/-!
# Read a Transform derivation as a Logical Framework claim

Classification: untrusted source adapter. The compiled theory supplies the names of the
judgments, positions, and inference sites. The receiving theory installs its own rules.
The adapter issues claims only.

A local lookup becomes a proof by the receiver's lookup rules, at the exact position
cited by the source. A binder stays a binder of the receiver's existing term syntax.
The explicit telescope in the receiver is the context encoding of `LeanPres`.
-/

open Mettapedia.GSLT.LanguageDef.SignatureIndexedABT
open Mettapedia.Languages.ProcessCalculi.GuardedMultisetRewriting.Thinnings (TreePatFields)
open Mettapedia.Languages.MeTTa.PLeaTTa.Source (Atom)
open Mettapedia.Languages.MeTTa.PLeaTTa.Source.Runtime (parseProgram parseSExpr)
open Mettapedia.Logic.TierZero.LogicalFramework
open Mettapedia.Logic.TierZero.Adequacy.LeanCore (encCtx encEq encL encN lookupT levelT)
open Lean4Lean (VExpr VLevel)

namespace TransformLeanClaim

def natural : Atom → Except String Nat
  | .gnd (.int (.ofNat n)) => pure n
  | _ => throw "expected a natural number"

def numbered (marker : String) : Atom → Option Nat
  | .sym s | .var s =>
    if s.startsWith marker then (s.drop marker.length).toString.toNat? else none
  | _ => none

def requireSome (message : String) : Option α → Except String α
  | some a => pure a
  | none => throw message

def arguments : Atom → Except String (List Atom)
  | .sym "arguments" => pure []
  | .expr (.sym "arguments" :: items) => pure items
  | _ => throw "expected a tuple of arguments"

structure Projection where
  name : String
  inputs : List Nat
  outputs : List Nat

def readPositions (ports : List Atom) : Except String (List Nat) :=
  ports.mapM fun atom => requireSome "expected a source port number" (numbered "p" atom)

def projection : Atom → Except String (Option Projection)
  | .expr (.sym "mode" :: .sym name :: .expr (.sym "in" :: ins) ::
      .expr (.sym "out" :: outs) :: _) => do
      let inputs ← readPositions ins
      let outputs ← readPositions outs
      let positions := inputs ++ outputs
      unless positions.mergeSort == List.range positions.length do
        throw "the projection does not enumerate the source ports once"
      return some ⟨name, inputs, outputs⟩
  | .expr (.sym "mode" :: _) => throw "expected a compiler-emitted judgment projection"
  | _ => pure none

def Projection.fields (p : Projection) (input output : Atom) : Except String (List Atom) := do
  let ins ← arguments input
  let outs ← arguments output
  unless ins.length == p.inputs.length && outs.length == p.outputs.length do
    throw "the receipt tuple differs from the declared projection"
  let located := (p.inputs.zip ins ++ p.outputs.zip outs).mergeSort (fun a b => a.1 ≤ b.1)
  return located.map Prod.snd

structure TheoryReading where
  judgments : Array Projection
  inferences : Array String

def readTheory (text : String) : Except String TheoryReading := do
  let forms ← parseProgram text
  let judgments ← forms.filterMapM projection
  let names := forms.filterMap fun
    | .expr (.sym "infer" :: .sym name :: _)
    | .expr (.sym "infer" :: .gnd (.str name) :: _) => some name
    | _ => none
  return ⟨judgments.toArray, names.toArray⟩

structure Fact where
  name : String
  fields : List Atom

def readFact (theory : TheoryReading) (mode input output : Atom) : Except String Fact := do
  let id ← natural mode
  let p ← requireSome "the judgment is absent from the source theory" theory.judgments[id]?
  return ⟨p.name, ← p.fields input output⟩

structure Sequent extends Fact where
  context : List Fact

def readHypothesis (theory : TheoryReading) : Atom → Except String Fact
  | .expr [.sym "hypothesis", _, mode, input, output] => readFact theory mode input output
  | _ => throw "expected a source hypothesis"

def readSequent (theory : TheoryReading) : Atom → Except String Sequent
  | .expr [.sym "sequent", mode, input, output, .expr (.sym "context" :: hyps)] => do
      let fact ← readFact theory mode input output
      return ⟨fact, ← hyps.mapM (readHypothesis theory)⟩
  | _ => throw "expected a source sequent"

inductive Reason where
  | inference (name : String) (parents : List Nat)
  | assumption (position : Nat)

def readNode (theory : TheoryReading) : Atom → Except String (Sequent × Reason)
  | .expr [.sym "inference", term, site, .expr [.sym "fresh", _, _],
      .expr (.sym "parents" :: parents), .expr [.sym "reads"], .expr [.sym "members"]] => do
      let id ← natural site
      let name ← requireSome "the inference site is absent from the source theory" theory.inferences[id]?
      return (← readSequent theory term, .inference name (← parents.mapM natural))
  | .expr [.sym "assumption", term, slot] => do
      let n ← natural slot
      if n == 0 then throw "assumption citations start at one"
      return (← readSequent theory term, .assumption (n - 1))
  | _ => throw "this receipt needs a receiving interpretation of its observation or store reads"

def readReceipt (theory : TheoryReading) (text : String) : Except String (List (Sequent × Reason)) := do
  match ← parseSExpr text with
  | .expr (.sym "derivation" :: nodes) => nodes.mapM (readNode theory)
  | _ => throw "expected a Transform derivation"

def stringComponent : Atom → Except String String
  | .gnd (.str s) | .expr [.gnd (.str s)] => pure s
  | _ => throw "expected a string name component"

def leanName : Atom → Except String Lean.Name
  | .expr [.gnd (.str "lean:anonymous")] => pure .anonymous
  | .expr [.gnd (.str "lean:str"), p, s] => return .str (← leanName p) (← stringComponent s)
  | .expr [.gnd (.str "lean:num"), p, n] => return .num (← leanName p) (← natural n)
  | _ => throw "expected an encoded Lean name"

def level : Atom → Except String VLevel
  | .expr [.gnd (.str "lean:zero")] => pure .zero
  | .expr [.gnd (.str "lean:succ"), a] => return .succ (← level a)
  | .expr [.gnd (.str "lean:max"), a, b] => return .max (← level a) (← level b)
  | .expr [.gnd (.str "lean:imax"), a, b] => return .imax (← level a) (← level b)
  | .expr [.gnd (.str "lean:param"), i] => return .param (← natural i)
  | _ => throw "expected an encoded Lean level"

def term (names : List Nat) (depth : Nat) : Atom → Except String VExpr
  | .expr [.gnd (.str "lean:sort"), l] => return .sort (← level l)
  | .expr [.gnd (.str "lean:const"), c, .expr (.expr [.sym "Vec", .gnd (.str "Level")] :: ls)] =>
      return .const (← leanName c) (← ls.mapM level)
  | .expr [.gnd (.str "lean:app"), f, a] => return .app (← term names depth f) (← term names depth a)
  | .expr [.gnd (.str "lean:lam"), a, .expr [.sym "lam", b]] =>
      return .lam (← term names depth a) (← term names (depth + 1) b)
  | .expr [.gnd (.str "lean:pi"), a, .expr [.sym "lam", b]] =>
      return .forallE (← term names depth a) (← term names (depth + 1) b)
  | other => do
      if let some n := numbered "@" other then
        let i ← requireSome "the rigid name is outside its source sequent" (findPos n names)
        return .bvar (depth + i)
      else if let some i := numbered "^" other then
        if i < depth then return .bvar i else throw "a bound index is outside its binder"
      else
        throw "expected an encoded Lean expression"

def localDecl : Fact → Except String (Nat × Atom)
  | ⟨"lookup", [name, type]⟩ => do
      let n ← requireSome "a local declaration needs a rigid name" (numbered "@" name)
      return (n, type)
  | _ => throw "the receiving Lean context expects typed local declarations"

structure Scope where
  names : List Nat := []
  types : List VExpr := []

def Scope.add (scope : Scope) (n : Nat) (type : Atom) : Except String Scope := do
  if scope.names.contains n then throw "a local declaration repeats its owner"
  return ⟨n :: scope.names, (← term scope.names 0 type) :: scope.types⟩

def readScope (seq : Sequent) : Except String Scope := do
  let entries ← seq.context.mapM localDecl
  -- The producer allocates its rigid names in increasing order and stores assumptions as a set.
  let ordered := entries.mergeSort (fun a b => a.1 ≤ b.1)
  ordered.foldlM (fun scope (n, type) => scope.add n type) {}

def conclusion (scope : Scope) : Fact → Except String Tm
  | ⟨"eq", [a, b, t]⟩ => do
      let a ← term scope.names 0 a
      let b ← term scope.names 0 b
      let t ← term scope.names 0 t
      return encEq scope.names scope.types a b t
  | ⟨"lookup", [x, t]⟩ => do
      let n ← requireSome "a lookup needs a rigid name" (numbered "@" x)
      return lookupT (encCtx scope.names scope.types) (fvar n) (encN scope.names 0 (← term scope.names 0 t))
  | ⟨"level", [a, b]⟩ => return levelT (encL (← level a)) (encL (← level b))
  | _ => throw "the receiving Lean presentation has no such judgment"

mutual
def quoteTerm (names : List Nat) : Tm → Except String Pat
  | .idx i => pure (.idx i)
  | .node (.fv n) .nil => do
      let i ← requireSome "a rigid name has no claim variable" (findPos n names)
      return pv i
  | .node h fields => return .node h (← quoteFields names fields)

def quoteFields (names : List Nat) : Fields Head → Except String (TreePatFields Head Nat)
  | .nil => pure .nil
  | .cons n item rest => return .cons n (← quoteTerm names item) (← quoteFields names rest)
end

structure Export where
  proof : Array (CProofNode String) := #[]
  terms : Array Tm := #[]
  replies : Array CKid := #[]

def Export.node (state : Export) (rule : String) (kids : List CKid) : CKid × Export :=
  let id := state.proof.size + 1
  (.node id, {state with proof := state.proof.push ⟨id, rule, kids⟩})

def Export.given (state : Export) (value : Tm) : CKid × Export :=
  if let some id := state.terms.findIdx? (fun v => decide (v = value)) then (.term id, state)
  else (.term state.terms.size, {state with terms := state.terms.push value})

def exportLookup (owner : Nat) (names : List Nat) (types : List VExpr) (state : Export) :
    Except String (CKid × Export) := do
  match names, types with
  | n :: ns, t :: ts =>
    let ctx := encCtx (n :: ns) (t :: ts)
    if n == owner then
      let (child, state) := state.given ctx
      return state.node "lean:lookup.here" [child]
    else
      let (earlier, state) ← exportLookup owner ns ts state
      let (child, state) := state.given ctx
      return state.node "lean:lookup.there" [earlier, child]
  | _, _ => throw "the cited name has no local declaration in scope"

-- Each entry pairs a source inference with an independently installed receiving rule.
-- The Boolean supplies the context term when the receiver's rule has a given premise.
def receivingRule : String → Option (String × Bool)
  | "Var" => some ("lean:var", false)
  | "Symm" => some ("lean:symm", false)
  | "Trans" => some ("lean:trans", false)
  | "SortEq" => some ("lean:sort", true)
  | "App" => some ("lean:app", false)
  | "Lam" => some ("lean:lam", false)
  | "Pi" => some ("lean:pi", false)
  | "Conv" => some ("lean:conv", false)
  | "Beta" => some ("lean:beta", false)
  | "Eta" => some ("lean:eta", false)
  | "ProofIrrel" => some ("lean:proof-irrel", false)
  | "ConstNat" => some ("lean:const.Nat", true)
  | "ConstNatZero" => some ("lean:const.Nat.zero", true)
  | "ConstId" => some ("lean:const.id", true)
  | "LevelZero" => some ("lean:level.zero", false)
  | "LevelOne" => some ("lean:level.one", false)
  | "LevelScheme" => some ("lean:level.scheme", false)
  | _ => none

def exportStep (state : Export) (scope : Scope) (node : Sequent × Reason) : Except String Export := do
  let (seq, why) := node
  let (root, state) ← match why with
    | .assumption slot => do
      let cited ← requireSome "the local citation is missing" seq.context[slot]?
      unless cited.name == seq.name && cited.fields == seq.fields do
        throw "a transported local citation needs a conversion proof"
      let (owner, _) ← localDecl cited
      exportLookup owner scope.names scope.types state
    | .inference source parents => do
      let (rule, contextChild) ← requireSome s!"no receiving rule for {source}" (receivingRule source)
      let kids ← parents.mapM fun n =>
        if n == 0 then throw "premise citations start at one"
        else requireSome "a premise must precede its user" state.replies[n - 1]?
      if contextChild then
        let (actual, state) := state.given (encCtx scope.names scope.types)
        pure (state.node rule (actual :: kids))
      else
        pure (state.node rule kids)
  return {state with replies := state.replies.push root}

structure ClaimImage where
  claim : Claim String
  sequents : List (CKid × Pat)

def exportClaim (id : String) (nodes : List (Sequent × Reason)) : Except String ClaimImage := do
  let target ← requireSome "the derivation has no root" nodes.getLast?
  unless target.1.context.isEmpty do
    throw "this receiver expects a closed claim"
  let scopes ← nodes.mapM fun (seq, _) => readScope seq
  let names := ((scopes.flatMap Scope.names).mergeSort).eraseDups
  let located := scopes.zip nodes
  let state ← located.foldlM (fun state (scope, node) => exportStep state scope node) {}
  let root ← requireSome "the derivation has no root citation" state.replies.back?
  let expected ← located.mapM fun (scope, seq, _) => do
    quoteTerm names (← conclusion scope seq.toFact)
  let goal ← requireSome "the derivation has no conclusion" expected.getLast?
  let terms ← state.terms.toList.zipIdx.mapM fun (t, i) => return (i, ← quoteTerm names t)
  let claim : Claim String := {
    id, root, concl := goal, terms, proof := state.proof.toList,
    formals := [], dummies := names.map (fun _ => .name), hyps := [], locals := [], dvl := []
  }
  return ⟨claim, state.replies.toList.zip expected⟩

/- The existing checker can expose its published theorem for each node. Reading that board
   also tests the translation of intermediate sequents, even when the final claim is true. -/
def ClaimImage.readback (image : ClaimImage) : List String :=
  let names := formalsSrc 0 image.claim.dummies.length
  let kinds := parens (image.claim.dummies.map fun _ => "name")
  image.sequents.map fun (node, goal) =>
    s!"!(let (ok $goal) (t0:read {renderPat goal})" ++
      s!" (let $_ (t0:freshen {names} {kinds} 0)" ++
      s!" (let $same (t0:present &t0:D (theorem {image.claim.id} {node.render} $goal))" ++
      s!" (readback {image.claim.id} {node.render} $same))))"

def translate (theory : TheoryReading) (lines : List String) : Except String (List ClaimImage) :=
  lines.zipIdx.mapM fun (line, i) => do
    exportClaim s!"transform-proof-{i + 1}" (← readReceipt theory line)

def renderClaims (program trace : String) (readback : Bool) : IO Unit := do
  let theory ← IO.ofExcept (readTheory (← IO.FS.readFile program))
  let lines := (← IO.FS.readFile trace).splitOn "\n"
  let claims ← IO.ofExcept (translate theory (lines.filter (·.startsWith "(derivation ")))
  if claims.isEmpty then throw (IO.userError "the trace contains no derivations")
  for image in claims do
    IO.println s!"!(t0:send-claim {image.claim.render})"
  if readback then
    IO.println "!(t0:keep-derivations true)\n!(t0:run)"
    for image in claims do
      for observation in image.readback do
        IO.println observation

end TransformLeanClaim

def main : List String → IO Unit
  | [program, trace] => TransformLeanClaim.renderClaims program trace false
  | ["--readback", program, trace] => TransformLeanClaim.renderClaims program trace true
  | _ => throw (IO.userError "usage: RenderTransformLean [--readback] COMPILED-PROGRAM TRANSFORM-TRACE")
