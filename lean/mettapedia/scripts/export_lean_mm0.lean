import Mettapedia.Languages.MM0.LeanLogic.World
import Mettapedia.Languages.MM0.LeanLogic.Examples
import Mettapedia.Languages.MM0.Kernel.ProofTheoryRestriction
import Mettapedia.Tools.Formats.MM0.LeanLogic
import Mettapedia.Languages.MM0.Formats.MMB.Decode
import Mettapedia.Languages.MM0.Formats.MMB.Statements
import Mettapedia.Languages.MM0.SpecParserSoundness.Composition

/-! Compile derivations directly into the MM0 proof syntax. The syntax tables
come from compiling the independent specification; no inferred fact is added
to those tables. The binary checker is also available on the final file. -/

set_option autoImplicit false
open Mettapedia.Languages.MM0
open Mettapedia.Languages.MM0.Formats.MMB
open Mettapedia.Languages.MM0.LeanLogic
open Mettapedia.Tools.Formats.MM0.LeanLogic

def readChecked (path : System.FilePath) : IO (Tables × List Decode.DecodedStatement) := do
  let some (tables,statements) := Decode.file (← IO.FS.readBinFile path)
    | throw (IO.userError "invalid MMB input")
  unless verify tables (Decode.proofStatements statements) do
    throw (IO.userError "MMB command verification failed")
  return (tables,statements)

def readTheory (tables : Tables) : IO (Kernel.TermSignature × List Kernel.TheoremDecl) := do
  let some terms := tables.terms.mapM (Statements.termDecl tables.terms)
    | throw (IO.userError "malformed term table")
  let some rules := tables.thms.mapM (Statements.theoremDecl tables.terms)
    | throw (IO.userError "malformed rule table")
  unless terms.all (fun (_,b) => b.isNone) do throw (IO.userError "unexpected definition")
  let sig : Kernel.TermSignature := fun i => terms[i]?.map Prod.fst
  unless World.checkTable rules do throw (IO.userError "world-producing assertion")
  return (sig,rules)

def emit (tables : Tables) : IO String := do
  let (sig,rules) ← readTheory tables
  unless tables.terms.length = Symbol.names.size ∧ tables.thms.length = Rule.names.size do
    throw (IO.userError "mismatched core theory")
  let env : Kernel.TheoremSignature := fun i => rules[i]?
  unless env Rule.symm.ctorIdx = some Derived.symmetry ∧
      env Rule.trans.ctorIdx = some Derived.transitivity ∧ env Rule.conv.ctorIdx = some Derived.conversion do
    throw (IO.userError "derived rules require the declared equality schemata")
  if Examples.wrongCitation sig env then throw (IO.userError "missing context citation accepted")
  let mut result := "import \"core.mm0\";\n"
  for ex in Examples.casesToExport sig env do
    let some pf := ex.proof | throw (IO.userError s!"{ex.label} failed to elaborate")
    let ctx : Kernel.Context := ex.context
    let check := Kernel.ProofWitness.check sig (fun _ => none) env ctx ex.facts pf
    unless check ex.conclusion do
      let output := Kernel.ProofWitness.proof? sig (fun _ => none) env ctx ex.facts pf
      throw (IO.userError s!"{ex.label} refused by ProofWitness.check, inferred {repr output}")
    unless !check (op .eq [world,num 0,op .empty,expr 0 Examples.P,expr 0 Examples.T,
        expr 0 Examples.T]) do
      throw (IO.userError s!"{ex.label} also claimed an unrelated equality")
    if !ex.facts.isEmpty && Kernel.ProofWitness.check sig (fun _ => none) env ctx [] pf ex.conclusion then
      throw (IO.userError s!"{ex.label} lost its environment dependency")
    if ex.label == "byTrans" then
      let .theoremApp r args [l,h] := pf | throw (IO.userError "expected transitivity")
      if Kernel.ProofWitness.check sig (fun _ => none) env ctx ex.facts
          (.theoremApp r args [h,l]) ex.conclusion then
        throw (IO.userError "swapped transitivity children accepted")
    let used := pf.theoremReferences.eraseDups
    let mut names := #[]
    for i in used do
      let some name := Rule.names[i]? | throw (IO.userError s!"unexpected primitive {i}")
      names := names.push name
    let reduced := Kernel.ProofWitness.restrictedTheorems (fun i => used.contains i) env
    unless Kernel.ProofWitness.check sig (fun _ => none) reduced ctx ex.facts pf ex.conclusion do
      throw (IO.userError s!"{ex.label} depends on an unreported rule")
    IO.println ("rules\t" ++ ex.label ++ "\t" ++ String.intercalate "," names.toList)
    let line ← IO.ofExcept (theoremText ex.label ex.parameters ex.bound ex.facts ex.conclusion pf)
    result := result ++ "\n" ++ line
    IO.println s!"{ex.label}  checked with {ex.facts.length} explicit hypotheses"
  return result

/-- Recheck the binary proof stream, then check every declaration against
the public specification with the independently produced source witnesses.
Use the declaration order of the binary, including all visibility bits. -/
def compareSpecification (binary spec : System.FilePath) : IO Unit := do
  let (tables,statements) ← readChecked binary
  let (sig,rules) ← readTheory tables
  let env : Kernel.TheoremSignature := fun i => (rules.take Rule.names.size)[i]?
  let examples := Examples.casesToExport sig env
  let mut commands : Array SpecParserSoundness.UnifyProofCmd := #[]
  let mut s := 0
  let mut t := 0
  let mut r := 0
  let mut n := 0
  for st in statements do
    if st.isLocal then throw (IO.userError "unexpected local declaration")
    match st.statement.kind with
    | .sort =>
      let some sort := tables.sorts[s]? | throw (IO.userError "unknown sort")
      commands := commands.push (.sort s sort)
      s := s+1
    | .term =>
      let some term := tables.terms[t]? | throw (IO.userError "unknown term")
      commands := commands.push (.term t term)
      t := t+1
    | .axiomDecl =>
      unless r < Rule.names.size do throw (IO.userError "extra axiom")
      let some ax := tables.thms[r]? | throw (IO.userError "unknown axiom")
      commands := commands.push (.axiomDecl r ax)
      r := r+1
    | .theoremDecl =>
      unless r = Rule.names.size+n do throw (IO.userError "wrong primitive inventory")
      let some th := tables.thms[r]? | throw (IO.userError "unknown theorem")
      let some decl := rules[r]? | throw (IO.userError "missing public theorem")
      let some ex := examples[n]? | throw (IO.userError "unexpected public theorem")
      let some pf := ex.proof | throw (IO.userError s!"{ex.label} has no proof")
      let ctx : Kernel.Context := ex.context
      unless decl = ⟨ctx,ex.facts,ex.conclusion⟩ do
        throw (IO.userError s!"public declaration differs from {ex.label}")
      commands := commands.push (.theoremDecl r th [] pf)
      r := r+1
      n := n+1
  unless n = examples.length do throw (IO.userError "missing public declarations")
  let bytes := (← IO.FS.readBinFile spec).data.toList
  unless (SpecParserSoundness.specVerifyBytesUnify? bytes tables.terms commands.toList).isSome do
    throw (IO.userError "MM0 specification or proof mismatch")
  IO.println s!"MM0 specification, proof witnesses and binary agree on {n} public theorems"

def main (args : List String) : IO Unit := do
  match args with
  | ["--spec",binary,spec] => compareSpecification binary spec
  | [base,output] =>
    let body ← emit (← readChecked base).1
    IO.FS.writeFile output body
  | [file] =>
    let (tables,_) ← readChecked file
    IO.println s!"MMB verified  {tables.thms.length} assertions"
  | _ => throw (IO.userError "expected --spec FILE.mmb SPEC.mm0, BASE.mmb OUTPUT.mm1 or FILE.mmb")
