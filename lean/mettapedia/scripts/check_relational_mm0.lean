import Mettapedia.Languages.MM0.RelationalControls
import Mettapedia.Languages.MM0.BindingExchange
import Mettapedia.Languages.MM0.Formats.MMB.ProofEncoding

/-!
Run from the Lean package after building the imports, with mm0-rs
and the specification-checking mm0-c available. Pass a new output directory.

    lake env lean --run scripts/check_relational_mm0.lean OUTPUT

Each independently authored specification supplies library bytes and
public claims. The relational test generates its table from the GSLT
presentation. The same derivation also checks with the full scoped
objects in its statement. Further tests reuse temporary names and
interpret a binder permutation.
-/

set_option autoImplicit false

open Mettapedia.Languages.MM0
open Mettapedia.Languages.MM0.Formats.MMB
open Mettapedia.Languages.MM0.RelationalPresentation.Controls

private def produce (theory : Kernel.Theory) (entries : List (Kernel.TheoremDecl × Kernel.ProofWitness))
    (base : ByteArray) (dummies : Array Nat := #[]) : Except String ByteArray := do
  let some (tables, program) := ProofEncoding.readExport? theory theory.theorems.length base []
    | throw "base does not match the generated theory"
  let mut writer ← ProofEncoding.Builder.start tables program
  for (decl, witness) in entries do
    writer ← writer.push (← ProofEncoding.encode theory.theoremSignature decl dummies witness)
  let bytes ← writer.finish
  unless (ProofEncoding.readExport? theory theory.theorems.length bytes (entries.map Prod.fst)).isSome do
    throw "the emitted proof failed formal MM0 replay"
  return bytes

private def verify (path : System.FilePath) (spec : String) : IO (UInt32 × String) := do
  let child ← IO.Process.spawn {
    cmd := "mm0-c"
    args := #[path.toString]
    stdin := .piped
    stderr := .piped
  }
  let rest ← do
    let (input, rest) ← child.takeStdin
    input.putStr spec
    input.flush
    pure rest
  let error ← rest.stderr.readToEnd
  return (← rest.wait, error)

private def compileLibrary (work : System.FilePath) (name library : String) : IO ByteArray := do
  let source := work / (name ++ ".mm1")
  let base := work / (name ++ ".mmb")
  IO.FS.writeFile source library
  let p ← IO.Process.output {cmd := "mm0-rs", args := #["compile", "-W", source.toString, base.toString]}
  unless p.exitCode == 0 do throw (IO.userError p.stderr)
  let (status, message) ← verify base library
  unless status == 0 do throw (IO.userError message)
  IO.FS.readBinFile base

private def checkScoped (work : System.FilePath) : IO Unit := do
  let spec ← IO.FS.readFile "../../metta/mm0/scoped-path.mm0"
  let [library, _] := spec.splitOn "theorem throughId " | throw (IO.userError "missing scoped theorem")
  let some theory := Scoped.generated | throw (IO.userError "unrecognized scoped presentation")
  let base ← compileLibrary work "scoped-library" library
  let bytes ← IO.ofExcept (produce theory [(Scoped.claim, Scoped.witness)] base)
  let target := work / "scoped-path.mmb"
  IO.FS.writeBinFile target bytes
  let (status, message) ← verify target spec
  unless status == 0 do throw (IO.userError message)
  let original := "path (lam x (lam y x)) (lam x (lam y y))"
  for altered in ["path (lam x (lam y y)) (lam x (lam y y))",
                  "path (lam x (lam y y)) (lam x (lam y x))"] do
    let wrong := spec.replace original altered
    unless wrong != spec do throw (IO.userError "missing scoped mutation")
    let (rc, error) ← verify target wrong
    unless rc == 255 && error.contains "expression mismatch" do
      throw (IO.userError s!"unexpected result for changed scoped term {rc} {error}")
  -- Keep the library and the endpoints fixed. Change the shared
  -- identity in one premise, then change it in both premises.
  let split := spec.replace "edge (lam x x) (lam x" "edge (lam y y) (lam x"
  let both := spec.replace "(lam x x)" "(lam y y)"
  unless split != spec && both != split do throw (IO.userError "missing middle term")
  IO.FS.writeFile (work / "scoped-split.mm0") split
  IO.FS.writeFile (work / "scoped-renamed.mm0") both
  let changed ← IO.ofExcept (produce theory [(Scoped.consistent, Scoped.renamed)] base)
  let other := work / "scoped-renamed.mmb"
  IO.FS.writeBinFile other changed
  let (rc, error) ← verify other both
  unless rc == 0 do throw (IO.userError error)
  for (file, proof) in [(target,bytes), (other,changed)] do
    unless (ProofEncoding.readExport? theory theory.theorems.length proof [Scoped.splitClaim]).isNone do
      throw (IO.userError "formal replay accepted a split middle term")
    let (rc, error) ← verify file split
    unless rc == 255 && error.contains "expression mismatch" do
      throw (IO.userError s!"unexpected result for split middle term {rc} {error}")
  IO.println s!"Scoped path through either identity checked ({bytes.size}, {changed.size} bytes)."
  IO.println "Capture, reversal and conflicting middle terms refused by stock mm0-c."

private def checkWitness (work : System.FilePath) : IO Unit := do
  let spec ← IO.FS.readFile "../../metta/mm0/witness.mm0"
  let [library, _] := spec.splitOn "theorem result" | throw (IO.userError "missing witness theorem")
  let base ← compileLibrary work "witness-library" library
  let changed := spec.replace "mark y $ > $ found" "mark x $ > $ found"
  unless changed != spec do throw (IO.userError "missing witness premise")
  for (name, slots, p) in [("two-names", #[0,0], Witness.proof 0 1),
                           ("one-name", #[0], Witness.short)] do
    let code ← IO.ofExcept (ProofEncoding.encode Witness.table.theoremSignature Witness.claim slots p)
    unless code.boundCount == slots.size && code.applications == slots.size + 1 do
      throw (IO.userError "unexpected bound-variable or application count")
    let bytes ← IO.ofExcept (produce Witness.table [(Witness.claim,p)] base slots)
    let target := work / (name ++ ".mmb")
    IO.FS.writeBinFile target bytes
    let (rc, message) ← verify target spec
    unless rc == 0 do throw (IO.userError message)
    let (rc, error) ← verify target changed
    unless rc == 255 && error.contains "expression mismatch" do
      throw (IO.userError s!"unexpected result for changed witness premise {rc} {error}")
    IO.println s!"{name} checks with {code.applications} applications in {bytes.size} bytes."
  match produce Witness.table [(Witness.claim,Witness.short)] base with
  | .error "variable outside the proof context" => pure ()
  | _ => throw (IO.userError "missing witness went undetected")
  IO.println "Missing variable refused by the writer and changed premise refused by stock mm0-c."

private def checkExchange (work : System.FilePath) : IO Unit := do
  let spec ← IO.FS.readFile "../../metta/mm0/exchange.mm0"
  let [library, _] := spec.splitOn "theorem both " | throw (IO.userError "missing exchange theorem")
  let names := BindingExchange.names
  let cases : List (Fin 2 × Fin 2) := [(0,1),(1,0),(0,0),(1,1)]
  let entries := cases.map fun (i,j) =>
    let conclusion := BindingExchange.claim i j (BindingExchange.exchange i) (BindingExchange.exchange j)
    (Kernel.TheoremDecl.mk names [] conclusion, BindingExchange.proof i j)
  let bytes ← IO.ofExcept (produce BindingExchange.theory entries
    (← compileLibrary work "binders" library))
  let target := work / "exchange.mmb"
  IO.FS.writeBinFile target bytes
  let (status, message) ← verify target spec
  unless status == 0 do throw (IO.userError message)
  let wrong := spec.replace "result (nu y (nu x (out y x)))" "result (nu y (nu x (out x y)))"
  unless wrong != spec do throw (IO.userError "missing exchange mutation")
  let (refused, error) ← verify target wrong
  unless refused == 255 && error.contains "expression mismatch" do
    throw (IO.userError s!"unexpected result for captured output {refused} {error}")
  IO.println s!"Formal and stock replay passed for {bytes.size} bytes. Four exchanges checked. Capture refused."

/-! The second target consumes the same proof at the level of theorem
applications. Read each abstraction as a vertex of the path model.
The recipes take the resulting variables as arguments. The target
challenge and the proofs of its two laws are independent of this code. -/
namespace Recipe

open Kernel

private structure Output where
  slots : Std.HashMap ProofEncoding.Key Nat := {}
  lines : Array String := #[]

private abbrev Emit := StateT Output (Except String)

/-- Keep hypothesis and proof references in one array, with the hypotheses first. -/
private def add (count : Nat) (i : Nat) (args children : List Nat) : Emit Nat := do
  let key := ProofEncoding.Key.proof i args children
  if let some k := (← get).slots[key]? then return k
  let k := count + (← get).lines.size
  let params := String.intercalate ", " (args.map fun j => s!"vars[{j}]")
  let actuals := if args.isEmpty then "NULL" else "(const Symbol[]){" ++ params ++ "}"
  let mut term := s!"logic_from_truth(guard, proof_equation(proof_recipe_apply_many(&law[{i}], {actuals})))"
  for c in children do term := s!"logic_apply({term}, step[{c}])"
  let line := s!"theory_require(law[{i}].arity == {args.length}, \"recipe arity\");\nstep[{k}] = {term};"
  modify fun s => {slots := s.slots.insert key k, lines := s.lines.push line}
  return k

mutual
private def compile (d : TheoremDecl) : ProofWitness → Emit Nat
  | .hyp i => do
    unless i < d.hypotheses.length do throw "unknown hypothesis"
    return i
  | .theoremApp i args children => do
    let positions ← args.mapM fun a => do
      let .var j := a | throw "semantic argument requires a term interpretation"
      unless j < d.arguments.length do throw "argument outside the public context"
      pure j
    add d.hypotheses.length i positions (← compileList d children)
  | .conversion .. => throw "conversion requires an interpreted equality"
termination_by structural p => p

private def compileList (d : TheoremDecl) : List ProofWitness → Emit (List Nat)
  | [] => pure []
  | p :: ps => do
    let k ← compile d p
    return k :: (← compileList d ps)
termination_by structural ps => ps
end

def program (t : Theory) (d : TheoremDecl) (p : ProofWitness) : Except String String := do
  unless p.check t.termSignature t.definitionSignature t.theoremSignature
      d.arguments d.hypotheses d.conclusion do throw "invalid source proof"
  let (k, out) ← (compile d p).run {}
  let mut lines := #[
    s!"_Static_assert(LENGTH(vars) == {d.arguments.length}, \"public parameters\");",
    s!"_Static_assert(LENGTH(inputs) == {d.hypotheses.length}, \"public assumptions\");",
    s!"_Static_assert(LENGTH(law) == {t.theorems.length}, \"theory declarations\");",
    s!"Theorem step[{d.hypotheses.length + out.lines.size}];",
    "for (size_t j = 0; j < LENGTH(inputs); ++j) step[j] = inputs[j];"]
  lines := lines ++ out.lines
  return String.intercalate "\n" (lines.push s!"return step[{k}];\n").toList

end Recipe

def main (args : List String) : IO Unit := do
  let [dir] := args | throw (IO.userError "expected a new output directory")
  let work : System.FilePath := dir
  if ← work.pathExists then throw (IO.userError "output directory exists")
  let spec ← IO.FS.readFile "../../metta/mm0/relational.mm0"
  let [library, _] := spec.splitOn "theorem two " | throw (IO.userError "missing public theorem")
  IO.FS.createDirAll work
  let target := work / "two.mmb"
  let some theory := readTable? | throw (IO.userError "the GSLT has a nonrelational rule")
  let exportTwo base := produce theory [(statement,proof)] base
  let bytes ← IO.ofExcept (exportTwo (← compileLibrary work "base" library))
  IO.FS.writeBinFile target bytes
  let (status, message) ← verify target spec
  unless status == 0 do throw (IO.userError message)
  let wrong := spec.replace "path a c" "path c a"
  unless wrong != spec do throw (IO.userError "missing endpoint mutation")
  let (refused, error) ← verify target wrong
  unless refused == 255 && error.contains "expression mismatch" do
    throw (IO.userError s!"unexpected result for reversed path {refused} {error}")
  -- Both alternatives are well-formed MM0 libraries in their own right.
  -- Neither is the theory generated by the source rules.
  let extra := library ++ "axiom shortcut (x y: obj): $ path x y $;\n"
  let changed := library.replace "path x z" "path z x"
  for (name, variant) in [("extra", extra), ("changed", changed)] do
    let modified ← compileLibrary work name variant
    match exportTwo modified with
    | .error "base does not match the generated theory" => pure ()
    | _ => throw (IO.userError s!"unexpected result for {name} axiom")
  IO.println s!"Formal and stock replay passed for {bytes.size} bytes. Reversed path, extra and changed axioms refused."
  checkScoped work
  checkWitness work
  let vertices ← IO.ofExcept (Recipe.program theory statement Scoped.asVertices)
  let direct ← IO.ofExcept (Recipe.program theory statement proof)
  unless vertices == direct do throw (IO.userError "the two argument interpretations disagree")
  IO.FS.writeFile (work / "two.inc") vertices
  IO.println "The scoped proof and the direct proof give the same Micromath applications."
  match Recipe.program theory {statement with hypotheses := statement.hypotheses.reverse} proof with
  | .error "invalid source proof" => pure ()
  | _ => throw (IO.userError "expected refusal of exchanged assumptions")
  checkExchange work
