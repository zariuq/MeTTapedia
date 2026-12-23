module

public import Mettapedia.GSLT.LanguageDef.ModuleSource.JudgmentsDecode
public import Mettapedia.GSLT.LanguageDef.ModuleSource.JudgmentCommands
public import Mettapedia.Languages.MeTTa.PLeaTTa.Source.Reader
public import Lean.Data.Json

/-!
# Reading a module tree emitted by the grammar parser

A uniquely accepted tree carries separate declaration and judgment
data. Keep them together, indexed by the theory which introduced them.
The inspection scripts compare this result with the Lean file command.
-/

@[expose] public section

set_option autoImplicit false

namespace CheckJudgmentSources

open Mettapedia.GSLT.LanguageDef.ModuleSource
open Mettapedia.Languages.MeTTa.OSLFCore (Atom)
open LbnfDecode (Decode)

abbrev Surface := Mettapedia.Languages.MeTTa.PLeaTTa.Source.Atom

mutual
def importAtom : Surface → Decode Atom
  | .sym s => pure (.symbol s)
  | .gnd (.str s) => pure (.grounded (.string s))
  | .gnd (.int n) => pure (.grounded (.int n))
  | .expr xs => return .expression (← importArgs xs)
  | _ => throw "unexpected atom in the grammar tree"
termination_by structural a => a

def importArgs : List Surface → Decode (List Atom)
  | [] => pure []
  | arg :: rest => return (← importAtom arg) :: (← importArgs rest)
termination_by structural xs => xs
end

/-- The selected executable can be a build-specific binary. Always
load the grammar and libraries from the given checkout. -/
def runCeTTa (root : System.FilePath) (args : Array String) : IO String := do
  let binary ← match ← IO.getEnv "CETTA_BIN" with
    | some path => IO.FS.realPath path
    | none => IO.FS.realPath (root / "cetta")
  let result ← IO.Process.output {cmd := binary.toString, args, cwd := some root}
  unless result.exitCode == 0 do throw (IO.userError result.stderr)
  return result.stdout

private def parseTree (root : System.FilePath) (parser input label : String) : IO Atom := do
  let script := "!(import! &self \"lib/tcalc_gslt_read.metta\")\n" ++
    "!(let (gslt:parser $parser) (gslt:module-parser) " ++
    "(let (LangDef:AuthoredParseAccepted $l $a $b ($tree)) (" ++ parser ++ " $parser " ++
    (Lean.toJson input).compress ++ ") $tree))"
  let stdout ← runCeTTa root #["-e",script]
  let ["true", tree] := stdout.trimAscii.toString.splitOn "\n"
    | throw (IO.userError s!"expected a unique accepted tree for {label}")
  let atom ← IO.ofExcept (Mettapedia.Languages.MeTTa.PLeaTTa.Source.Runtime.parseSExpr tree)
  IO.ofExcept (importAtom atom)

@[no_expose] def readTree (root source : System.FilePath) : IO Atom := do
  let file ← IO.FS.realPath source
  parseTree root "langdef:parse-authored-file" file.toString (source.fileName.getD "input")

@[no_expose] def readText (root : System.FilePath) (text : String) : IO Atom :=
  parseTree root "langdef:parse-authored-text" text "module text"

abbrev Evidence := Judgments.Blocks

export Mettapedia.GSLT.LanguageDef.ModuleSource.Judgments.Decode
  (splitBlocks splitTheory document)

end CheckJudgmentSources
