import Mettapedia.GSLT.LanguageDef.ModuleSource.JudgmentsDecode
import Mettapedia.Logic.TierZero.Adequacy.LeanHypothetical
import Mettapedia.Languages.MeTTa.PLeaTTa.Source.Reader
import Mettapedia.GSLT.LanguageDef.ModuleSource.Elaborate
import Lean

/-!
Run from the Lean package with CETTA_ROOT set to the CeTTa checkout.
Read the three proof modules through the grammar parser and compare
the decoded inference data with LeanHypothetical, before evaluation of
any object-language term. The comparison is an executable source check.
-/

set_option autoImplicit false
set_option maxRecDepth 8192

namespace CheckJudgmentSources

open Mettapedia.GSLT.LanguageDef.ModuleSource
open Mettapedia.Languages.MeTTa.OSLFCore (Atom)
open Mettapedia.Logic.TierZero.Adequacy.LeanHypothetical (leanDecls leanRows)
open Mettapedia.OSLF.MeTTaIL.Syntax (Pattern)
open LbnfDecode (Decode node list token)
open Judgments.Decode (judgmentsBlock inferencesBlock)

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

def readTree (root source : System.FilePath) : IO Atom := do
  let file ← IO.FS.realPath source
  let script := "!(import! &self \"lib/tcalc_gslt_read.metta\")\n" ++
    "!(let (gslt:parser $parser) (gslt:module-parser) " ++
    "(let (LangDef:AuthoredParseAccepted $l $a $b ($tree)) (langdef:parse-authored-file $parser " ++
    (Lean.toJson file.toString).compress ++ ") $tree))"
  let result ← IO.Process.output {cmd := (root / "cetta").toString, args := #["-e",script], cwd := some root}
  unless result.exitCode == 0 do throw (IO.userError result.stderr)
  let ["true", tree] := result.stdout.trimAscii.toString.splitOn "\n"
    | throw (IO.userError s!"expected a unique accepted tree for {source.fileName.getD "input"}")
  let atom ← IO.ofExcept (Mettapedia.Languages.MeTTa.PLeaTTa.Source.Runtime.parseSExpr tree)
  IO.ofExcept (importAtom atom)

/-- The pattern representation of ?f[a,...] is the application of
the formal f to the whole ordered spine. Give the common declaration
reader its ordinary PCall notation for that very constructor. -/
partial def readApplications (atom : Atom) : Decode Atom := do
  let .expression fields := atom | return atom
  let children ← fields.mapM readApplications
  let rebuilt := Atom.expression children
  match children with
  | [.symbol "LbnfAstNodeV1", _, .grounded (.string "PApplyFormal"), _, _] =>
    let (_, [name, args]) ← node rebuilt | throw "malformed formal application"
    let actual ← (← list args).mapM fun argument => do
      let ("CArg", [p]) ← node argument | throw "expected a formal argument"
      return p
    let x ← token name
    return Judgments.Decode.Controls.constant Pattern.evalHead (Judgments.Decode.Controls.var x :: actual)
  | _ => return rebuilt

structure Evidence where
  declarations : List Judgments.Declaration := []
  inferences : List Judgments.Inference := []
  formation : List (String × String) := []

def splitBlocks (blocks : List Atom) : Decode (Evidence × List Atom) := do
  let mut data : Evidence := {}
  let mut syntaxBlocks := #[]
  for block in blocks do
    let (label, fields) ← node block
    match label with
    | "BJudgments" =>
      data := {data with declarations := data.declarations ++ (← judgmentsBlock block)}
    | "BInferences" =>
      let checked ← inferencesBlock (← readApplications block)
      data := {data with inferences := data.inferences ++ checked}
    | "BFormation" =>
      let [args] := fields | throw "malformed Formation block"
      for item in ← list args do
        let ("FConversion",[sort,relation]) ← node item | throw "malformed Formation field"
        data := {data with formation := data.formation ++ [(← token sort, ← token relation)]}
    | _ => syntaxBlocks := syntaxBlocks.push block
  return (data, syntaxBlocks.toList)

/-- Keep proof declarations indexed by their introducing theory. Send
the language component to the normal module elaborator. -/
def splitTheory (tree : Atom) : Decode ((String × Evidence) × Atom) := do
  let ("MTheory", [name, params, content]) ← node tree | throw "expected theory"
  let n ← token name
  let parts := match ← node content with
    | ("MExtend", [base, first, rest]) => some (some base, first, rest)
    | ("MBlocks", [first, rest]) => some (none, first, rest)
    | _ => none
  let some (parent, first, rest) := parts | return ((n,{}),tree)
  let (proof, terms) ← splitBlocks (first :: (← list rest))
  let body ← match parent, terms with
    | some base, [] => pure base
    | none, [] => throw "a theory of judgments needs a language"
    | some base, t :: ts =>
      pure (Judgments.Decode.Controls.nodeOf "MExtend" [base,t,Judgments.Decode.Controls.listOf ts])
    | none, t :: ts =>
      pure (Judgments.Decode.Controls.nodeOf "MBlocks" [t,Judgments.Decode.Controls.listOf ts])
  return ((n,proof), Judgments.Decode.Controls.nodeOf "MTheory" [name,params,body])

def document (tree : Atom) : Decode (Module × List (String × Evidence)) := do
  let ("MFile",[im, name, theories, entry]) ← node tree | throw "expected module"
  let results ← (← list theories).mapM splitTheory
  let lang ← LbnfDecode.decodePresentation im name (Judgments.Decode.Controls.listOf (results.map Prod.snd)) entry
  return (lang, results.map Prod.fst)

def inspect : IO Unit := do
  let some root ← IO.getEnv "CETTA_ROOT" | throw (IO.userError "set CETTA_ROOT")
  let mut library : List (String × Module) := []
  for name in ["LeanLogic", "LeanLogicFixtures", "LeanLogicFormationBlindWitness"] do
    let file := name ++ ".module"
    let tree ← readTree root ("../../metta/gslt/module/" ++ file)
    let (src, evidence) ← IO.ofExcept (document tree)
    let theory := fun n => evidence.lookup n
    if name == "LeanLogic" then
      let some base := theory "Lean" | throw (IO.userError "missing Lean")
      unless base.formation = [("Expr","eq")] do throw (IO.userError "unexpected formation judgment")
      let some ext := theory "LeanExt" | throw (IO.userError "missing LeanExt")
      unless ext.declarations.map (·.name) == ["vlookup","fstep","levelZero","neverProp"] &&
          ext.inferences.map (·.name) == ["VarZeta","Let","Zeta","FstepFree","FstepProp"] do
        throw (IO.userError "unexpected extension signature")
    if name == "LeanLogicFixtures" then
      let some fixtures := theory "Environment" | throw (IO.userError "missing environment")
      unless fixtures.inferences.map (·.name) =
          ["LevelZero","LevelOne","LevelScheme","ConstNat","ConstNatZero","ConstId"] do
        throw (IO.userError "unexpected environment")
    for (n,data) in evidence do
      IO.println s!"{name}.{n} {data.declarations.length} declarations {data.inferences.length} inferences {repr data.formation}"
      if name == "LeanLogic" && n == "Lean" then
        unless data.declarations = leanDecls do throw (IO.userError "judgments disagree")
        unless data.inferences = leanRows do
          for (actual,expected) in data.inferences.zip leanRows do
            unless actual = expected do throw (IO.userError s!"{repr actual} versus {repr expected}")
          throw (IO.userError "different number of inferences")
        let some beta := data.inferences.find? (·.name == "Beta") | throw (IO.userError "missing Beta")
        let changed := data.inferences.map fun rule =>
          if rule.name == "Beta" then {beta with premises := beta.premises.reverse} else rule
        if changed = leanRows then throw (IO.userError "lost order of Beta premises")
    match elaborate library src with
    | .error e => throw (IO.userError s!"{file} {repr e}")
    | .ok l =>
      let expected := match name with
        | "LeanLogic" => (13,0)
        | "LeanLogicFixtures" => (16,0)
        | _ => (16,1)
      unless (l.terms.length,l.equations.length) == expected do
        throw (IO.userError s!"unexpected language inventory for {name}")
      IO.println s!"{file} {l.terms.length} constructors {l.equations.length} equations"
    library := (file,src) :: library

#eval inspect

end CheckJudgmentSources
