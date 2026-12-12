module

public import MeTTailCore
public meta import MeTTailCore
public import Mettapedia.Languages.MeTTa.HE.HELanguageDef
public meta import Mettapedia.Languages.MeTTa.HE.HELanguageDef
import Mathlib.Data.List.Nodup


@[expose] public section

namespace Mettapedia.Languages.MeTTa.HE.RewriteIR

open MeTTailCore.MeTTaIL.RewriteIR
open Mettapedia.OSLF.MeTTaIL.Syntax

structure DerivedRule where
  ruleId : String
  ruleName : String
  sourceInstr : String
  sourceLabel : String
  priority : Nat
  leftRepr : String
  rightRepr : String
  premiseRelations : List String
  lhsJson : String
  rhsJson : String
  premisesJson : String
deriving Repr

def rewriteSourceLabel? (rw : RewriteRule) : Option String :=
  match rw.left with
  | .apply "State" (.apply instrLabel _ :: _) => some instrLabel
  | _ => none

def premiseRelations (rw : RewriteRule) : List String :=
  rw.premises.filterMap (fun
    | .relationQuery rel _ => some rel
    | _ => none)

def foldRewriteRules
    (rules : List RewriteRule)
    (idx : Nat)
    (acc : List DerivedRule) : Except String (List DerivedRule) := do
  match rules with
  | [] => pure acc
  | rw :: rest =>
      let sourceLabel ←
        match rewriteSourceLabel? rw with
        | some lbl => pure lbl
        | none => throw s!"rewrite '{rw.name}' does not match State(<Instr>, space, out)"
      let premJsonList := rw.premises.map Premise.renderJson
      let next := acc ++ [{ ruleId := s!"R{idx}"
                            ruleName := rw.name
                            sourceInstr := s!"C_{sourceLabel}"
                            sourceLabel := sourceLabel
                            priority := idx
                            leftRepr := reprStr rw.left
                            rightRepr := reprStr rw.right
                            premiseRelations := premiseRelations rw
                            lhsJson := rw.left.renderJson
                            rhsJson := rw.right.renderJson
                            premisesJson := "[" ++ String.intercalate "," premJsonList ++ "]" }]
      foldRewriteRules rest (idx + 1) next

def toArtifactRule (r : DerivedRule) : RewriteIRRule :=
  { ruleId := r.ruleId
    ruleName := r.ruleName
    sourceInstr := r.sourceInstr
    sourceLabel := r.sourceLabel
    priority := r.priority
    leftRepr := r.leftRepr
    rightRepr := r.rightRepr
    premiseRelations := r.premiseRelations
    lhsJson := some r.lhsJson
    rhsJson := some r.rhsJson
    premisesJson := some r.premisesJson }

def deriveHeRewriteIR? : Except String RewriteIRArtifact := do
  let derived ← foldRewriteRules
    Mettapedia.Languages.MeTTa.HE.LanguageDef.mettaHE.rewrites
    0
    []
  let artifact : RewriteIRArtifact :=
    { schemaVersion := 2
      dialect := "he"
      rules := derived.map toArtifactRule }
  let lintErrs := artifact.lintErrors
  unless lintErrs.isEmpty do
    throw s!"he rewrite-ir lint failed:\n{String.intercalate "\n" lintErrs}"
  pure artifact

def derivationIsOk : Bool :=
  match deriveHeRewriteIR? with
  | .ok _ => true
  | .error _ => false

#guard derivationIsOk = true

def exportHeRewriteIR (outDir : System.FilePath) : IO UInt32 := do
  match deriveHeRewriteIR? with
  | .error err =>
      IO.println s!"he rewrite-ir derivation failed: {err}"
      pure 2
  | .ok artifact =>
      let jsonPath := outDir / "he.rewrite_ir.json"
      let checksumPath := outDir / "he.rewrite_ir.checksum"
      IO.FS.createDirAll outDir
      IO.FS.writeFile jsonPath (artifact.renderJson ++ "\n")
      IO.FS.writeFile checksumPath (artifact.checksumString ++ "\n")
      IO.println s!"exported he rewrite-ir artifact to {outDir}"
      pure 0

def checkHeRewriteIR (outDir : System.FilePath) : IO UInt32 := do
  match deriveHeRewriteIR? with
  | .error err =>
      IO.println s!"he rewrite-ir derivation failed: {err}"
      pure 2
  | .ok artifact =>
      let jsonPath := outDir / "he.rewrite_ir.json"
      let checksumPath := outDir / "he.rewrite_ir.checksum"
      try
        let jsonText ← IO.FS.readFile jsonPath
        let checksumText ← IO.FS.readFile checksumPath
        let jsonOk := jsonText.trimAscii.toString == artifact.renderJson.trimAscii.toString
        let checksumOk := checksumText.trimAscii.toString == artifact.checksumString.trimAscii.toString
        if jsonOk && checksumOk then
          IO.println s!"[ok] he rewrite-ir artifacts match at {outDir}"
          pure 0
        else
          IO.println s!"[drift] he rewrite-ir artifacts mismatch at {outDir}"
          if !jsonOk then
            IO.println s!"  json mismatch at {jsonPath}"
          if !checksumOk then
            IO.println s!"  checksum mismatch at {checksumPath}"
          pure 3
      catch e =>
        IO.println s!"he rewrite-ir artifact check failed: {e}"
        pure 2

def usage : String :=
  String.intercalate "\n"
    [ "he rewrite-ir commands:"
    , "  export <out-dir>"
    , "  export            (default out-dir: artifacts/transition)"
    , "  check <out-dir>"
    , "  check             (default out-dir: artifacts/transition)"
    , "  (exports he.rewrite_ir.*)"
    ]

def defaultOutDir : System.FilePath :=
  "artifacts/transition"

def runCli (args : List String) : IO UInt32 := do
  match args with
  | ["export", outDir] => exportHeRewriteIR outDir
  | ["export"] => exportHeRewriteIR defaultOutDir
  | ["check", outDir] => checkHeRewriteIR outDir
  | ["check"] => checkHeRewriteIR defaultOutDir
  | _ =>
      IO.println usage
      pure 1

end Mettapedia.Languages.MeTTa.HE.RewriteIR
