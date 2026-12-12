module

public import MeTTailCore
public meta import MeTTailCore
public import Mettapedia.Languages.MM0Lite.LanguageDef
public meta import Mettapedia.Languages.MM0Lite.LanguageDef
import Mathlib.Data.List.Nodup


@[expose] public section

namespace Mettapedia.Languages.MM0Lite.RewriteIR

open MeTTailCore.MeTTaIL.RewriteIR
open Mettapedia.OSLF.MeTTaIL.Syntax
open Mettapedia.Languages.MM0Lite.LanguageDef

structure DerivedRule where
  ruleId : String
  ruleName : String
  sourceInstr : String
  sourceLabel : String
  priority : Nat
  leftRepr : String
  rightRepr : String
  premiseRelations : List String
deriving Repr

def rewriteSourceLabel? (rw : RewriteRule) : Option String :=
  match rw.left with
  | .apply "MMState" (.apply "ICons" (.apply instrLabel _ :: _) :: _)
  => some instrLabel
  | .apply "MMState" (.apply "INil" [] :: _)
  => some "INil"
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
        | none => throw s!"rewrite '{rw.name}' does not match MMState instruction shape"
      let next := acc ++ [{ ruleId := s!"R{idx}"
                            ruleName := rw.name
                            sourceInstr := s!"C_{sourceLabel}"
                            sourceLabel := sourceLabel
                            priority := idx
                            leftRepr := reprStr rw.left
                            rightRepr := reprStr rw.right
                            premiseRelations := premiseRelations rw }]
      foldRewriteRules rest (idx + 1) next

def toArtifactRule (r : DerivedRule) : RewriteIRRule :=
  { ruleId := r.ruleId
    ruleName := r.ruleName
    sourceInstr := r.sourceInstr
    sourceLabel := r.sourceLabel
    priority := r.priority
    leftRepr := r.leftRepr
    rightRepr := r.rightRepr
    premiseRelations := r.premiseRelations }

def deriveMM0RewriteIR? : Except String RewriteIRArtifact := do
  let derived ← foldRewriteRules mm0Lite.rewrites 0 []
  let artifact : RewriteIRArtifact :=
    { schemaVersion := 1
      dialect := "mm0lite"
      rules := derived.map toArtifactRule }
  let lintErrs := artifact.lintErrors
  unless lintErrs.isEmpty do
    throw s!"mm0lite rewrite-ir lint failed:\n{String.intercalate "\n" lintErrs}"
  pure artifact

def derivationIsOk : Bool :=
  match deriveMM0RewriteIR? with
  | .ok _ => true
  | .error _ => false

#guard derivationIsOk = true

def exportMM0RewriteIR (outDir : System.FilePath) : IO UInt32 := do
  match deriveMM0RewriteIR? with
  | .error err =>
      IO.println s!"mm0lite rewrite-ir derivation failed: {err}"
      pure 2
  | .ok artifact =>
      let jsonPath := outDir / "mm0lite.rewrite_ir.json"
      let checksumPath := outDir / "mm0lite.rewrite_ir.checksum"
      IO.FS.createDirAll outDir
      IO.FS.writeFile jsonPath (artifact.renderJson ++ "\n")
      IO.FS.writeFile checksumPath (artifact.checksumString ++ "\n")
      IO.println s!"exported mm0lite rewrite-ir artifact to {outDir}"
      pure 0

def checkMM0RewriteIR (outDir : System.FilePath) : IO UInt32 := do
  match deriveMM0RewriteIR? with
  | .error err =>
      IO.println s!"mm0lite rewrite-ir derivation failed: {err}"
      pure 2
  | .ok artifact =>
      let jsonPath := outDir / "mm0lite.rewrite_ir.json"
      let checksumPath := outDir / "mm0lite.rewrite_ir.checksum"
      try
        let jsonText ← IO.FS.readFile jsonPath
        let checksumText ← IO.FS.readFile checksumPath
        let jsonOk := jsonText.trimAscii.toString == artifact.renderJson.trimAscii.toString
        let checksumOk := checksumText.trimAscii.toString == artifact.checksumString.trimAscii.toString
        if jsonOk && checksumOk then
          IO.println s!"[ok] mm0lite rewrite-ir artifact matches at {outDir}"
          pure 0
        else
          IO.println s!"[drift] mm0lite rewrite-ir artifact mismatch at {outDir}"
          if !jsonOk then
            IO.println s!"  json mismatch at {jsonPath}"
          if !checksumOk then
            IO.println s!"  checksum mismatch at {checksumPath}"
          pure 3
      catch e =>
        IO.println s!"mm0lite rewrite-ir artifact check failed: {e}"
        pure 2

end Mettapedia.Languages.MM0Lite.RewriteIR
