import Mettapedia.GSLT.LanguageDef.ModuleFormat.SouffleDatalog
import Mettapedia.GSLT.LanguageDef.ModuleFormat.SourceSyntaxExport
import Mettapedia.GSLT.LanguageDef.ModuleFormat.SourceSyntaxNativePlan
import Mettapedia.GSLT.LanguageDef.ModuleFormat.SouffleDatalogSourcePolicy

open Mettapedia.GSLT.LanguageDef.ModuleFormat

def main (arguments : List String) : IO UInt32 := do
  let (outputPath, direct) ← match arguments with
    | [outputPath] => pure (outputPath, false)
    | ["--direct", outputPath] => pure (outputPath, true)
    | _ => throw (IO.userError "expected [--direct] OUTPUT")
  let some description := SouffleDatalog.syntaxDescription?
    | throw (IO.userError "actual authored syntax or selected profile port was refused")
  let output := System.FilePath.mk outputPath
  if direct then
    SourceSyntaxNativePlan.exportDescription description SouffleDatalog.SourcePolicy.filters output
  else
    SourceSyntaxExport.exportDescription description output
  pure 0
