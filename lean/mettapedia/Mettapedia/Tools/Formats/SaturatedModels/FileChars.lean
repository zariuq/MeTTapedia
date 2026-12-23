import Lean

/-! `file_chars% "path"` is the list of characters of a file, read during elaboration. The path is
relative to the directory of the current source file. The characters become part of the term, so a
theorem about them does not depend on the file being unchanged later. -/

open Lean Elab Term in
elab "file_chars% " s:str : term => do
  let source := System.FilePath.mk (← getFileName)
  let some dir := source.parent | throwErrorAt s "cannot locate the source directory"
  let path := dir / s.getString
  unless ← path.pathExists do throwErrorAt s "no such file: {s.getString}"
  return toExpr (← IO.FS.readFile path).toList
