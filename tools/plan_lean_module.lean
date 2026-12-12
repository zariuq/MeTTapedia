import Lean

/-! Produce a module header from Lean's parsed import occurrences.
Run with one source to preview the result. Use `--patch` for a unified diff or `--apply` to update sources in place.
`--json` streams a record containing the path and proposed source for each input.
`--meta-import=Name` selects imports used during elaboration. `--internal-import=Name`
keeps a dependency local. `--all-import=Name` also grants private access inside the file. The compatibility default re-exports existing imports.
`--add-all-import=Name` opens the private part of a new direct dependency locally.
`--add-meta-all-import=Name` opens a new dependency's private data for elaboration.
`--add-import=Name` adds an ordinary dependency without re-exporting it.
`--add-public-import=Name` adds an ordinary re-export of a direct dependency.
`--add-public-meta-import=Name` adds a direct dependency for exported elaborator code.
`--expose` also exports definition bodies in the initial public section.

Header placement follows Lean 4.36's `script/Modulize.lean`. -/

open Lean Parser.Module

private def insertAt (s : String) (p : String.Pos.Raw) (part : String) : String :=
  let pos := s.pos! p
  s.extract s.startPos pos ++ part ++ s.extract pos s.endPos

private def plan (source file : String)
    (metaImports internalImports allImports addedMeta addedAll addedMetaAll addedInternal addedPublic addedPublicMeta :
      List String)
    (expose : Bool) : IO String := do
  let ctx := Parser.mkInputContext source file
  let (header, state, messages) ← Parser.parseHeader ctx
  if messages.hasErrors then throw <| IO.userError s!"invalid import header in {file}"
  let `(header| $[module%$modTk]? $[prelude%$preludeTk]? $imports:import*) := header
    | throw <| IO.userError s!"unexpected header in {file}"
  if modTk.isSome then return source
  let names := (Lean.Elab.HeaderSyntax.imports header false).map (·.module.toString)
  for name in metaImports ++ internalImports ++ allImports do
    unless names.contains name do throw <| IO.userError s!"{file} has no import of {name}"
  let mut addedLines := ""
  let additions := (addedMeta.map ("meta import ", ·) ++ addedAll.map ("import all ", ·) ++
    addedMetaAll.map ("meta import all ", ·) ++
    addedInternal.map ("import ", ·) ++
    addedPublic.map ("public import ", ·) ++ addedPublicMeta.map ("public meta import ", ·)).eraseDups
  for (keyword, name) in additions do
    let line := keyword ++ name ++ "\n"
    let input := Parser.mkInputContext ("module\n" ++ line) file
    let (extra, rest, errors) ← Parser.parseHeader input
    let entries := Lean.Elab.HeaderSyntax.imports extra false
    unless !errors.hasErrors && entries.size == 1 &&
        entries[0]?.any (·.module.toString == name) && input.atEnd rest.pos do
      throw <| IO.userError s!"invalid import name {name}"
    if names.contains name then throw <| IO.userError s!"{file} already imports {name}. Set the mode on that import."
    addedLines := addedLines ++ line
  let start := header.raw.getPos?.getD state.pos
  let env ← mkEmptyEnvironment
  let mut cursor := state
  let mut docEnd := none
  let mut hasBody := false
  repeat
    let (command, next, parseMessages) :=
      Parser.parseCommand ctx { env, options := {} } cursor messages
    if command.isOfKind ``Parser.Command.moduleDoc && !parseMessages.hasErrors then
      docEnd := command.getTailPos?
      cursor := next
    else
      hasBody := !command.isOfKind ``Parser.Command.eoi || parseMessages.hasErrors
      break
  let mut result := source
  if hasBody then
    let atEnd := docEnd <|> header.raw.getTailPos?
    let sectionText := if expose then "@[expose] public section" else "public section"
    let before := if imports.isEmpty && preludeTk.isNone && atEnd.isNone then "" else "\n\n"
    let after := if atEnd.isNone then "\n\n" else ""
    result := insertAt result (atEnd.getD start) (before ++ sectionText ++ after)
  for entry in imports.reverse do
    let `(Parser.Module.import| import%$importTk $name) := entry
      | throw <| IO.userError s!"unexpected legacy import in {file}"
    let n := name.getId.toString
    let some position := entry.raw.getPos? | throw <| IO.userError "missing import position"
    let visibility := if internalImports.contains n then "" else "public "
    let ordinary := s!"{visibility}import {n}\n"
    if allImports.contains n then
      let some tailPos := importTk.getTailPos? | throw <| IO.userError "missing import keyword"
      result := insertAt result tailPos " all"
      let publicLine := if internalImports.contains n then "" else ordinary
      let metaLine := if metaImports.contains n then s!"{visibility}meta import {n}\n" else ""
      result := insertAt result position (publicLine ++ metaLine)
    else if metaImports.contains n then
      result := insertAt result position (ordinary ++ visibility ++ "meta ")
    else
      result := insertAt result position visibility
  if let some preludeTk := preludeTk then
    if !addedLines.isEmpty then
      let some tailPos := preludeTk.getTailPos? | throw <| IO.userError "missing prelude position"
      result := insertAt result tailPos ("\n" ++ addedLines)
      addedLines := ""
  let pos := result.pos! start
  let prefixText := result.extract result.startPos pos
  let prefixText := if prefixText.trimAscii.isEmpty then prefixText else prefixText.trimAsciiEnd.toString ++ "\n"
  let suffix := result.extract pos result.endPos
  if addedLines.isEmpty && suffix.isEmpty then
    return prefixText ++ "module\n"
  return prefixText ++ "module\n\n" ++ addedLines ++ suffix

private def unifiedDiff (path before after : String) : IO String := do
  IO.FS.withTempFile fun handle candidate => do
    handle.putStr after
    handle.flush
    unless (← IO.FS.readFile path) == before do
      throw <| IO.userError s!"{path} changed while computing its patch"
    let resolved ← IO.FS.realPath path
    let parent := resolved.parent.getD "."
    let repository ← IO.Process.output {cmd := "git", args := #["-C", parent.toString, "rev-parse", "--show-toplevel"]}
    let prefixPath := repository.stdout.trimAscii.toString ++ "/"
    let label := if repository.exitCode == 0 && resolved.toString.startsWith prefixPath then
      (resolved.toString.drop prefixPath.length).toString else resolved.fileName.getD "source.lean"
    let output ← IO.Process.output { cmd := "diff", args := #["-u", "--label", s!"a/{label}",
      "--label", s!"b/{label}", "--", path, candidate.toString] }
    if output.exitCode > 1 then throw <| IO.userError output.stderr
    return output.stdout

def main (args : List String) : IO Unit := do
  let (opts, paths) := args.partition (·.startsWith "--")
  let names (option : String) := opts.filterMap fun arg =>
    if arg.startsWith option then some (arg.drop option.length).toString else none
  let apply := opts.contains "--apply"
  let patch := opts.contains "--patch"
  let json := opts.contains "--json"
  unless !paths.isEmpty && ([apply, patch, json].count true ≤ 1) &&
      (apply || patch || json || paths.length == 1) &&
      opts.all (fun o => o == "--apply" || o == "--patch" || o == "--json" || o == "--expose" ||
        o.startsWith "--meta-import=" ||
        o.startsWith "--internal-import=" || o.startsWith "--all-import=" || o.startsWith "--add-meta-import=" ||
        o.startsWith "--add-all-import=" || o.startsWith "--add-meta-all-import=" ||
        o.startsWith "--add-import=" || o.startsWith "--add-public-import=" ||
        o.startsWith "--add-public-meta-import=") do
    throw <| IO.userError "expected [--patch|--apply|--json] [--expose] [--meta-import=Name] [--add-meta-import=Name] [--internal-import=Name] [--all-import=Name] [--add-all-import=Name] [--add-meta-all-import=Name] [--add-import=Name] [--add-public-import=Name] [--add-public-meta-import=Name] SOURCE"
  let planFile (path : String) := do
    let before ← IO.FS.readFile path
    let after ← plan before path (names "--meta-import=") (names "--internal-import=")
      (names "--all-import=") (names "--add-meta-import=") (names "--add-all-import=")
      (names "--add-meta-all-import=")
      (names "--add-import=") (names "--add-public-import=") (names "--add-public-meta-import=")
      (opts.contains "--expose")
    return (path, before, after)
  if json then
    for path in paths do
      let (_, _, after) ← planFile path
      IO.println <| (Json.mkObj [("path", toJson path), ("source", toJson after)]).compress
    return
  let changes ← paths.mapM planFile
  for (path, before, after) in changes do
    if patch then
      if after != before then IO.print (← unifiedDiff path before after)
    else if !apply then IO.print after
    else if after != before then
      unless (← IO.FS.readFile path) == before do throw <| IO.userError s!"{path} changed while planning"
      IO.FS.writeFile path after
