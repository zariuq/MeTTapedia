module

public import Lean
public import Lean.Elab.Import
public meta import Mettapedia.Tools.ExposedRepr

/-!
# Pinned upstream semantic definitions

This build adapter elaborates an upstream Lean source file after checking its
exact digest. Its definitions and proofs are checked by the ordinary kernel.
The adapter is not imported by the portable resource semantics. Qualification
re-elaborates clients, since the external source is not a Lake dependency.
-/

@[expose] public section

set_option autoImplicit false

open Lean Elab Command

private meta def stripArchitectureRepr (opt : Syntax) : CommandElabM Syntax := do
  unless opt.isOfKind ``Parser.Command.optDeriving && opt.getNumArgs == 1 do
    throwError "unrecognized architecture deriving syntax"
  let clause := opt[0]
  if clause.isNone then throwError "architecture type has no deriving clause"
  unless clause.getNumArgs == 2 do throwError "unrecognized architecture deriving clause"
  let elements := clause[1].getArgs
  let mut kept := #[]
  let mut removed := 0
  for i in [0:elements.size] do
    if i % 2 == 0 then
      let cls := elements[i]!
      unless cls.isOfKind ``Parser.Command.derivingClass && cls.getNumArgs == 2 do
        throwError "unrecognized architecture derived class"
      if cls[1].isIdent && (cls[1].getId == `Repr || cls[1].getId == `_root_.Repr) then
        unless cls[0].isNone do throwError "architecture Repr request has modifiers"
        removed := removed + 1
      else
        unless kept.isEmpty do kept := kept.push (Syntax.atom .none ",")
        kept := kept.push cls
  unless removed == 1 do throwError "architecture type must derive Repr exactly once"
  let clause := if kept.isEmpty then Syntax.node .none `null #[]
    else clause.setArg 1 (Syntax.node .none `null kept)
  pure (opt.setArg 0 clause)

private meta def loadPinnedCommands (filename digest : String)
    (expectedImports : Array Name) (phaseDefinitions : Array Name := #[]) (publicReprs : Array Name := #[]) : CommandElabM Unit := do
  let hash ← IO.Process.output { cmd := "sha256sum", args := #[filename] }
  unless hash.exitCode == 0 && hash.stdout.startsWith (digest ++ " ") do
    throwError "architecture model source digest mismatch"
  let source ← IO.FS.readFile filename
  let context := Parser.mkInputContext source filename
  let (header, initialCursor, headerMessages) ← Parser.parseHeader context
  if headerMessages.hasErrors || HeaderSyntax.isModule header then
    throwError "unsupported architecture model source header"
  let dependencies := HeaderSyntax.imports header false
  unless dependencies.map (·.module) == expectedImports &&
      dependencies.all (fun dependency => !dependency.isMeta && !dependency.importAll) do
    throwError "architecture model source imports differ from the declared dependency list"
  let complete ← withReader (fun reader => { reader with fileName := filename, fileMap := context.fileMap }) do
    let mut cursor := initialCursor
    let mut visited : Array Name := #[]
    let mut visitedRepr : Array Name := #[]
    for _ in [0:source.utf8ByteSize + 1] do
      let scope ← getScope
      let parseContext : Parser.ParserModuleContext := {
        env := ← getEnv
        options := ← getOptions
        currNamespace := scope.currNamespace
        openDecls := scope.openDecls }
      let (command, next, messages) := Parser.parseCommand context parseContext cursor {}
      if messages.hasErrors then throwError "architecture model source parse failed"
      if command.isOfKind ``Parser.Command.eoi then
        unless phaseDefinitions.all visited.contains do
          throwError "declared architecture meta definition missing"
        unless publicReprs.all visitedRepr.contains do
          throwError "declared architecture exposed Repr type missing"
        return true
      if Parser.isTerminalCommand command then
        throwError "architecture model source contains an import or early exit"
      unless next.pos.byteIdx > cursor.pos.byteIdx do
        throwError "architecture model source parser made no progress"
      if command.isOfKind ``Parser.Command.declaration &&
          command[1].isOfKind ``Parser.Command.definition &&
          command[1][1][0].isIdent then
        let definition := scope.currNamespace ++ command[1][1][0].getId
        if publicReprs.contains definition then
          throwError "architecture exposed Repr target is a definition, not a type"
        if phaseDefinitions.contains definition then
          if visited.contains definition then
            throwError "duplicate architecture meta definition"
          withScope (fun current => { current with isMeta := true }) (elabCommand command)
          unless isMarkedMeta (← getEnv) definition do
            throwError "architecture definition did not acquire the requested meta phase"
          visited := visited.push definition
        else
          elabCommand command
      else if command.isOfKind ``Parser.Command.declaration &&
          (command[1].isOfKind ``Parser.Command.inductive || command[1].isOfKind ``Parser.Command.structure) &&
          command[1][1][0].isIdent then
        let typeName := scope.currNamespace ++ command[1][1][0].getId
        if phaseDefinitions.contains typeName then
          throwError "architecture meta target is a type, not a definition"
        if publicReprs.contains typeName then
          if visitedRepr.contains typeName then throwError "duplicate architecture exposed Repr type"
          let decl := command[1]
          let idx := if decl.isOfKind ``Parser.Command.inductive then 6 else 5
          let derivingClause ← stripArchitectureRepr decl[idx]
          elabCommand (command.setArg 1 (decl.setArg idx derivingClause))
          elabCommand (← `(derive_exposed_repr $(mkIdent (`_root_ ++ typeName))))
          visitedRepr := visitedRepr.push typeName
        else
          elabCommand command
      else
        elabCommand command
      if (← get).messages.hasErrors then throwError "architecture model source elaboration failed"
      cursor := next
    pure false
  unless complete do throwError "architecture model source did not terminate"

elab "tisa_model_source% " path:str " sha256 " digest:str : command =>
  loadPinnedCommands path.getString digest.getString #[]

/-- Headers are checked; file-local openings and EOF namespace closure do not leak. -/
elab "tisa_model_file% " path:str " sha256 " digest:str
    " imports " "[" dependencies:ident,* "]" : command => do
  withScope (fun scope => { scope with openDecls := [] }) do
    loadPinnedCommands path.getString digest.getString (dependencies.getElems.map (·.getId))

/-- Keep the authenticated source and explicitly identify its elaborator definitions. -/
elab "tisa_phased_model_file% " path:str " sha256 " digest:str
    " imports " "[" dependencies:ident,* "]" " meta " "[" phase:ident,* "]" : command => do
  let names := phase.getElems.map (·.getId)
  unless names.size == names.toList.eraseDups.length do
    throwError "duplicate names in the architecture meta declaration list"
  withScope (fun scope => { scope with openDecls := [] }) do
    loadPinnedCommands path.getString digest.getString (dependencies.getElems.map (·.getId)) names

/-- Re-derive explicitly selected authenticated `Repr` instances with public total formatters. -/
elab "tisa_exposed_repr_model_file% " path:str " sha256 " digest:str
    " imports " "[" dependencies:ident,* "]" " exposed_repr " "[" reprs:ident,* "]" : command => do
  let names := reprs.getElems.map (·.getId)
  unless names.size == names.toList.eraseDups.length do
    throwError "duplicate names in the architecture exposed Repr list"
  withScope (fun scope => { scope with openDecls := [] }) do
    loadPinnedCommands path.getString digest.getString (dependencies.getElems.map (·.getId)) #[] names
