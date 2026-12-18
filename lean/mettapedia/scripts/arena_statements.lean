import Mettapedia.Tools.Formats.Lean.ArenaNDJSON
import Mettapedia.Tools.Formats.Lean.ArenaProjNDJSON
import Mettapedia.Languages.MM0.LeanLogic.ArenaStatement
import Mettapedia.Languages.MM0.LeanLogic.ProjStatement
import Mettapedia.Languages.MM0.LeanLogic.ArenaInductAdmit
import Mettapedia.Languages.MM0.LeanLogic.NestedInductAdmit
import Mettapedia.Languages.MM0.Formats.MMB.Decode
import Mettapedia.Languages.MM0.Formats.MMB.Statements

/-!
Independent public MM0 statement generator for lean4export 3.1.0 NDJSON files.

Imports only `ArenaNDJSON`, `ArenaStatement`, and MMB statement decoding (no derivation
search, no reconstructor, no proof compiler, and no MM1 proof renderer). Never infers
sort levels for axioms: when an export contains `axiom` declarations, producer-chosen
sort levels are matched strictly from an existing `.mmb` via `--mmb BINARY.mmb` using
`ArenaStatement.matchAxiomFormation?`.

Strict four-way outcome contract:
  0 — ACCEPT: public `.mm0` specification written
  1 — REJECT: justified source invalidity (malformed JSON/UTF-8, bad indices, unbound vars,
      anonymous name, or supplied `.mmb` failing independent axiom sort-pattern matching)
  2 — DECLINE: unsupported NDJSON version/constructor/declaration kind or MM0 label collision
  3 — PRODUCER-ERROR: internal error in our own statement renderer or missing `--mmb` levels
-/

set_option autoImplicit false

open Lean4Lean
open Mettapedia.Tools.Formats.Lean.ArenaNDJSON
open Mettapedia.Tools.Formats.Lean.ArenaProjNDJSON
open Mettapedia.Languages.MM0
open Mettapedia.Languages.MM0.Formats.MMB
open Mettapedia.Languages.MM0.LeanLogic.ArenaStatement
open Mettapedia.Languages.MM0.LeanLogic.ProjStatement
open Mettapedia.Languages.MM0.LeanLogic.ArenaInductAdmit
open Mettapedia.Languages.MM0.LeanLogic.NestedInductAdmit

private def extractAxiomLevelsFromMMB (mmbPath : System.FilePath) (decls : List ArenaDecl) :
    IO (Except String (List (Lean.Name × VLevel))) := do
  let mmbBytes ← IO.FS.readBinFile mmbPath
  let some (tables, statements) := Decode.file mmbBytes
    | return .error "invalid MMB input"
  let some rules := tables.thms.mapM (Statements.theoremDecl tables.terms)
    | return .error "malformed MMB rule table"
  let rulesArr := rules.toArray
  let mut thmDecls : Array Kernel.TheoremDecl := #[]
  let mut r := 0
  for st in statements do
    if st.isLocal then
      match st.statement.kind with
      | .theoremDecl => r := r + 1
      | _ => return .error "unexpected local declaration in MMB"
    else
      match st.statement.kind with
      | .axiomDecl => r := r + 1
      | .theoremDecl =>
        let some td := rulesArr[r]? | return .error "missing theorem decl in MMB"
        thmDecls := thmDecls.push td
        r := r + 1
      | _ => pure ()
  let expectedCount := decls.foldl (fun acc d =>
    acc + d.letObligations.length +
      match d with
      | .thm _ => 2
      | .defn _ => 1
      | .axm _ => 1
      | .induct _ => 0
      | .quot _ => 0) 0
  unless thmDecls.size == expectedCount do
    return .error s!"MMB theorem count mismatch (binary={thmDecls.size}, expected={expectedCount})"
  let mut idx := 0
  let mut axLevels : Array (Lean.Name × VLevel) := #[]
  for d in decls, i in [:decls.length] do
    idx := idx + d.letObligations.length
    match d with
    | .thm _ => idx := idx + 2
    | .defn _ => idx := idx + 1
    | .induct _ => pure ()
    | .quot _ => pure ()
    | .axm a =>
      let some td := thmDecls[idx]? | return .error s!"missing axiom formation theorem #{i} ('{a.name}')"
      idx := idx + 1
      let some ℓ := matchAxiomFormation? a td.conclusion
        | return .error s!"axiom '{a.name}' conclusion in MMB does not match 'T ≡ T : Sort ℓ' with well-scoped level"
      axLevels := axLevels.push (a.name, ℓ)
  return .ok axLevels.toList

private def extractProjAxiomLevelsFromMMB (mode : LitMode) (mmbPath : System.FilePath)
    (decls : List (ArenaProjDeclM mode)) :
    IO (Except String (List (Lean.Name × VLevel))) := do
  let mmbBytes ← IO.FS.readBinFile mmbPath
  let some (tables, statements) := Decode.file mmbBytes
    | return .error "invalid MMB input"
  let some rules := tables.thms.mapM (Statements.theoremDecl tables.terms)
    | return .error "malformed MMB rule table"
  let rulesArr := rules.toArray
  let mut thmDecls : Array Kernel.TheoremDecl := #[]
  let mut r := 0
  for st in statements do
    if st.isLocal then
      match st.statement.kind with
      | .theoremDecl => r := r + 1
      | _ => return .error "unexpected local declaration in MMB"
    else
      match st.statement.kind with
      | .axiomDecl => r := r + 1
      | .theoremDecl =>
        let some td := rulesArr[r]? | return .error "missing theorem decl in MMB"
        thmDecls := thmDecls.push td
        r := r + 1
      | _ => pure ()
  let expectedCount := decls.foldl (fun acc d =>
    acc + d.letObligations.length +
      match d with
      | .thm _ => 2
      | .defn _ => 1
      | .axm _ => 1
      | .induct _ => 0
      | .quot _ => 0) 0
  unless thmDecls.size == expectedCount do
    return .error s!"MMB theorem count mismatch (binary={thmDecls.size}, expected={expectedCount})"
  let mut idx := 0
  let mut axLevels : Array (Lean.Name × VLevel) := #[]
  for d in decls, i in [:decls.length] do
    idx := idx + d.letObligations.length
    match d with
    | .thm _ => idx := idx + 2
    | .defn _ => idx := idx + 1
    | .induct _ => pure ()
    | .quot _ => pure ()
    | .axm a =>
      let some td := thmDecls[idx]? | return .error s!"missing axiom formation theorem #{i} ('{a.name}')"
      idx := idx + 1
      let some ℓ := matchProjAxiomFormationWith? a td.conclusion
        | return .error s!"axiom '{a.name}' conclusion in MMB does not match 'T ≡ T : Sort ℓ' with well-scoped level"
      axLevels := axLevels.push (a.name, ℓ)
  return .ok axLevels.toList

private def checkProjStatementsBoundLimit {mode : LitMode}
    (stmts : List (PublicProjDeclStatementM mode)) : Except String Unit := do
  for s in stmts do
    match s.claim with
    | .inductBlock _ _ | .quotBlock _ => pure ()
    | _ =>
      for lc in s.letClaims do
        if lc.bound > 55 then
          throw s!"{lc.label}: MMB bound-variable limit 55 exceeded: {lc.bound} needed"
      if let some fc := s.formation? then
        if fc.bound > 55 then
          throw s!"{fc.label}: MMB bound-variable limit 55 exceeded: {fc.bound} needed"
      if s.bound > 55 then
        throw s!"{s.label}: MMB bound-variable limit 55 exceeded: {s.bound} needed"

private def countPublicProjDeclTheorems {mode : LitMode}
    (stmts : List (PublicProjDeclStatementM mode)) : Nat :=
  stmts.foldl (fun acc s => acc + s.allLabels.length) 0

private def parseArgsAux : List String → Option String → Option System.FilePath → Nat →
    Except String (Option String × Option System.FilePath × Nat × String × String)
  | "--import" :: importFile :: rest, _, mmb?, maxStr =>
      parseArgsAux rest (some s!"import \"{importFile}\";") mmb? maxStr
  | "--mmb" :: mmbPath :: rest, imp?, _, maxStr =>
      parseArgsAux rest imp? (some mmbPath) maxStr
  | "--max-str-len" :: lenStr :: rest, imp?, mmb?, _ =>
      match lenStr.toNat? with
      | some n => parseArgsAux rest imp? mmb? n
      | none => .error s!"invalid --max-str-len '{lenStr}'"
  | [inputPath, outputPath], imp?, mmb?, maxStr =>
      .ok (imp?, mmb?, maxStr, inputPath, outputPath)
  | _, _, _, _ => .error "invalid arguments"

/-- Check that no public theorem in `stmts` exceeds MMB's 55-bound-variable format limit. -/
private def checkStatementsBoundLimit (stmts : List PublicDeclStatement) : Except String Unit := do
  for s in stmts do
    match s.claim with
    | .inductBlock _ _ | .quotBlock _ => pure ()
    | _ =>
      for lc in s.letClaims do
        if lc.bound > 55 then
          throw s!"{lc.label}: MMB bound-variable limit 55 exceeded: {lc.bound} needed"
      if let some fc := s.formation? then
        if fc.bound > 55 then
          throw s!"{fc.label}: MMB bound-variable limit 55 exceeded: {fc.bound} needed"
      if s.bound > 55 then
        throw s!"{s.label}: MMB bound-variable limit 55 exceeded: {s.bound} needed"

def main (args : List String) : IO UInt32 := do
  let (modeTag?, args) := match args with
    | "--proj" :: rest => (some "proj", rest)
    | "--natlit" :: rest => (some "natlit", rest)
    | "--strlit" :: rest => (some "strlit", rest)
    | "--natops" :: rest => (some "natops", rest)
    | _ => (none, args)
  let (explicitImport?, mmbPath?, maxStrLen, inputPath, outputPath) ←
    match parseArgsAux args none none maxStrLitLen with
    | .ok v => pure v
    | .error err =>
      IO.eprintln s!"PRODUCER-ERROR: {err}"
      IO.eprintln "usage: arena_statements.lean [--proj | --natlit | --strlit | --natops] [--import FILE.mm0] [--mmb BINARY.mmb] [--max-str-len N] INPUT.ndjson OUTPUT.mm0"
      return 3
  let projMode? : Option LitMode := match modeTag? with
    | some "proj" => some (.unary natLitUnaryBound)
    | some "natlit" => some (.compactNat maxNatLitInputDigits)
    | some "strlit" => some (.compact maxNatLitInputDigits maxStrLen)
    | some "natops" => some (.compact maxNatLitInputDigits maxStrLen)
    | _ => none
  let coreImportLine := explicitImport?.getD "import \"alpha.mm0\";"
  let bytes ← IO.FS.readBinFile inputPath
  if let some mode := projMode? then
    let defaultImp :=
      if modeTag? == some "natops" then "import \"natops.mm0\";"
      else if mode.allowsCompactStr then "import \"strlit.mm0\";"
      else if mode.allowsCompactNat then "import \"natlit.mm0\";"
      else "import \"proj.mm0\";"
    let projImportLine := explicitImport?.getD defaultImp
    match decodeProjBytesWith mode bytes with
    | .declined reason =>
      IO.eprintln s!"DECLINE: {reason}"
      return 2
    | .rejected reasonProj =>
      IO.eprintln s!"REJECT: {reasonProj}"
      return 1
    | .ok pexp =>
      let blocks ← match admitProjInductBlocksSpec pexp.decls with
        | .error (.declined r) =>
          IO.eprintln s!"DECLINE: {r}"
          return 2
        | .error (.rejected r) =>
          IO.eprintln s!"REJECT: {r}"
          return 1
        | .ok bs => pure bs
      let dOf := specBlockMapOfList blocks
      match buildProjDeclStatementsWithSpec mode dOf pexp.decls with
      | .error (.declined r) =>
        IO.eprintln s!"DECLINE: {r}"
        return 2
      | .error (.rejected r) =>
        IO.eprintln s!"REJECT: {r}"
        return 1
      | .ok stmts =>
        if let .error r := checkProjStatementsBoundLimit stmts then
          IO.eprintln s!"DECLINE: {r}"
          return 2
        let axLookup : Lean.Name → Option VLevel ← match mmbPath? with
          | none => pure (fun _ => none)
          | some mp =>
            match ← extractProjAxiomLevelsFromMMB mode mp pexp.decls with
            | .error err =>
              IO.eprintln s!"REJECT: {err}"
              return 1
            | .ok lvls =>
              pure (fun nm => (lvls.find? fun p => p.1 == nm).map Prod.snd)
        match renderProjDeclSpecFileWith mode projImportLine stmts axLookup with
        | .error err =>
          IO.eprintln s!"PRODUCER-ERROR: proj statement renderer failed: {err}"
          return 3
        | .ok text =>
          IO.FS.writeFile outputPath text
          let nThms := countPublicProjDeclTheorems stmts
          IO.println s!"ACCEPT: wrote {nThms} public MM0 statements ({stmts.length} declarations) to {outputPath}"
          return 0
  else
    match decodeBytes bytes with
    | .declined reason =>
      IO.eprintln s!"DECLINE: {reason}"
      return 2
    | .rejected reason =>
      IO.eprintln s!"REJECT: {reason}"
      return 1
    | .ok exp =>
      let blocks ← match admitInductBlocks5a exp.decls with
        | .error (.declined reason) =>
          IO.eprintln s!"DECLINE: {reason}"
          return 2
        | .error (.rejected reason) =>
          IO.eprintln s!"REJECT: {reason}"
          return 1
        | .ok bs => pure bs
      let vOf := blockMapOfList blocks
      match buildDeclStatementsWithBlocks vOf exp.decls with
      | .error (.declined reason) =>
        IO.eprintln s!"DECLINE: {reason}"
        return 2
      | .error (.rejected reason) =>
        IO.eprintln s!"REJECT: {reason}"
        return 1
      | .ok stmts =>
        if let .error reason := checkStatementsBoundLimit stmts then
          IO.eprintln s!"DECLINE: {reason}"
          return 2
        let axLookup : Lean.Name → Option VLevel ← match mmbPath? with
          | none => pure (fun _ => none)
          | some mp =>
            match ← extractAxiomLevelsFromMMB mp exp.decls with
            | .error err =>
              IO.eprintln s!"REJECT: {err}"
              return 1
            | .ok lvls =>
              pure (fun nm => (lvls.find? fun p => p.1 == nm).map Prod.snd)
        match renderDeclSpecFileWithLevels coreImportLine stmts axLookup with
        | .error err =>
          IO.eprintln s!"PRODUCER-ERROR: statement renderer failed: {err}"
          return 3
        | .ok text =>
          IO.FS.writeFile outputPath text
          let nThms := countPublicDeclTheorems stmts
          IO.println s!"ACCEPT: wrote {nThms} public MM0 statements ({stmts.length} declarations) to {outputPath}"
          return 0
