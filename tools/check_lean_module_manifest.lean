import Mettapedia.Languages.Lean.ModuleManifest
import Mettapedia.Languages.Lean.ModuleManifest.DeclarationOwnership
import Mettapedia.GSLT.LanguageDef.ModuleAlgebra.Authoring
import Lean

/-! Replay a compiled Lean interface packet through the module-format catalogue.
The producer verifies artifact content and source headers. This checker verifies
provider uniqueness, exact commitments, ordered imports and the public export catalogue. -/

open Lean
open Mettapedia.GSLT.LanguageDef.ModuleFormat
open Mettapedia.Languages.Lean.ModuleManifest

private instance : FromJson UInt8 where
  fromJson? value := do
    let n : Nat ← fromJson? value
    if n < 256 then return n.toUInt8 else throw "expected a byte"

private structure Edge where
  provider : String
  digest : List UInt8
  order : Nat
  isExported : Bool
  isMeta : Bool
  importAll : Bool
  deriving FromJson

private structure Decl where
  name : String
  kind : String
  signature : String
  visibility : String
  isMeta : Bool
  isExposed : Bool
  deriving FromJson

private structure Provider where
  name : String
  digest : List UInt8
  imports : List Edge
  declarations : List Decl
  deriving FromJson

private structure Packet where
  roots : List String
  providers : List Provider
  sharedTheorems : Option (List String) := none
  deriving FromJson

private def key (name : String) : String :=
  "L" ++ String.join (name.toList.map fun c => "_" ++ toString c.toNat)

private def occurrence (e : Edge) : Occurrence :=
  ⟨⟨.registry e.provider, e.digest⟩, e.isExported, e.isMeta, e.importAll⟩

private def headerValue (e : Edge) : Value :=
  .record [("provider", .string e.provider), ("digest", .bytes e.digest), ("order", .integer e.order),
    ("public", .boolean e.isExported), ("meta", .boolean e.isMeta), ("all", .boolean e.importAll)]

private def exportDecl (d : Decl) : Export :=
  ⟨key d.name, .record [("name", .string d.name), ("kind", .string d.kind),
    ("signature", .string d.signature), ("visibility", .string d.visibility),
    ("meta", .boolean d.isMeta), ("exposed", .boolean d.isExposed)]⟩

private def declaration (p : Provider) : RawModule :=
  withImports ⟨key p.name, [], ⟨"Header", .list (p.imports.map headerValue)⟩ :: p.declarations.map exportDecl⟩
    (p.imports.map occurrence)

private abbrev Fragment := Mettapedia.GSLT.LanguageDef.ModuleAlgebra.Fragment
  (Origin := (ModuleRef × String) ⊕ String) (Label := String) (Body := Value)

private def fragment (shared : List String) (entry : RegistryEntry upstreamLimits) : Fragment :=
  ((entry.declaration.val.exports.filter (fun ex => ex.name != "Header")).map fun ex =>
    ⟨declarationOrigin shared entry.reference ex.name, ex.name, ex.spec⟩).toFinset

private def checkSharing (packet : Packet) : Except String Unit := do
  let shared := packet.sharedTheorems.getD []
  unless shared.Nodup do throw "duplicate shared theorem names"
  for name in shared do
    let copies := packet.providers.filterMap fun provider =>
      provider.declarations.find? (fun decl => decl.name == name)
    let first :: second :: rest := copies
      | throw s!"shared theorem needs distinct providers: {name}"
    unless first.kind == "theorem" && (second :: rest).all (fun other =>
        (exportDecl other).spec == (exportDecl first).spec) do
      throw s!"conflicting shared theorem metadata: {name}"

private def check (packet : Packet) : Except String Nat := do
  if packet.roots.isEmpty || !packet.roots.Nodup then throw "expected distinct nonempty roots"
  let entries ← packet.providers.mapM fun p => do
    unless (p.imports.map (·.order)) == List.range p.imports.length do throw s!"unordered header in {p.name}"
    unless p.declarations.all (fun d => d.visibility == "public" || d.visibility == "protected") do
      throw s!"private export in {p.name}"
    let raw := declaration p
    let some m := decode? upstreamLimits (encodeRaw raw) | throw s!"invalid envelope for {p.name}"
    return (⟨.registry p.name, p.digest, m⟩ : RegistryEntry upstreamLimits)
  if valid : Snapshot.Valid upstreamLimits entries then
    checkSharing packet
    let snapshot : Snapshot upstreamLimits := ⟨entries, valid⟩
    let exportsOf := fragment ((packet.sharedTheorems.getD []).map key)
    let roots ← packet.roots.mapM fun n => do
      let some p := packet.providers.find? (fun p => p.name == n) | throw s!"unknown root {n}"
      let some own := resolve? snapshot ⟨.registry n, p.digest⟩ | throw s!"unavailable root {n}"
      let some imports := resolveOccurrences? snapshot (p.imports.map occurrence) | throw s!"unresolved import in {n}"
      let publicImports := publicDeclarations exportsOf imports
      return (own.declaration, exportsOf own ∪ publicImports)
    let modules := roots.map Prod.fst
    let some catalog := admitCatalog? upstreamLimits modules | throw "conflicting module names"
    let some checked := admitCheckedCatalog? snapshot catalog | throw "catalogue dependency unavailable"
    -- Read each qualified public export back through the admitted catalogue.
    for m in modules do
      for entry in m.val.exports do
        let some found := lookupExport? checked.val m.val.name entry.name | throw "missing export"
        unless found.spec == entry.spec do throw "export payload differs"
    let document := Mettapedia.GSLT.LanguageDef.Extension.DeclarationDocument.bundle
      (roots.map fun root => Mettapedia.GSLT.LanguageDef.Extension.DeclarationDocument.declaration root.2)
    unless (Mettapedia.GSLT.LanguageDef.ModuleAlgebra.elaborate document).isSome do
      throw "conflicting declaration origins or bodies"
    return modules.length
  else throw "conflicting providers, invalid reference, or invalid digest"

private def readPacket (file : String) : IO Packet := do
  let json ← IO.ofExcept (Json.parse (← IO.FS.readFile file))
  IO.ofExcept (fromJson? json)

private def ownership (packet : Packet) (declaration : String) : Json := Id.run do
  let claims := packet.providers.filterMap fun provider =>
    if provider.declarations.any (·.name == declaration) then
      some ({ provider := provider.name, commitment := provider.digest } : DeclarationOwnership.Owner)
    else none
  let ownerJson (owner : DeclarationOwnership.Owner) := Json.mkObj [
    ("provider", toJson owner.provider), ("commitment", toJson (owner.commitment.map UInt8.toNat))]
  let fields := match DeclarationOwnership.resolve claims with
    | .missing => [("status", toJson "missing")]
    | .owned owner => [("status", toJson "owned"), ("owner", ownerJson owner)]
    | .conflict first second =>
        [("status", toJson "conflict"), ("owners", toJson [ownerJson first, ownerJson second])]
  return Json.mkObj (("declaration", toJson declaration) :: fields)

def main : List String → IO Unit
  | [file] => do
    let packet ← readPacket file
    let roots ← IO.ofExcept (check packet)
    IO.println s!"Checked {roots} roots against {packet.providers.length} providers"
  | ["--owner", declaration, file] => do
    let packet ← readPacket file
    IO.println (ownership packet declaration).compress
  | _ => throw <| IO.userError "expected a Lean module manifest JSON file or --owner DECLARATION FILE"
