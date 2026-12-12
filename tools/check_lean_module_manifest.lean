import Mettapedia.Languages.Lean.ModuleManifest
import Mettapedia.Languages.Lean.ModuleManifest.ProfileOwnership
import Mettapedia.GSLT.LanguageDef.ModuleAlgebra.Authoring
import Lean
import Std.Data.HashMap.Lemmas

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
  deriving FromJson, DecidableEq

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
  moduleSystem : Option Bool := none
  deriving FromJson

private structure Packet where
  roots : List String
  providers : List Provider
  sharedTheorems : Option (List String) := none
  visibilityScope : Option String := none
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
  let header : Export := ⟨"Header", .list (p.imports.map headerValue)⟩
  let mode : List Export := p.moduleSystem.toList.map fun modular =>
    ⟨"ModuleSystem", .boolean modular⟩
  withImports ⟨key p.name, [], [header] ++ mode ++ p.declarations.map exportDecl⟩ (p.imports.map occurrence)

private abbrev ManifestEntry := Mettapedia.GSLT.LanguageDef.ModuleAlgebra.Entry
  ((ModuleRef × String) ⊕ String) String Value

private def declarations {limits : Limits} (shared : List String) (entry : RegistryEntry limits) :
    List ManifestEntry :=
  (entry.declaration.val.exports.filter (fun ex => ex.name != "Header" && ex.name != "ModuleSystem")).map
    fun ex => ⟨declarationOrigin shared entry.reference ex.name, ex.name, ex.spec⟩

/-- Lean artifact catalogues can contain more declarations than an upstream
portable module. Size their envelope to the observed collection, including
the header export, while retaining the same schema and identity checks. -/
private def packetLimits (packet : Packet) : Limits :=
  packet.providers.foldl (fun limits provider =>
    ⟨max limits.dependencies provider.imports.length,
      max limits.exports (provider.declarations.length + 1 + provider.moduleSystem.toList.length)⟩) upstreamLimits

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

private def indexBy {α κ : Type} [BEq κ] [Hashable κ] (keyOf : α → κ) (entries : List α) :
    Std.HashMap κ α :=
  entries.foldr (fun entry index => index.insert (keyOf entry) entry) ∅

/-- Insertion from the right preserves first-match lookup. -/
private theorem indexBy_lookup {α κ : Type} [BEq κ] [LawfulBEq κ] [Hashable κ]
    (keyOf : α → κ) (entries : List α) (query : κ) :
    (indexBy keyOf entries)[query]? = entries.find? (fun entry => keyOf entry == query) := by
  induction entries with
  | nil => simp [indexBy]
  | cons entry rest ih =>
    simp only [indexBy, List.foldr_cons, Std.HashMap.getElem?_insert, List.find?_cons] at ih ⊢
    rw [ih]
    cases keyOf entry == query <;> rfl

private theorem exports_lookup {limits : Limits} (catalog : Catalog limits) (owner name : String) :
    (indexBy (fun entry : QualifiedExport => (entry.owner, entry.name))
      (qualifiedExports catalog))[(owner, name)]? = lookupExport? catalog owner name := by
  rw [indexBy_lookup, lookupExport?]
  congr 1

private def visibleEntries {limits : Limits} (shared : List String)
    (root : RegistryEntry limits × List (Resolved limits)) : List ManifestEntry :=
  declarations shared root.1 ++ root.2.flatMap fun r =>
    if r.1.isExported then declarations shared r.2 else []

private theorem visibleEntries_toFinset {limits : Limits} (shared : List String)
    (root : RegistryEntry limits × List (Resolved limits)) :
    (visibleEntries shared root).toFinset = (declarations shared root.1).toFinset ∪
      publicDeclarations (fun provider => (declarations shared provider).toFinset) root.2 := by
  obtain ⟨provider, imports⟩ := root
  simp only [visibleEntries, List.toFinset_append]
  congr 1
  induction imports with
  | nil => rfl
  | cons r rs ih => cases visibility : r.1.isExported <;> simp [publicDeclarations, visibility, ih]

private theorem declarations_origin_label {limits : Limits} (shared : List String)
    (provider : RegistryEntry limits) (entry : ManifestEntry)
    (member : entry ∈ declarations shared provider) :
    Sum.elim Prod.snd id entry.origin = entry.label := by
  obtain ⟨ex, _, rfl⟩ := List.mem_map.mp member
  exact declarationOrigin_label shared provider.reference ex.name

private def agrees (entries : List ManifestEntry) : Bool :=
  let index := indexBy (·.label) entries
  entries.all fun entry => decide (index[entry.label]? = some entry)

/-- Every origin carries its label. One lookup per occurrence therefore detects
exactly the conflicts in the finite presentation. -/
private theorem agrees_iff_valid (entries : List ManifestEntry)
    (originLabel : ∀ entry ∈ entries, Sum.elim Prod.snd id entry.origin = entry.label) :
    agrees entries = true ↔ Mettapedia.GSLT.LanguageDef.ModuleAlgebra.Valid entries.toFinset := by
  simp only [agrees, List.all_eq_true, decide_eq_true_eq,
    Mettapedia.GSLT.LanguageDef.ModuleAlgebra.Valid, List.mem_toFinset]
  constructor
  · intro agrees first inFirst second inSecond overlap
    have same : first.label = second.label := overlap.elim
      (fun h => (originLabel first inFirst).symm.trans
        ((congrArg (Sum.elim Prod.snd id) h).trans (originLabel second inSecond))) id
    have firstFound := agrees first inFirst
    rw [same] at firstFound
    exact Option.some.inj (firstFound.symm.trans (agrees second inSecond))
  · intro valid entry member
    rw [indexBy_lookup]
    let sameLabel := fun other : ManifestEntry => other.label == entry.label
    change entries.find? sameLabel = some entry
    have found : (entries.find? sameLabel).isSome :=
      List.find?_isSome.mpr ⟨entry, member, by simp [sameLabel]⟩
    cases lookup : entries.find? sameLabel with
    | none => simp [lookup] at found
    | some other =>
      have detected : sameLabel other = true := List.find?_some lookup
      have same := beq_iff_eq.mp detected
      rw [valid other (List.mem_of_find?_eq_some lookup) entry member (.inr same)]

private theorem views_agree {limits : Limits} (shared : List String)
    (roots : List (RegistryEntry limits × List (Resolved limits))) :
    let fragments := roots.map fun root =>
      (declarations shared root.1).toFinset ∪
        publicDeclarations (fun provider => (declarations shared provider).toFinset) root.2
    agrees (roots.flatMap (visibleEntries shared)) = true ↔
      (Mettapedia.GSLT.LanguageDef.ModuleAlgebra.elaborate
        (.bundle (fragments.map .declaration))).isSome = true := by
  dsimp only
  have originLabel (entry : ManifestEntry) (member : entry ∈ roots.flatMap (visibleEntries shared)) :
      Sum.elim Prod.snd id entry.origin = entry.label := by
    obtain ⟨⟨own, imports⟩, _, present⟩ := List.mem_flatMap.mp member
    rcases List.mem_append.mp present with owned | imported
    · exact declarations_origin_label shared own entry owned
    · obtain ⟨r, _, present⟩ := List.mem_flatMap.mp imported
      by_cases visible : r.1.isExported
      · exact declarations_origin_label shared r.2 entry (by simpa [visible] using present)
      · simp [visible] at present
  rw [agrees_iff_valid _ originLabel]
  clear originLabel
  have union : (roots.flatMap (visibleEntries shared)).toFinset =
      Mettapedia.GSLT.LanguageDef.ModuleAlgebra.unionFragments (roots.map fun root =>
        (declarations shared root.1).toFinset ∪
          publicDeclarations (fun provider => (declarations shared provider).toFinset) root.2) := by
    induction roots with
    | nil => rfl
    | cons root tail ih =>
      simp only [List.flatMap_cons, List.toFinset_append, visibleEntries_toFinset, List.map_cons]
      rw [ih]
      rfl
  rw [union]
  rw [Mettapedia.GSLT.LanguageDef.ModuleAlgebra.elaborate,
    Mettapedia.GSLT.LanguageDef.Extension.DeclarationDocument.values_bundle_map]
  simp [Mettapedia.GSLT.LanguageDef.ModuleAlgebra.check]

private theorem root_views_agree {limits : Limits} (shared : List String)
    (roots : List (RegistryEntry limits × List (Resolved limits))) :
    (roots.all (fun root => agrees (visibleEntries shared root))) = true ↔
      ∀ root ∈ roots,
        (Mettapedia.GSLT.LanguageDef.ModuleAlgebra.elaborate (.bundle [.declaration
          ((declarations shared root.1).toFinset ∪
            publicDeclarations (fun provider => (declarations shared provider).toFinset) root.2)])).isSome = true := by
  simp only [List.all_eq_true]
  constructor
  · intro observed root present
    have accepted := (views_agree shared [root]).mp (by simpa using observed root present)
    simpa using accepted
  · intro elaborated root present
    have accepted := (views_agree shared [root]).mpr (by simpa using elaborated root present)
    simpa using accepted

private def check (packet : Packet) : Except String Nat := do
  if packet.roots.isEmpty || !packet.roots.Nodup then throw "expected distinct nonempty roots"
  let perRoot ← match packet.visibilityScope with
    | none | some "joint" => pure false
    | some "per-root" => pure true
    | some scope => throw s!"unknown visibility scope: {scope}"
  let limits := packetLimits packet
  let providers := indexBy Provider.name packet.providers
  let entries ← packet.providers.mapM fun p => do
    unless (p.imports.map (·.order)) == List.range p.imports.length do throw s!"unordered header in {p.name}"
    unless p.declarations.all (fun d => d.visibility == "public" || d.visibility == "protected") do
      throw s!"private export in {p.name}"
    let raw := declaration p
    let some m := decode? limits (encodeRaw raw) | throw s!"invalid envelope for {p.name}"
    return (⟨.registry p.name, p.digest, m⟩ : RegistryEntry limits)
  if valid : Snapshot.Valid limits entries then
    for p in packet.providers do
      for e in p.imports do
        if let some target := providers[e.provider]? then
          if p.moduleSystem == some true && target.moduleSystem == some false then
            throw s!"modular provider {p.name} imports legacy provider {e.provider}"
          unless e.digest == target.digest do throw s!"unresolved import in {p.name}"
    checkSharing packet
    let snapshot : Snapshot limits := ⟨entries, valid⟩
    let shared := (packet.sharedTheorems.getD []).map key
    let roots ← packet.roots.mapM fun n => do
      let some p := providers[n]? | throw s!"unknown root {n}"
      let some own := resolve? snapshot ⟨.registry n, p.digest⟩ | throw s!"unavailable root {n}"
      let some imports := resolveOccurrences? snapshot (p.imports.map occurrence) | throw s!"unresolved import in {n}"
      return (own, imports)
    let modules := roots.map fun root => root.1.declaration
    let some catalog := admitCatalog? limits modules | throw "conflicting module names"
    let some checked := admitCheckedCatalog? snapshot catalog | throw "catalogue dependency unavailable"
    -- Read each qualified public export back through the admitted catalogue.
    let exports := indexBy (fun entry : QualifiedExport => (entry.owner, entry.name))
      (qualifiedExports checked.val)
    for m in modules do
      for entry in m.val.exports do
        let some found := exports[(m.val.name, entry.name)]? | throw "missing export"
        unless found.spec == entry.spec do throw "export payload differs"
    if perRoot then
      -- A discovery index includes roots that need not compose into one view.
      -- Each declared root still has to admit its own public presentation.
      for (name, root) in packet.roots.zip roots do
        unless agrees (visibleEntries shared root) do
          throw s!"conflicting declaration origins or bodies in root {name}"
    else
      unless agrees (roots.flatMap (visibleEntries shared)) do
        throw "conflicting declaration origins or bodies"
    return modules.length
  else throw "conflicting providers, invalid reference, or invalid digest"

private def readPacket (file : String) : IO Packet := do
  let json ← IO.ofExcept (Json.parse (← IO.FS.readFile file))
  IO.ofExcept (fromJson? json)

private def ownershipClaims (packet : Packet) (declaration : String) : List DeclarationOwnership.Owner :=
  packet.providers.filterMap fun provider =>
    if provider.declarations.any (·.name == declaration) then
      some ⟨provider.name, provider.digest⟩
    else none

private def ownershipFields (resolution : DeclarationOwnership.Resolution) : List (String × Json) :=
  let ownerJson (owner : DeclarationOwnership.Owner) := Json.mkObj [
    ("provider", toJson owner.provider), ("commitment", toJson (owner.commitment.map UInt8.toNat))]
  match resolution with
  | .missing => [("status", toJson "missing")]
  | .owned owner => [("status", toJson "owned"), ("owner", ownerJson owner)]
  | .conflict first second =>
      [("status", toJson "conflict"), ("owners", toJson [ownerJson first, ownerJson second])]

private def ownership (packet : Packet) (declaration : String) : Json :=
  Json.mkObj (("declaration", toJson declaration) ::
    ownershipFields (DeclarationOwnership.resolve (ownershipClaims packet declaration)))

private def viewProviders (packet : Packet) (root : Provider) : Option (List Provider) := do
  let reexports ← (root.imports.filter (·.isExported)).mapM fun edge =>
    packet.providers.find? fun provider => provider.name == edge.provider && provider.digest == edge.digest
  return root :: reexports

private theorem related_member {α β : Type} {R : α → β → Prop} {xs : List α} {ys : List β}
    (matched : List.Forall₂ R xs ys) (y : β) (member : y ∈ ys) : ∃ x ∈ xs, R x y := by
  induction matched with
  | nil => simp at member
  | @cons x first rest remaining h _ ih =>
    rcases List.mem_cons.mp member with rfl | later
    · exact ⟨x, by simp, h⟩
    · obtain ⟨item, inside, related⟩ := ih later
      exact ⟨item, by simp [inside], related⟩

private theorem mem_viewProviders {packet : Packet} {root provider : Provider}
    {view : List Provider} (found : viewProviders packet root = some view) (member : provider ∈ view) :
    provider = root ∨ ∃ e ∈ root.imports,
      e.isExported = true ∧ provider.name = e.provider ∧ provider.digest = e.digest := by
  unfold viewProviders at found
  cases imported : (root.imports.filter (·.isExported)).mapM (fun edge =>
      packet.providers.find? fun provider => provider.name == edge.provider && provider.digest == edge.digest) with
  | none => simp [imported] at found
  | some reexports =>
    rw [imported] at found
    change some (root :: reexports) = some view at found
    have same := Option.some.inj found
    clear found
    symm at same
    subst view
    rcases List.mem_cons.mp member with rfl | inReexports
    · exact .inl rfl
    · have resolved := (mapM_forall₂ (fun (edge : Edge) => packet.providers.find? fun provider =>
        provider.name == edge.provider && provider.digest == edge.digest) _ _).mp imported
      obtain ⟨edge, crossed, matched⟩ := related_member resolved provider inReexports
      have identities := List.find?_some matched
      have ⟨sameName, sameDigest⟩ := Bool.and_eq_true_iff.mp identities
      exact .inr ⟨edge, (List.mem_filter.mp crossed).1, (List.mem_filter.mp crossed).2,
        beq_iff_eq.mp sameName, beq_iff_eq.mp sameDigest⟩

private def ownershipInView (packet : Packet) (root declaration : String) : Json :=
  let fields := Id.run do
    unless packet.roots.contains root do return [("status", toJson "root_unavailable")]
    let some provider := packet.providers.find? (·.name == root)
      | return [("status", toJson "view_incomplete")]
    let some providers := viewProviders packet provider
      | return [("status", toJson "view_incomplete")]
    return ownershipFields (DeclarationOwnership.resolve
      (ownershipClaims { packet with providers } declaration))
  Json.mkObj ([("root", toJson root), ("declaration", toJson declaration),
    ("coverage", toJson "root_and_direct_public_occurrences")] ++ fields)

/-- A witness records exact ordinary public occurrences, with the selected
provider present at each step. A missing provider is an incomplete packet,
not evidence that a declaration is invisible. -/
private inductive OrdinaryPublicPath (packet : Packet) : Provider → List Edge → Provider → Prop
  | nil (p) : OrdinaryPublicPath packet p [] p
  | cons {p next last : Provider} {edge : Edge} {tail : List Edge}
      (chosen : p.imports[edge.order]? = some edge)
      (exported : edge.isExported = true) (ordinary : edge.isMeta = false)
      (provided : next ∈ packet.providers)
      (reference : next.name = edge.provider ∧ next.digest = edge.digest)
      (rest : OrdinaryPublicPath packet next tail last) :
      OrdinaryPublicPath packet p (edge :: tail) last

private def followOrdinaryPath (packet : Packet) (p : Provider) :
    (edges : List Edge) → Option {last // OrdinaryPublicPath packet p edges last}
  | [] => some ⟨p, .nil p⟩
  | edge :: tail => do
    if chosen : p.imports[edge.order]? = some edge then
      if ordinary : edge.isExported = true ∧ edge.isMeta = false then
        let references (n : Provider) := n.name == edge.provider && n.digest == edge.digest
        match found : packet.providers.find? references with
        | none => none
        | some next =>
          have identity : references next := List.find?_some (p := references) found
          let ⟨sameName, sameDigest⟩ := Bool.and_eq_true_iff.mp identity
          let ⟨last, path⟩ ← followOrdinaryPath packet next tail
          return ⟨last, .cons chosen ordinary.1 ordinary.2
            (List.mem_of_find?_eq_some found) ⟨beq_iff_eq.mp sameName, beq_iff_eq.mp sameDigest⟩ path⟩
      else none
    else none

private structure OrdinaryPathWitness where
  root : String
  rootDigest : List UInt8
  edges : List Edge
  declaration : String
  deriving FromJson

private def checkedOrdinaryWitness (packet : Packet) (w : OrdinaryPathWitness) : Except String Json := do
  unless packet.roots.contains w.root do throw s!"unknown path root {w.root}"
  let some root := packet.providers.find? (·.name == w.root) | throw s!"unavailable path root {w.root}"
  unless root.digest == w.rootDigest do throw s!"path root commitment differs for {w.root}"
  let some endpoint := followOrdinaryPath packet root w.edges
    | throw s!"unavailable ordinary public path from {w.root} for {w.declaration}"
  unless endpoint.val.declarations.any (fun d => d.name == w.declaration && !d.isMeta) do
    throw s!"no matching ordinary public declaration at {endpoint.val.name}"
  return Json.mkObj [("root", toJson w.root), ("declaration", toJson w.declaration),
    ("provider", toJson endpoint.val.name), ("commitment", toJson (endpoint.val.digest.map UInt8.toNat)),
    ("length", toJson w.edges.length), ("coverage", toJson "recorded_ordinary_public_path")]

/-- Path replay needs the selected root views and every named path provider.
Keep all matching rows so that a duplicate provider in that scope still
fails catalogue admission. This does not revalidate unrelated root views. -/
private def pathSlice (packet : Packet) (claims : List OrdinaryPathWitness) : Packet :=
  let roots := packet.roots.filter fun root => claims.any (·.root == root)
  let direct := packet.providers.flatMap fun p =>
    if roots.contains p.name then p.imports.map (·.provider) else []
  let names := (roots ++ direct ++ claims.flatMap (·.edges.map (·.provider))).foldl
    (fun (out : Std.HashSet String) n => out.insert n) ∅
  let providers := packet.providers.filter (fun p => names.contains p.name)
  let shared := (packet.sharedTheorems.getD []).filter fun name =>
    (providers.filter (fun p => p.declarations.any (·.name == name))).length ≥ 2
  { packet with roots, providers, sharedTheorems := some shared }

private theorem ordinaryPath_from_slice {packet : Packet} {claims : List OrdinaryPathWitness}
    {root last : Provider} {edges : List Edge}
    (path : OrdinaryPublicPath (pathSlice packet claims) root edges last) :
    OrdinaryPublicPath packet root edges last := by
  induction path with
  | nil p => exact .nil p
  | cons chosen exported ordinary provided reference _ ih =>
    simp only [pathSlice, List.mem_filter] at provided
    exact .cons chosen exported ordinary provided.1 reference ih

private def readCheckedProfiles : List String → IO (List (String × Packet))
  | [] => pure []
  | profile :: file :: rest => do
    let packet ← readPacket file
    let _ ← IO.ofExcept (check packet)
    return (profile, packet) :: (← readCheckedProfiles rest)
  | [_] => throw <| IO.userError "expected a catalogue file after each profile identity"

private def ownershipInProfile (packets : List (String × Packet)) (profile declaration : String) : Json :=
  let claims := packets.flatMap fun (identity, packet) =>
    (ownershipClaims packet declaration).map fun owner =>
      ({ profile := identity, owner := owner } : DeclarationOwnership.ProfiledClaim String)
  let fields := if packets.any (fun entry => entry.1 == profile) then
    ownershipFields (DeclarationOwnership.resolveAt profile claims)
  else [("status", toJson "profile_unavailable")]
  Json.mkObj ([("profile", toJson profile), ("declaration", toJson declaration),
    ("coverage", toJson "catalogue_providers")] ++ fields)

def main : List String → IO Unit
  | [file] => do
    let packet ← readPacket file
    let roots ← IO.ofExcept (check packet)
    let view := if packet.visibilityScope == some "per-root" then " in separate public views" else ""
    IO.println s!"Checked {roots} roots against {packet.providers.length} providers{view}"
  | ["--owner", declaration, file] => do
    let packet ← readPacket file
    IO.println (ownership packet declaration).compress
  | ["--owner-in-view", root, declaration, file] => do
    let packet ← readPacket file
    IO.println (ownershipInView packet root declaration).compress
  | ["--check-ordinary-paths", witnessFile, file] => do
    let packet ← readPacket file
    let claims : List OrdinaryPathWitness ← IO.ofExcept
      (Json.parse (← IO.FS.readFile witnessFile) >>= fromJson?)
    if claims.isEmpty then throw (IO.userError "expected nonempty path witnesses")
    let slice := pathSlice packet claims
    let _ ← IO.ofExcept (check slice)
    let results ← IO.ofExcept (claims.mapM (checkedOrdinaryWitness slice))
    IO.println (Json.arr results.toArray).compress
  | "--owner-in-profile" :: profile :: declaration :: first :: file :: rest => do
    let packets ← readCheckedProfiles (first :: file :: rest)
    IO.println (ownershipInProfile packets profile declaration).compress
  | _ => throw <| IO.userError
    "expected FILE, --owner DECLARATION FILE, --owner-in-view ROOT DECLARATION FILE, --check-ordinary-paths WITNESSES FILE, or --owner-in-profile PROFILE DECLARATION PROFILE FILE ..."
