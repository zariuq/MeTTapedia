module

public import Mettapedia.GSLT.LanguageDef.ModuleAlgebra.Authoring

/-! # Ordered Lean imports in a checked module catalogue

An envelope lists each distinct dependency once. A Lean import occurrence
also carries visibility and execution flags. Resolution must retain each
occurrence, including the two implicit imports of `Init`. -/

@[expose] public section

namespace Mettapedia.Languages.Lean.ModuleManifest

open Mettapedia.GSLT.LanguageDef.ModuleFormat

structure Occurrence where
  dependency : Dependency
  isExported : Bool
  isMeta : Bool
  importAll : Bool
  deriving Repr, DecidableEq

variable {limits : Limits}

/-- The registry admits at most one answer for a reference and its commitment. -/
theorem resolve_eq_some_iff (snapshot : Snapshot limits) (dep : Dependency)
    (entry : RegistryEntry limits) : resolve? snapshot dep = some entry ↔ Resolves snapshot dep entry := by
  constructor
  · exact resolve_sound snapshot dep entry
  · intro valid
    have available := (resolve_isSome_iff snapshot dep).2 ⟨entry, valid⟩
    cases found : resolve? snapshot dep with
    | none => simp [found] at available
    | some selected =>
      have resolved := resolve_sound snapshot dep selected found
      have same : selected = entry := List.inj_on_of_nodup_map snapshot.property.1 resolved.1 valid.1
        (resolved.2.1.trans valid.2.1.symm)
      rw [same]

abbrev Resolved (limits : Limits) := Occurrence × RegistryEntry limits

def attach? (snapshot : Snapshot limits) (edge : Occurrence) : Option (Resolved limits) :=
  (resolve? snapshot edge.dependency).map (fun entry => (edge, entry))

/-- The order of the returned list follows Lean's import header. -/
def resolveOccurrences? (snapshot : Snapshot limits) (edges : List Occurrence) :=
  edges.mapM (attach? snapshot)

def Matches (snapshot : Snapshot limits) (edge : Occurrence) (answer : Resolved limits) : Prop :=
  answer.1 = edge ∧ Resolves snapshot edge.dependency answer.2

theorem attach_iff (snapshot : Snapshot limits) (edge : Occurrence) (answer : Resolved limits) :
    attach? snapshot edge = some answer ↔ Matches snapshot edge answer := by
  rcases answer with ⟨label, entry⟩
  simp only [attach?, Option.map_eq_some_iff, Matches]
  constructor
  · rintro ⟨provider, found, pair⟩
    cases pair
    exact ⟨rfl, (resolve_eq_some_iff ..).1 found⟩
  · rintro ⟨rfl, valid⟩
    exact ⟨entry, (resolve_eq_some_iff ..).2 valid, rfl⟩

/-- Executable catalogue resolution agrees pointwise with independent
registry membership, with the same import order, multiplicities and flags. -/
theorem resolveOccurrences_iff (snapshot : Snapshot limits) (edges : List Occurrence)
    (answers : List (Resolved limits)) :
    resolveOccurrences? snapshot edges = some answers ↔ List.Forall₂ (Matches snapshot) edges answers := by
  rw [resolveOccurrences?, mapM_forall₂]
  exact ⟨fun h => h.imp (fun _ _ e => (attach_iff ..).1 e), fun h => h.imp (fun _ _ e => (attach_iff ..).2 e)⟩

/-- Reading a successful receipt recovers every header occurrence in order. -/
theorem header_of_resolution {snapshot : Snapshot limits} {edges : List Occurrence}
    {answers : List (Resolved limits)} (found : resolveOccurrences? snapshot edges = some answers) :
    answers.map Prod.fst = edges := by
  rw [resolveOccurrences_iff] at found
  induction found with
  | nil => rfl
  | cons head _ ih => simp only [List.map_cons, head.1, ih]

/-- Admission observes the set of dependency keys present in the header. -/
theorem resolveOccurrences_isSome_iff (snapshot : Snapshot limits) (edges : List Occurrence) :
    (resolveOccurrences? snapshot edges).isSome ↔
      ∀ dep ∈ edges.map Occurrence.dependency, ∃ entry, Resolves snapshot dep entry := by
  simp only [resolveOccurrences?, mapM_isSome_iff, attach?, Option.isSome_map,
    resolve_isSome_iff, List.forall_mem_map]

/-- The catalogue's dependency check and the occurrence resolver have the same
success condition when the envelope covers precisely the observed dependency keys. -/
theorem admission_agrees (snapshot : Snapshot limits) (envelope : Module limits)
    (edges : List Occurrence)
    (covers : ∀ dep, dep ∈ envelope.val.dependencies ↔ ∃ edge ∈ edges, edge.dependency = dep) :
    (resolveOccurrences? snapshot edges).isSome ↔ DependenciesAvailable snapshot envelope := by
  have keys (dep) : dep ∈ envelope.val.dependencies ↔ dep ∈ edges.map Occurrence.dependency :=
    (covers dep).trans List.mem_map.symm
  simp only [resolveOccurrences_isSome_iff, DependenciesAvailable, keys, Resolves]

/-- Record one registry dependency per distinct reference/commitment pair. Conflicting
commitments for one reference are rejected by the ordinary envelope validity check. -/
def withImports (raw : RawModule) (edges : List Occurrence) : RawModule :=
  {raw with dependencies := (edges.map Occurrence.dependency).eraseDups}

theorem resolve_imports_iff_envelope_available (snapshot : Snapshot limits) (raw : RawModule)
    (edges : List Occurrence) (valid : (withImports raw edges).Valid limits) :
    (resolveOccurrences? snapshot edges).isSome ↔
      DependenciesAvailable snapshot ⟨withImports raw edges, valid⟩ := by
  apply admission_agrees
  intro dep
  simp only [withImports, List.mem_eraseDups, List.mem_map]

/-- The direct public declaration view of an ordered resolution. Registry entries
supply declaration fragments; private import occurrences contribute the empty fragment. -/
def publicDeclarations {α : Type*} [DecidableEq α] (declarations : RegistryEntry limits → Finset α) :
    List (Resolved limits) → Finset α
  | [] => ∅
  | r :: rs => (if r.1.isExported then declarations r.2 else ∅) ∪ publicDeclarations declarations rs

theorem mem_publicDeclarations_iff {α : Type*} [DecidableEq α] (declarations : RegistryEntry limits → Finset α)
    (rs : List (Resolved limits)) (x : α) : x ∈ publicDeclarations declarations rs ↔
      ∃ r ∈ rs, r.1.isExported = true ∧ x ∈ declarations r.2 := by
  induction rs with
  | nil => simp [publicDeclarations]
  | cons r rs ih => cases visibility : r.1.isExported <;> simp [publicDeclarations, visibility, ih]

theorem publicDeclarations_eq_of_mem {α : Type*} [DecidableEq α]
    (declarations : RegistryEntry limits → Finset α) {left right : List (Resolved limits)}
    (same : ∀ r, r ∈ left ↔ r ∈ right) :
    publicDeclarations declarations left = publicDeclarations declarations right := by
  ext x
  simp only [mem_publicDeclarations_iff, same]

/-- Repeating an occurrence preserves the public declaration view. Its ordered
resolution still contains both occurrences by `resolveOccurrences_iff`. -/
theorem repeated_publicDeclarations {α : Type*} [DecidableEq α] (declarations : RegistryEntry limits → Finset α)
    (r : Resolved limits) (rs : List (Resolved limits)) :
    publicDeclarations declarations (r :: r :: rs) = publicDeclarations declarations (r :: rs) := by
  apply publicDeclarations_eq_of_mem
  simp

/-- Artifact origins and shared theorem origins use separate keys. The
shared list comes from comparison of the theorem interfaces in the artifacts. -/
def declarationOrigin (shared : List String) (provider : ModuleRef) (label : String) :
    (ModuleRef × String) ⊕ String :=
  if label ∈ shared then .inr label else .inl (provider, label)

theorem declarationOrigin_label (shared : List String) (provider : ModuleRef) (label : String) :
    Sum.elim Prod.snd id (declarationOrigin shared provider label) = label := by
  by_cases member : label ∈ shared <;> simp [declarationOrigin, member]

/-- The origin view identifies equal labels from different providers
exactly when that theorem label has a shared interface. -/
theorem declarationOrigin_eq_iff (shared : List String) (first second : ModuleRef) (label : String) :
    declarationOrigin shared first label = declarationOrigin shared second label ↔
      label ∈ shared ∨ first = second := by
  by_cases member : label ∈ shared <;> simp [declarationOrigin, member]

/-- The presentation algebra's assembly is exactly the direct public declaration view
of the resolved occurrences. The original ordered list is retained by the header. -/
theorem publicDeclarations_eq_unionFragments {Origin Label Body : Type}
    [DecidableEq Origin] [DecidableEq Label] [DecidableEq Body]
    (declarations : RegistryEntry limits → Mettapedia.GSLT.LanguageDef.ModuleAlgebra.Fragment
      (Origin := Origin) (Label := Label) (Body := Body)) (rs : List (Resolved limits)) :
    publicDeclarations declarations rs = Mettapedia.GSLT.LanguageDef.ModuleAlgebra.unionFragments
      (rs.map fun r => if r.1.isExported then declarations r.2 else ∅) := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simpa only [publicDeclarations, List.map_cons,
      Mettapedia.GSLT.LanguageDef.ModuleAlgebra.unionFragments, List.foldr_cons]
      using congrArg (fun tail => (if r.1.isExported then declarations r.2 else ∅) ∪ tail) ih

end Mettapedia.Languages.Lean.ModuleManifest
