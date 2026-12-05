module

public import Mettapedia.Languages.Lean.ModuleManifest.SourceCoverage
public import Mettapedia.Logic.Relation.OutgoingEdges

/-! # Dependency coverage after replacing one ordered import

Erase the selected occurrence to obtain the common graph. Every endpoint in
the edited closure is either reachable there already, or lies below the new
provider and the importer is reachable. Parallel occurrences remain distinct.
-/

@[expose] public section

namespace Mettapedia.Languages.Lean.ModuleManifest.ExportSupport

open _root_.Lean (Name)
open _root_.Relation (ReflTransGen)

abbrev ProviderAt := Name → Nat → Option Name

def providerAt (header : Headers) : ProviderAt :=
  fun source i => (header source)[i]?.map (·.module)

def replaceAt (providers : ProviderAt) (owner : Name) (position : Nat)
    (replacement : Option Name) : ProviderAt :=
  fun source i => if source = owner ∧ i = position then replacement else providers source i

private def Step (providers : ProviderAt) (a b : Name) : Prop :=
  ∃ i, providers a i = some b

private theorem walk_iff (providers : ProviderAt) (a b : Name) :
    (∃ indices : List Nat, indices.foldlM providers a = some b) ↔ ReflTransGen (Step providers) a b := by
  constructor
  · rintro ⟨indices, walk⟩
    induction indices generalizing a with
    | nil =>
      obtain rfl : a = b := Option.some.inj walk
      exact .refl
    | cons i rest ih =>
      cases first : providers a i with
      | none => simp [List.foldlM_cons, first] at walk
      | some mid =>
        have tail : rest.foldlM providers mid = some b := by simpa [List.foldlM_cons, first] using walk
        exact (ReflTransGen.single (r := Step providers) ⟨i, first⟩).trans (ih mid tail)
  · intro walk
    induction walk with
    | refl => exact ⟨[], rfl⟩
    | tail _ step ih =>
      obtain ⟨indices, prior⟩ := ih
      obtain ⟨i, found⟩ := step
      exact ⟨indices ++ [i], by simp [List.foldlM_append, prior, found]⟩

private theorem step_replace (providers : ProviderAt) (owner : Name) (position : Nat)
    (replacement : Option Name) :
    Step (replaceAt providers owner position replacement) =
      fun a b => Step (replaceAt providers owner position none) a b ∨
        a = owner ∧ replacement = some b := by
  funext a b
  apply propext
  constructor
  · rintro ⟨i, found⟩
    by_cases atSlot : a = owner ∧ i = position
    · exact Or.inr ⟨atSlot.1, by simpa [replaceAt, atSlot] using found⟩
    · exact Or.inl ⟨i, by simpa [replaceAt, atSlot] using found⟩
  · rintro (⟨i, found⟩ | ⟨rfl, found⟩)
    · by_cases atSlot : a = owner ∧ i = position
      · simp [replaceAt, atSlot] at found
      · exact ⟨i, by simpa [replaceAt, atSlot] using found⟩
    · exact ⟨position, by simpa [replaceAt] using found⟩

/-- This characterizes both deletion and replacement against the same
retained closure. It also applies when the proposed import creates a cycle. -/
theorem reachable_after_replace (header : Headers) (owner : Name) (position : Nat)
    (replacement : Option Name) (source target : Name) :
    let view := replaceAt (providerAt header) owner position
    let retained := fun a b : Name => ∃ indices : List Nat, indices.foldlM (view none) a = some b
    (∃ indices : List Nat, indices.foldlM (view replacement) source = some target) ↔
      retained source target ∨ retained source owner ∧ ∃ b, replacement = some b ∧ retained b target := by
  dsimp only
  simp only [walk_iff]
  rw [step_replace (providerAt header) owner position replacement]
  exact Logic.Relation.reachable_with_outgoing_iff _ _ _ _ _

/-- Redirecting the provider field in a real Lean header leaves all import
flags in place. The edited path visits exactly the providers in the model. -/
theorem redirect_header (header : Headers) (owner to : Name) (slot : Fin (header owner).size) :
    let edge := (header owner)[slot]
    let edited : Headers := fun a => if a = owner then
      (header owner).setIfInBounds slot {edge with module := to} else header a
    providerAt edited = replaceAt (providerAt header) owner slot (some to) := by
  dsimp only
  funext a i
  by_cases same : a = owner
  · subst a
    by_cases atSlot : i = slot.val
    · subst i
      simp [providerAt, replaceAt, slot.isLt]
    · simp [providerAt, replaceAt, atSlot, Ne.symm atSlot]
  · simp [providerAt, replaceAt, same]

/-- Erasing an array element renumbers the following slots. Forgetting the
path positions gives exactly the edges that survive masking that occurrence. -/
private theorem step_erase (header : Headers) (owner : Name) (slot : Fin (header owner).size) :
    let edited : Headers := fun a => if a = owner then (header owner).eraseIdx slot slot.isLt else header a
    Step (providerAt edited) = Step (replaceAt (providerAt header) owner slot none) := by
  let edited : Headers := fun a => if a = owner then (header owner).eraseIdx slot slot.isLt else header a
  change Step (providerAt edited) = _
  have atOwner (j : Nat) : providerAt edited owner j =
      if j < slot then providerAt header owner j else providerAt header owner (j + 1) := by
    simp only [providerAt, edited, ite_eq_left rfl, Array.getElem?_eraseIdx slot.isLt]
    split <;> rfl
  funext a b
  apply propext
  by_cases same : a = owner
  · subst a
    constructor
    · rintro ⟨j, found⟩
      rw [atOwner] at found
      by_cases before : j < slot.val
      · exact ⟨j, by simpa [replaceAt, Nat.ne_of_lt before, before] using found⟩
      · have different : j + 1 ≠ slot.val := by omega
        exact ⟨j+1, by simpa [replaceAt, different, before] using found⟩
    · rintro ⟨i, found⟩
      by_cases eq : i = slot.val
      · simp [replaceAt, eq] at found
      · by_cases before : i < slot.val
        · refine ⟨i, ?_⟩
          rw [atOwner, ite_eq_left before]
          simpa [replaceAt, eq] using found
        · have later : slot.val ≤ i-1 := by omega
          have step : i-1+1 = i := by omega
          refine ⟨i-1, ?_⟩
          rw [atOwner, ite_eq_right (Nat.not_lt_of_ge later), step]
          simpa [replaceAt, eq] using found
  · simp [Step, providerAt, edited, replaceAt, same]

/-- Dependency coverage under genuine array deletion agrees with masking
the old index, even though a surviving walk can have different positions. -/
theorem erase_header_reach (header : Headers) (owner : Name) (slot : Fin (header owner).size)
    (source target : Name) :
    let edited : Headers := fun a => if a = owner then (header owner).eraseIdx slot slot.isLt else header a
    (∃ indices, dependencyTarget edited source indices = some target) ↔
      ∃ indices : List Nat, indices.foldlM (replaceAt (providerAt header) owner slot none) source = some target := by
  change (∃ indices : List Nat, indices.foldlM (providerAt _) source = some target) ↔ _
  rw [walk_iff, walk_iff, step_erase header owner slot]

/-- Observing the installed provider restores the exact original path,
including its occurrence positions. -/
theorem installing_original_path (header : Headers) (owner : Name) (position : Nat)
    (source : Name) (indices : List Nat) :
    indices.foldlM (replaceAt (providerAt header) owner position (providerAt header owner position)) source =
      dependencyTarget header source indices := by
  have original : replaceAt (providerAt header) owner position (providerAt header owner position) =
      providerAt header := by
    funext a i
    by_cases atSlot : a = owner ∧ i = position
    · rcases atSlot with ⟨rfl, rfl⟩
      simp [replaceAt]
    · simp [replaceAt, atSlot]
  rw [original]
  rfl

end Mettapedia.Languages.Lean.ModuleManifest.ExportSupport
