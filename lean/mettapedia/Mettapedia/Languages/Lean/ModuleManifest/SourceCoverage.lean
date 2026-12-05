module

public import Mettapedia.Languages.Lean.ModuleManifest.PublicImportBasis

/-! # Source coverage by import paths

An inventory can use a root whose ordered entries name the sources to check.
Following an import for coverage needs only its provider. This observation
counts private and meta imports along with public ones.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.Lean.ModuleManifest.ExportSupport

open _root_.Lean (Name Import)

/-- View every import occurrence as an edge to its provider. -/
def dependencyHeaders (header : Headers) : Headers :=
  fun name => (header name).map fun edge => { edge with isExported := true }

def dependencyTarget (header : Headers) (source : Name) (positions : List Nat) : Option Name :=
  positions.foldlM (fun current i => (header current)[i]?.map (·.module)) source

theorem publicEdge_dependencyHeaders (header : Headers) (source : Name) (i : Nat) :
    publicEdge? (dependencyHeaders header) source i = (header source)[i]?.map (·.module) := by
  cases h : (header source)[i]? <;> simp [publicEdge?, dependencyHeaders, h, Option.filter]

theorem publicTarget_dependencyHeaders (header : Headers) (source : Name) (positions : List Nat) :
    publicTarget (dependencyHeaders header) allEnabled source positions =
      dependencyTarget header source positions := by
  rw [publicTarget_eq_foldlM]
  have step : publicEdge? (dependencyHeaders header) =
      fun s i => (header s)[i]?.map (·.module) := funext fun s => funext (publicEdge_dependencyHeaders header s)
  rw [step]
  rfl

theorem Descends.dependencyHeaders {header : Headers} {rank : Name → Nat} (desc : Descends header rank) :
    Descends (dependencyHeaders header) rank := by
  intro source i edge found
  change ((header source).map (fun e => { e with isExported := true }))[i]? = some edge at found
  rw [Array.getElem?_map] at found
  obtain ⟨original, lookup, rfl⟩ := Option.map_eq_some_iff.mp found
  exact desc source i original lookup

/-- Every target reachable under any first occurrence remains reachable under
a retained one exactly when each maximal provider keeps an occurrence. -/
theorem covers_sources_iff_keeps_maximal {header : Headers} {rank : Name → Nat}
    (desc : Descends header rank) (root : Name) (kept : Nat → Bool) :
    (∀ target i, (∃ tail, dependencyTarget header root (i :: tail) = some target) →
      ∃ j, kept j = true ∧ ∃ tail, dependencyTarget header root (j :: tail) = some target) ↔
      ∀ p, MaximalProvider (dependencyHeaders header) root p →
        ∃ j, kept j = true ∧ (header root)[j]?.map (·.module) = some p := by
  simpa only [PreservesReexports, reexport_after_omit_iff _ desc.dependencyHeaders, Supports,
    publicTarget_dependencyHeaders, publicEdge_dependencyHeaders, Bool.not_eq_false'] using
    preserves_iff_keeps_maximal desc.dependencyHeaders root (fun i => !kept i)

end Mettapedia.Languages.Lean.ModuleManifest.ExportSupport
