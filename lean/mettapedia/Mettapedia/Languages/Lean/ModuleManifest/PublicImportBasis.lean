module

public import Mettapedia.Languages.Lean.ModuleManifest.ExportSupport
public import Mettapedia.Logic.Relation.ReachabilityCover

/-! # Minimum public import occurrences

Preserving every re-export includes preserving the direct providers themselves.
In a ranked import graph this forces one occurrence of each maximal direct
provider, and those occurrences suffice for all public descendants.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.Lean.ModuleManifest.ExportSupport

open _root_.Lean (Name)

/-- A maximal direct provider can only be re-exported through occurrences of its own name. -/
def MaximalProvider (header : Headers) (root provider : Name) : Prop :=
  (∃ i, publicEdge? header root i = some provider) ∧
    ∀ i, Supports header root provider i → publicEdge? header root i = some provider

/-- Check maximality against all the recorded first positions of a direct provider. -/
def onlyOwnOccurrences (direct : Nat → Option Name) (provider : Name) (positions : List Nat) : Bool :=
  positions.all fun i => direct i == some provider

theorem onlyOwnOccurrences_iff {header : Headers} {root provider : Name} {positions : List Nat}
    (direct : ∃ i, publicEdge? header root i = some provider)
    (exactPositions : ∀ i, i ∈ positions ↔ Supports header root provider i) :
    onlyOwnOccurrences (publicEdge? header root) provider positions = true ↔
      MaximalProvider header root provider := by
  simp only [onlyOwnOccurrences, List.all_eq_true, beq_iff_eq, MaximalProvider, exactPositions,
    direct, true_and]

private theorem append_path {header : Headers} {a b c : Name} {left right : List Nat}
    (first : publicTarget header allEnabled a left = some b)
    (last : publicTarget header allEnabled b right = some c) :
    publicTarget header allEnabled a (left ++ right) = some c := by
  simp only [publicTarget_eq_foldlM] at first last ⊢
  simpa only [List.foldlM_append, Option.bind_eq_bind, first, Option.bind_some] using last

private theorem split_support {header : Headers} {root target : Name} {i : Nat} :
    Supports header root target i ↔ ∃ p, publicEdge? header root i = some p ∧
      ∃ tail, publicTarget header allEnabled p tail = some target := by
  simp only [Supports, publicTarget_eq_foldlM, List.foldlM_cons, Option.bind_eq_bind]
  cases h : publicEdge? header root i <;> simp

private theorem edge_rank_lt {header : Headers} {rank : Name → Nat} (desc : Descends header rank)
    {a b : Name} {i : Nat} (h : publicEdge? header a i = some b) : rank b < rank a := by
  cases e : (header a)[i]? with
  | none => simp [publicEdge?, e] at h
  | some edge =>
    cases pub : edge.isExported <;> simp [publicEdge?, e, pub, Option.filter] at h
    exact h ▸ desc a i edge e

private theorem path_rank {header : Headers} {rank : Name → Nat} (desc : Descends header rank)
    {a b : Name} (path : List Nat) (arrives : publicTarget header allEnabled a path = some b) :
    a = b ∨ rank b < rank a := by
  induction path generalizing a with
  | nil => exact Or.inl (Option.some.inj arrives)
  | cons i tail ih =>
    rw [publicTarget_eq_foldlM, List.foldlM_cons, Option.bind_eq_bind] at arrives
    cases h : publicEdge? header a i with
    | none => simp [h] at arrives
    | some p =>
      have lower := edge_rank_lt desc h
      rcases ih (by simpa [h, publicTarget_eq_foldlM] using arrives : publicTarget header allEnabled p tail = some b) with eq | lt
      · exact Or.inr (eq ▸ lower)
      · exact Or.inr (Nat.lt_trans lt lower)

private theorem maximal_above {header : Headers} {rank : Name → Nat} (desc : Descends header rank)
    {root p : Name} (direct : ∃ i, publicEdge? header root i = some p) :
    ∃ m, MaximalProvider header root m ∧ ∃ path, publicTarget header allEnabled m path = some p := by
  classical
  by_cases maximal : MaximalProvider header root p
  · exact ⟨p, maximal, [], rfl⟩
  have other : ∃ i, Supports header root p i ∧ publicEdge? header root i ≠ some p := by
    apply Classical.byContradiction
    intro noOther
    exact maximal ⟨direct, fun i supports => Classical.byContradiction
      (fun ne => noOther ⟨i, supports, ne⟩)⟩
  obtain ⟨i, support, different⟩ := other
  obtain ⟨q, edge, tail, reaches⟩ := split_support.mp support
  have increases : rank p < rank q := (path_rank desc tail reaches).resolve_left
    (fun eq => different (eq ▸ edge))
  have below := edge_rank_lt desc edge
  obtain ⟨m, maximal, route, arrives⟩ := maximal_above desc (root := root) (p := q) ⟨i, edge⟩
  exact ⟨m, maximal, route ++ tail, append_path arrives reaches⟩
termination_by rank root - rank p
decreasing_by omega

/-- Every provider in the original public closure still has a public import path. -/
def PreservesReexports (header : Headers) (root : Name) (hidden : Nat → Bool) : Prop :=
  ∀ target i, Supports header root target i →
    ∃ j tail, publicTarget header (omitAt root hidden) root (j :: tail) = some target

/-- Keeping all public providers is equivalent to keeping one occurrence of every maximal
direct provider. Other direct imports may remain available locally. -/
theorem preserves_iff_keeps_maximal {header : Headers} {rank : Name → Nat} (desc : Descends header rank)
    (root : Name) (hidden : Nat → Bool) :
    PreservesReexports header root hidden ↔
    ∀ m, MaximalProvider header root m → ∃ j, hidden j = false ∧ publicEdge? header root j = some m := by
  constructor
  · intro preserves m maximal
    obtain ⟨i, edge⟩ := maximal.1
    obtain ⟨j, kept, support⟩ := (reexport_after_omit_iff header desc root m hidden).mp
      (preserves m i (split_support.mpr ⟨m, edge, [], rfl⟩))
    exact ⟨j, kept, maximal.2 j support⟩
  · intro keeps target i support
    obtain ⟨p, edge, tail, last⟩ := split_support.mp support
    obtain ⟨m, maximal, route, first⟩ := maximal_above desc ⟨i, edge⟩
    obtain ⟨j, kept, start⟩ := keeps m maximal
    exact (reexport_after_omit_iff header desc root target hidden).mpr
      ⟨j, kept, split_support.mpr ⟨m, start, route ++ tail,
        append_path first last⟩⟩

/-- Each distinct maximal provider outside the fixed public imports requires a
distinct additional position in every preserving edit. Take `fixed = []` for
the minimum over the whole header. -/
theorem maximal_length_le {header : Headers} {rank : Name → Nat} (desc : Descends header rank)
    (root : Name) (fixed extra : List Nat) (providers : List Name) (distinct : providers.Nodup)
    (maximal : ∀ p ∈ providers, MaximalProvider header root p)
    (uncovered : ∀ p ∈ providers, p ∉ fixed.filterMap (publicEdge? header root))
    (preserves : PreservesReexports header root (fun k => !(fixed ++ extra).contains k)) :
    providers.length ≤ extra.length := by
  apply Nat.le_trans (m := (extra.filterMap (publicEdge? header root)).length)
  · apply distinct.length_le_of_subset
    intro p member
    obtain ⟨i, live, edge⟩ := (preserves_iff_keeps_maximal desc root _).mp preserves p (maximal p member)
    have outside : i ∉ fixed := fun hi => uncovered p member (List.mem_filterMap.mpr ⟨i, hi, edge⟩)
    exact List.mem_filterMap.mpr ⟨i, by simpa [outside] using live, edge⟩
  · exact List.length_filterMap_le _ _

/-- Public paths determine which eligible repair sites can supply an import. -/
def PublicLink (header : Headers) (source target : Name) : Prop :=
  ∃ pos, publicEdge? header source pos = some target

open Mettapedia.Logic.Relation.ReachabilityCover (Covers MinimalSite)

/-- Selecting every lowest eligible site suffices to reach a selected site from
every eligible module along public links. Each lowest site is required. -/
theorem placement_iff_lowest_readers {header : Headers} {rank : Name → Nat}
    (desc : Descends header rank) {eligible selected : Name → Prop} :
    Covers (PublicLink header) eligible selected ↔
      ∀ site, MinimalSite (PublicLink header) eligible site → selected site := by
  apply Mettapedia.Logic.Relation.ReachabilityCover.covers_iff_selects_minimal
  apply Subrelation.wf (r := InvImage (· < ·) rank) _ (InvImage.wf rank Nat.lt_wfRel.wf)
  rintro source target ⟨_, link⟩
  exact edge_rank_lt desc link

end Mettapedia.Languages.Lean.ModuleManifest.ExportSupport
