module

public import Mettapedia.GSLT.Memo.ReadFootprints
public import Mathlib.Data.List.Dedup
public import Mathlib.Data.List.Perm.Subperm

/-!
# Reusing a composed module after an edit

An import asks a name, possibly unsuccessfully. A successful answer
contains both the resolved identity and the text. Looking up the same
file by two names can share the content check, but each name can move
independently. A first unsuccessful lookup can also become a success.

The outer reader may choose the next import by examining an earlier
reply. The inner reader makes one resolution request and at most one
content request. The stored footprint belongs to the view in which the
result was computed, including results reused from a previous read.
Both views are consistent snapshots. Equality of contents is exact.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.BottomUp.ImportViews

open Mettapedia.GSLT.Memo
open Mettapedia.GSLT.Memo.ReadFootprints

structure View (P K T : Type) where
  resolve : P → Option K
  load : K → T

variable {P K T A : Type}

abbrev Location (P K : Type) := P ⊕ K
abbrev Reply (K T : Type) := Option K ⊕ T
abbrev Source (P K T A : Type) := Calls P (Option (K × T)) A

def View.observe (v : View P K T) : Location P K → Reply K T
  | .inl p => .inl (v.resolve p)
  | .inr k => .inr (v.load k)

def View.lookup (v : View P K T) (p : P) := (v.resolve p).map (fun k => (k,v.load k))

def fetch (p : P) : Calls (Location P K) (Reply K T) (Option (K × T)) :=
  .call (.inl p) fun
    | .inl (some k) => .call (.inr k) fun
      | .inr text => .pure (some (k,text))
      | .inl _ => .pure none
    | _ => .pure none

theorem fetch_result (v : View P K T) (p : P) : (fetch p).run v.observe = v.lookup p := by
  simp only [fetch,Calls.run,View.observe,View.lookup]
  cases v.resolve p <;> rfl

theorem fetch_trace (v : View P K T) (p : P) :
    (fetch p).trace v.observe = .inl p :: ((v.resolve p).toList.map Sum.inr) := by
  simp only [fetch,Calls.trace,View.observe]
  cases v.resolve p <;> rfl

def locations (v : View P K T) (ps : List P) :=
  ps.flatMap fun p => (fetch p).trace v.observe

theorem name_mem (v : View P K T) (ps : List P) (p : P) :
    Sum.inl p ∈ locations v ps ↔ p ∈ ps := by
  simp [locations,fetch_trace]

theorem file_mem (v : View P K T) (ps : List P) (k : K) :
    Sum.inr k ∈ locations v ps ↔ ∃ p ∈ ps, v.resolve p = some k := by
  simp [locations,fetch_trace,eq_comm]

def Same (old now : View P K T) (ps : List P) :=
  ∀ p ∈ ps, now.lookup p = old.lookup p

/-- Resolving again, including misses, and comparing texts once per
resolved identity is equivalent to checking each complete import reply. -/
theorem same_iff (old now : View P K T) (ps : List P) :
    Same old now ps ↔ ∀ i ∈ locations old ps, now.observe i = old.observe i := by
  constructor
  · intro h i m
    cases i with
    | inl p =>
      have hit := h p ((name_mem ..).mp m)
      unfold View.lookup at hit
      simp only [View.observe]
      cases a : now.resolve p <;> cases b : old.resolve p <;> simp [a,b] at hit ⊢
      exact hit.1
    | inr k =>
      obtain ⟨p,hp,atOld⟩ := (file_mem ..).mp m
      have hit := h p hp
      unfold View.lookup at hit
      rw [atOld] at hit
      cases a : now.resolve p with
      | none => simp [a] at hit
      | some j =>
        simp [a] at hit
        cases hit.1
        exact congrArg Sum.inr hit.2
  · intro same p hp
    rw [← fetch_result,← fetch_result]
    exact (fetch p).run_congr fun i hi => same i (List.mem_flatMap.mpr ⟨p,hp,hi⟩)

def footprint (source : Source P K T A) (v : View P K T) :=
  locations v (source.trace v.lookup)

/-- Nested composition preserves the dependency trace as well as the
compiled result. This permits replay from a validated intermediate view. -/
theorem reuse (source : Source P K T A) (old now : View P K T)
    (test : ∀ i ∈ footprint source old, now.observe i = old.observe i) :
    source.run now.lookup = source.run old.lookup ∧
    source.trace now.lookup = source.trace old.lookup ∧
    footprint source now = footprint source old := by
  have asNested (v : View P K T) : nestedReads source fetch v.observe = footprint source v := by
    simp [nestedReads,fetch_result,footprint,locations]
  have ok := nested_agrees source fetch old.observe now.observe (by rwa [asNested])
  rw [asNested,asNested] at ok
  simp only [fetch_result] at ok
  exact ⟨ok.1,trace_agrees source _ _ ((same_iff ..).mpr test),ok.2⟩

theorem two_edits (source : Source P K T A) (old mid now : View P K T)
    (first : ∀ i ∈ footprint source old, mid.observe i = old.observe i)
    (second : ∀ i ∈ footprint source mid, now.observe i = mid.observe i) :
    source.run now.lookup = source.run old.lookup ∧
      ∀ i ∈ footprint source old, now.observe i = old.observe i := by
  obtain ⟨a,_,same⟩ := reuse source old mid first
  exact ⟨(reuse source mid now second).1.trans a,
    fun i hi => (second i (same.symm ▸ hi)).trans (first i hi)⟩

end Mettapedia.GSLT.Compilation.BottomUp.ImportViews
