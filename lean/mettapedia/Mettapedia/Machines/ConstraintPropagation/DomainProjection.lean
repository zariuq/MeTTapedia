module

public import Mettapedia.Machines.ConstraintPropagation

/-!
# The strongest lossless narrowing of separate answer domains

A question may have its own answer type. Its menu records just the possible
values at that question. A law can correlate many answers. Projecting the
law back onto the menus preserves exactly its solutions, even under future
strengthenings of the law. The law itself is still needed.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Machines.ConstraintPropagation.DomainProjection

variable {Q : Type*} {V : Q → Type*}

abbrev Menus (V : Q → Type*) := ∀ i, Finset (V i)
abbrev Law (V : Q → Type*) := Set (∀ i, V i)

def solutions (law : Law V) (D : Menus V) : Law V :=
  {w | w ∈ law ∧ ∀ i, w i ∈ D i}

noncomputable def project (law : Law V) (D : Menus V) : Menus V := by
  classical
  exact fun i => (D i).filter fun v => ∃ w ∈ solutions law D, w i = v

variable {law : Law V} {D E : Menus V} {i : Q} {v : V i}

theorem mem_project :
    v ∈ project law D i ↔ ∃ w ∈ solutions law D, w i = v := by
  classical
  rw [project, Finset.mem_filter]
  exact ⟨And.right, fun h => ⟨by
    obtain ⟨w, hw, rfl⟩ := h
    exact hw.2 i, h⟩⟩

theorem shrinking (law : Law V) (D : Menus V) : project law D ≤ D := by
  intro i v hv
  obtain ⟨w, hw, rfl⟩ := mem_project.mp hv
  exact hw.2 i

theorem monotone (law : Law V) : Monotone (project law) := by
  intro D E le i v hv
  obtain ⟨w, hw, eq⟩ := mem_project.mp hv
  exact mem_project.mpr ⟨w, ⟨hw.1, fun q => le q (hw.2 q)⟩, eq⟩

/-- No narrower family of separate menus can retain all solutions.
This characterizes the projection by the information it preserves. -/
theorem least :
    project law D ≤ E ↔ solutions law D ⊆ solutions law E := by
  constructor
  · intro le w hw
    exact ⟨hw.1, fun q => le q (mem_project.mpr ⟨w, hw, rfl⟩)⟩
  · intro keep q a ha
    obtain ⟨w, hw, rfl⟩ := mem_project.mp ha
    exact (keep hw).2 q

/-- A later law may correlate the questions still further. -/
theorem strengthen {future : Law V} (h : future ⊆ law) (D : Menus V) :
    solutions future (project law D) = solutions future D := by
  apply Set.Subset.antisymm
  · intro w hw
    exact ⟨hw.1, fun q => shrinking law D q (hw.2 q)⟩
  · intro w hw
    exact ⟨hw.1, fun q => mem_project.mpr ⟨w, ⟨h hw.1, hw.2⟩, rfl⟩⟩

theorem idempotent (law : Law V) (D : Menus V) :
    project law (project law D) = project law D := by
  funext q
  exact Finset.ext fun v => by
    rw [mem_project, strengthen (Set.Subset.refl law), mem_project]

/-- More information means fewer remaining options. -/
noncomputable def propagator (law : Law V) : Propagator (Menus V)ᵒᵈ where
  apply D := OrderDual.toDual (project law D.ofDual)
  monotone_apply := fun _ _ h => monotone law h
  le_apply D := shrinking law D.ofDual

/-- Any finite schedule preserves joint solutions, even before quiescence. -/
theorem schedule {I : Type*} (laws : I → Law V) {joint : Law V}
    (h : ∀ i, joint ⊆ laws i) (visits : List I) (D : Menus V) :
    solutions joint (run (fun i => propagator (laws i)) visits
      (OrderDual.toDual D)).ofDual = solutions joint D := by
  induction visits generalizing D with
  | nil => rfl
  | cons i visits ih =>
    rw [run]
    exact (ih (project (laws i) D)).trans (strengthen (h i) D)

namespace Controls

def both : Menus (fun _ : Bool => Bool) := fun _ => Finset.univ
def link (equal : Bool) : Law (fun _ : Bool => Bool) :=
  {w | (w false == w true) = equal}

/-- Two incompatible constraints each leave every individual choice open. -/
theorem fixed_without_world :
    (∀ e, project (link e) both = both) ∧ solutions (link true ∩ link false) both = ∅ := by
  constructor
  · intro e
    apply le_antisymm (shrinking _ _)
    intro q a _
    apply mem_project.mpr
    refine ⟨fun i => if e || i == q then a else !a, ⟨?_, ?_⟩, by simp⟩
    · cases e <;> cases a <;> cases q <;> rfl
    · intro i
      exact Finset.mem_univ _
  · apply Set.eq_empty_of_forall_notMem
    intro w hw
    have eq : (w false == w true) = true := hw.1.1
    have ne : (w false == w true) = false := hw.1.2
    cases eq.symm.trans ne

end Controls
end Mettapedia.Machines.ConstraintPropagation.DomainProjection
