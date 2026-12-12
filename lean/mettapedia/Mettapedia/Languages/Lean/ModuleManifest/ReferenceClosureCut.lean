module

public import Mathlib.Logic.Relation

/-!
# Locality of reference-closure observations

The graph can change outgoing references and per-declaration observations
at edited declarations. The reverse closure of those declarations in the
new graph contains every root whose observation might have changed. This
also covers deleted edges. The prefix to the first edited declaration uses
only edges that agree in both graphs.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.Lean.ModuleManifest.ReferenceClosureCut

open Relation (ReflTransGen)

universe u

variable {Decl : Type u} {before after : Decl → Decl → Prop} {root : Decl}

/-- Agreement on every outgoing edge at new-reachable declarations suffices
to transfer reachability in both directions. -/
theorem reachable_iff (agree : ∀ src, ReflTransGen after root src →
    ∀ dst, before src dst ↔ after src dst) (target : Decl) :
    ReflTransGen before root target ↔ ReflTransGen after root target := by
  refine ⟨?_, ?_⟩
  · intro path
    induction path with
    | refl => exact .refl
    | tail _ edge front => exact front.tail ((agree _ front _).mp edge)
  · intro path
    induction path with
    | refl => exact .refl
    | tail front edge earlier => exact earlier.tail ((agree _ front _).mpr edge)

/-- Reading a predicate anywhere in the reference cone factors through the
unmodified part of the graph whenever the cone misses the edited vertices. -/
theorem observed_iff {edited oldMark newMark : Decl → Prop}
    (unaffected : ∀ src, ReflTransGen after root src → ¬ edited src)
    (edges : ∀ src, ¬ edited src → ∀ dst, before src dst ↔ after src dst)
    (marks : ∀ src, ¬ edited src → (oldMark src ↔ newMark src)) :
    (∃ dst, ReflTransGen before root dst ∧ oldMark dst) ↔
      (∃ dst, ReflTransGen after root dst ∧ newMark dst) := by
  have paths := reachable_iff (fun src access => edges src (unaffected src access))
  constructor
  · rintro ⟨dst, path, mark⟩
    have access := (paths dst).mp path
    exact ⟨dst, access, (marks dst (unaffected dst access)).mp mark⟩
  · rintro ⟨dst, access, mark⟩
    exact ⟨dst, (paths dst).mpr access, (marks dst (unaffected dst access)).mpr mark⟩

namespace Controls

private def empty (_ _ : Bool) : Prop := False
private def edge (src dst : Bool) : Prop := src = true ∧ dst = false

example : (∃ x, ReflTransGen empty false x ∧ x = false) ↔
    (∃ x, ReflTransGen edge false x ∧ x = false) := by
  apply observed_iff (edited := (· = true))
  · intro src access
    rw [Relation.reflTransGen_iff_eq (by simp [edge])] at access
    simp [access]
  · intro src closed dst
    simp [empty, edge, closed]
  · intro _ _
    rfl

example : ¬ (∃ x, ReflTransGen empty true x ∧ x = false) := by
  rintro ⟨x, access, rfl⟩
  have noEdge : ∀ x, ¬ empty true x := fun _ h => h
  simp [Relation.reflTransGen_iff_eq noEdge] at access

example : ∃ x, ReflTransGen edge true x ∧ x = false :=
  ⟨false, .single ⟨rfl, rfl⟩, rfl⟩

end Controls
end Mettapedia.Languages.Lean.ModuleManifest.ReferenceClosureCut
