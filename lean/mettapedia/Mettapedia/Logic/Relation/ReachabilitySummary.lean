module

public import Mathlib.Logic.Relation

/-!
# Reusing a complete reachable summary

A graph observation consists of the labels reachable from its source.
At a vertex with a complete saved observation, a new walk may stop and
read the saved labels. This preserves the least solution even on cycles.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Logic.Relation.ReachabilitySummary

open _root_.Relation (ReflTransGen)

universe u v
variable {Vertex : Type u} {Label : Type v}

def reaches (edge : Vertex → Vertex → Prop) (labels : Vertex → Label → Prop)
    (source : Vertex) (label : Label) : Prop :=
  ∃ target, ReflTransGen edge source target ∧ labels target label

def stopped (edge : Vertex → Vertex → Prop) (cached : Vertex → Prop) :
    Vertex → Vertex → Prop :=
  fun first second => edge first second ∧ ¬ cached first

def withSummary (labels summary : Vertex → Label → Prop) (cached : Vertex → Prop) :
    Vertex → Label → Prop :=
  fun site label => (cached site ∧ summary site label) ∨ (¬ cached site ∧ labels site label)

/-- Cached vertices replace their outgoing edges with the previous complete
solution. The hypothesis only needs the summary at vertices actually used
as stopping points. -/
theorem reuse_exact (edge : Vertex → Vertex → Prop) (labels summary : Vertex → Label → Prop)
    (cached : Vertex → Prop)
    (exactSummary : ∀ site, cached site → ∀ label, summary site label ↔ reaches edge labels site label)
    (source : Vertex) (label : Label) :
    reaches (stopped edge cached) (withSummary labels summary cached) source label ↔
      reaches edge labels source label := by
  constructor
  · rintro ⟨site, path, read⟩
    have initialPath : ReflTransGen edge source site :=
      ReflTransGen.mono (fun _ _ one => one.1) source site path
    rcases read with saved | live
    · obtain ⟨target, suffix, found⟩ := (exactSummary site saved.1 label).mp saved.2
      exact ⟨target, initialPath.trans suffix, found⟩
    · exact ⟨site, initialPath, live.2⟩
  · rintro ⟨target, path, found⟩
    induction path using ReflTransGen.head_induction_on with
    | refl =>
      by_cases saved : cached target
      · exact ⟨target, .refl, Or.inl ⟨saved,
          (exactSummary target saved label).mpr ⟨target, .refl, found⟩⟩⟩
      · exact ⟨target, .refl, Or.inr ⟨saved, found⟩⟩
    | @head first second move tail ih =>
      by_cases saved : cached first
      · exact ⟨first, .refl, Or.inl ⟨saved,
          (exactSummary first saved label).mpr ⟨target, .head move tail, found⟩⟩⟩
      · obtain ⟨site, rest, read⟩ := ih
        exact ⟨site, .head ⟨move, saved⟩ rest, read⟩

theorem no_seed (edge : Vertex → Vertex → Prop) (labels : Vertex → Label → Prop)
    {label : Label} (absent : ∀ site, ¬ labels site label) (source : Vertex) :
    ¬ reaches edge labels source label := by
  rintro ⟨target, _, present⟩
  exact absent target present

namespace Controls

/-- On a cycle, an empty seed has the empty least observation. A saved
value that invents a label would give a different answer even at its root. -/
theorem a_cycle_does_not_justify_a_summary :
    let edge : Bool → Bool → Prop := fun a b => b = !a
    let labels : Bool → Unit → Prop := fun _ _ => False
    let cached : Bool → Prop := (· = false)
    let incorrect : Bool → Unit → Prop := fun _ _ => True
    ¬ reaches edge labels false () ∧
      reaches (stopped edge cached) (withSummary labels incorrect cached) false () := by
  intro edge labels cached incorrect
  exact ⟨no_seed edge labels (fun _ => id) false, ⟨false, .refl, Or.inl ⟨rfl, trivial⟩⟩⟩

end Controls
end Mettapedia.Logic.Relation.ReachabilitySummary
