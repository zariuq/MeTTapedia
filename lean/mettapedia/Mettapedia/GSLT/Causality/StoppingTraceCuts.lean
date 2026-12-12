module

public import Mettapedia.GSLT.Causality.StoppingTraces

/-!
# Selecting a stopping cut from a finite trace

A finished cut is a left factor of the current trace. A partial selector
is nonanticipating if the same cut is returned on every history having
that cut as a prefix. The selection is determined by its fixed points.
A set of prescribed stops has such a selector exactly when distinct stops
have disjoint continuation cylinders.

This is the finite-trace form of the consistency condition in S. Abbes,
“A Cut-Invariant Law of Large Numbers for Random Heaps”, Definition 4.1.
The predicate of admissible cuts may be mathematical; a computable
selector also requires an effective way of recognizing the prefixes.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Causality.StoppingTraces
open Core.InteractionEvent OccurrenceHistory Mazurkiewicz

universe u v w
variable {S : GSLT.{u}} {P : InteractionPresentation.{v,w} S}
variable {I : SiteIndependence P} {s : S.Term}

abbrev Prefix (I : SiteIndependence P) (s : S.Term) := Σ t : S.Term, TraceHom I s t

/-- The continuation cylinder, restricted here to finite observations. -/
def Cylinder (cut : Prefix I s) : Set (Prefix I s) :=
  {history | ∃ rest : TraceHom I cut.1 history.1, appendTrace cut.2 rest = history.2}

theorem in_own_cylinder (p : Prefix I s) : p ∈ Cylinder p := by
  obtain ⟨t,trace⟩ := p
  induction trace using Quotient.inductionOn with | _ path =>
    refine ⟨mkTrace (.refl t),?_⟩
    change appendTrace (mkTrace path) (mkTrace (.refl t)) = mkTrace path
    rw [appendTrace_mk,OccurrencePath.append_refl]

/-- For a finite trace that has not yet been certified, the selector can
return none. A finished answer carries the entire causal prefix. -/
def Nonanticipating (select : Prefix I s → Option (Prefix I s)) : Prop :=
  ∀ h p, select h = some p → h ∈ Cylinder p ∧ ∀ k ∈ Cylinder p, select k = some p

/-- Knowing a reported cut alone suffices to reproduce its answer. -/
theorem select_iff_fixed {select : Prefix I s → Option (Prefix I s)}
    (law : Nonanticipating select) (h p : Prefix I s) :
    select h = some p ↔ select p = some p ∧ h ∈ Cylinder p := by
  constructor
  · intro found
    have result := law h p found
    exact ⟨result.2 p (in_own_cylinder p), result.1⟩
  · rintro ⟨found,inCyl⟩
    exact (law p p found).2 h inCyl

/-- Two different prescribed cuts must never both be available on the
same finite history. Concurrency can allow incomparable cuts to overlap. -/
def Separate (stops : Set (Prefix I s)) : Prop :=
  ∀ a ∈ stops, ∀ b ∈ stops, ∀ history ∈ Cylinder a, history ∈ Cylinder b → a = b

/-- Disjointness of the continuation cylinders is necessary and sufficient
for the prescribed cuts to be exactly the fixed points of a nonanticipating
partial selector. -/
theorem selector_exists_iff (stops : Set (Prefix I s)) :
    (∃ select : Prefix I s → Option (Prefix I s),
      Nonanticipating select ∧ ∀ p, select p = some p ↔ p ∈ stops) ↔ Separate stops := by
  constructor
  · rintro ⟨select,law,range_⟩ a ha b hb h pa pb
    have aWins := (select_iff_fixed law h a).mpr ⟨(range_ a).mpr ha,pa⟩
    have bWins := (select_iff_fixed law h b).mpr ⟨(range_ b).mpr hb,pb⟩
    exact Option.some.inj (aWins.symm.trans bWins)
  · intro unique
    classical
    let C (h p : Prefix I s) : Prop := p ∈ stops ∧ h ∈ Cylinder p
    let select (h : Prefix I s) : Option (Prefix I s) :=
      if evidence : ∃ p, C h p then some (Classical.choose evidence) else none
    have correct (h p : Prefix I s) : select h = some p ↔ C h p := by
      by_cases has : ∃ p, C h p
      · simp only [select,dite_eq_left has,Option.some.injEq]
        have chosen := Classical.choose_spec has
        exact ⟨fun eq => eq ▸ chosen, fun «given» =>
          unique _ chosen.1 _ «given».1 h chosen.2 «given».2⟩
      · simp only [select,dite_eq_right has,reduceCtorEq,false_iff]
        exact fun hit => has ⟨p,hit⟩
    refine ⟨select,?_,?_⟩
    · intro h p wins
      obtain ⟨hp,allowed⟩ := (correct h p).mp wins
      exact ⟨allowed,fun k prefix_ => (correct k p).mpr ⟨hp,prefix_⟩⟩
    · intro p
      exact (correct p p).trans ⟨And.left,fun hp => ⟨hp,in_own_cylinder p⟩⟩

section Grid

abbrev GridPrefix := Prefix gridIndep gridOrigin

def leftCut : GridPrefix := ⟨gridTile.first.target,mkTrace (.cons gridTile.occFirst (.refl _))⟩
def rightCut : GridPrefix := ⟨gridTile.altFirst.target,mkTrace (.cons gridTile.occAltFirst (.refl _))⟩
def both : GridPrefix := ⟨gridTile.second.target,mkTrace gridTile.path⟩

theorem grid_overlapping_cylinders : both ∈ Cylinder leftCut ∧ both ∈ Cylinder rightCut := by
  constructor
  · refine ⟨mkTrace (.cons gridTile.occSecond (.refl _)),?_⟩
    rfl
  · refine ⟨mkTrace (.cons gridTile.occAltSecond (.refl _)),?_⟩
    exact mkTrace_sound (.symm (.swap gridTile))

/-- Each singleton event is a possible cut; simultaneously prescribing
both as first cuts is inconsistent when both firings occur. -/
theorem grid_no_selector :
    ¬ ∃ select : GridPrefix → Option GridPrefix, Nonanticipating select ∧
      ∀ p, select p = some p ↔ p = leftCut ∨ p = rightCut := by
  intro supported
  have unique := (selector_exists_iff (I := gridIndep) (s := gridOrigin)
    {p | p = leftCut ∨ p = rightCut}).mp supported
  obtain ⟨hl,hr⟩ := grid_overlapping_cylinders
  have same := unique leftCut (Or.inl rfl) rightCut (Or.inr rfl) both hl hr
  have impossible : (true,false) = (false,true) := congrArg Sigma.fst same
  contradiction

/-- The first clock tick can agree while the state selected at that tick
depends on the schedule. -/
theorem equal_clocks_distinct_cuts :
    let goal := fun s : gridTheory.Term => s.1 || s.2
    firstHit goal gridTile.path = some 1 ∧ firstHit goal gridTile.pathSwap' = some 1 ∧
      leftCut.1 ≠ rightCut.1 := by
  refine ⟨rfl,rfl,?_⟩
  change (true,false) ≠ (false,true)
  decide

theorem horizontal_cut_can_be_selected :
    ∃ select : GridPrefix → Option GridPrefix, Nonanticipating select ∧
      select both = some leftCut ∧ select leftCut = some leftCut := by
  have single : Separate (I := gridIndep) ({leftCut} : Set GridPrefix) := by
    intro a ha b hb _ _ _
    exact (Set.mem_singleton_iff.mp ha).trans (Set.mem_singleton_iff.mp hb).symm
  obtain ⟨select,law,fixed⟩ := (selector_exists_iff _).mpr single
  have found := (fixed leftCut).mpr (Set.mem_singleton _)
  exact ⟨select,law,(select_iff_fixed law _ _).mpr ⟨found,grid_overlapping_cylinders.1⟩,found⟩

end Grid
end Mettapedia.GSLT.Causality.StoppingTraces
