module

public import Mettapedia.GSLT.Compilation.Correctness.DerivedIndependentSeparated

/-!
# A false positive in a two-stage filtered presentation

The two compatibility tests on individual events give the same answer.
With a global choice of retry mode the proposed legs cannot represent
one map. Independent choices at each occurrence give exactly one map.
-/

@[expose] public section
set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.AuthoredStages.Derived.Prefixes.Independent

open Mettapedia.OSLF.MeTTaIL Syntax ReferenceStep
open Structural (Event)
open Live (word)
open Online (Output RelationAt)

variable {A B C : Stage} {f : State A → State B} {g : State B → State C}

namespace RetryTrial

open _root_.CategoryTheory

def proposal (a : unit ⟶ unit) : Plans (shift a) fixedTarget where
  stage _ := 0
  reader i := if (i : Fin 2) = 0 then retryReader else Program.identity unit

theorem sufficient (a : unit ⟶ unit) (h : AtOne a retryReader.view) :
    (proposal a).Consistent := by
  intro i j u
  refine ⟨0,𝟙 _,𝟙 _,?_⟩
  erw [fixedTarget.F.map_id,Category.comp_id]
  simp only [Category.comp_id]
  by_cases ij : i = j
  · subst j
    erw [ite_eq_left rfl,Category.id_comp]
    exact ⟨rfl,fun _ _ => Iff.rfl⟩
  have step : (shift a).F.map u = a := by
    change (if (i : Fin 2) = j then 𝟙 unit else a) = _
    exact ite_eq_right ij
  have le : (i : Fin 2) ≤ j := leOfHom u
  have sep : ∀ a b : Fin 2, a ≤ b → a ≠ b → a = 0 ∧ b ≠ 0 := by decide
  obtain ⟨first,last⟩ := sep i j le ij
  change AtOne (((shift a).F.map u) ≫ (if (j : Fin 2) = 0 then retryReader else
    Program.identity unit).view) (if (i : Fin 2) = 0 then retryReader else Program.identity unit).view
  erw [step,ite_eq_right last,ite_eq_left first,Program.view_identity,Category.comp_id]
  exact h

theorem necessary (a : unit ⟶ unit) (t : (shift a).value ⟶ fixedTarget.value)
    (ok : (proposal a).Implements t) : a = retryReader.view := by
  let p := proposal a
  let system := Mettapedia.CategoryTheory.IndDiagram.Family.ofLegs t p.stage _ ok
  let u : (0 : Fin 2) ⟶ 1 := homOfLE (by decide)
  obtain ⟨l,x,y,eq⟩ := system.commutes u
  have unchanged {i j : fixedTarget.I} (v : i ⟶ j) : fixedTarget.F.map v = 𝟙 unit := by
    change (if (i : Fin 2) = j then 𝟙 unit else 𝟙 unit) = _
    simp
  have step : (shift a).F.map u = a := rfl
  change (((shift a).F.map u) ≫ (Program.identity unit).view) ≫ fixedTarget.F.map x =
    retryReader.view ≫ fixedTarget.F.map y at eq
  erw [unchanged x,step,Program.view_identity] at eq
  simp only [Category.comp_id] at eq
  exact eq

theorem false_positive :
    (proposal coordinated).Consistent ∧ ¬∃ t, (proposal coordinated).Implements t :=
  ⟨sufficient _ same_one,fun ⟨t,h⟩ => different (necessary _ t h)⟩

theorem local_change {a : unit ⟶ unit} (h : Factors a) : Local (shift a) := by
  intro i j u
  change Factors (if (i : Fin 2) = j then 𝟙 unit else a)
  split
  · rw [← Program.view_identity]
    exact Program.factors _
  exact h

theorem accepted :
    ∃! t, (proposal retryReader.view).Implements t := by
  have fixed : Factors (𝟙 unit) := by
    rw [← Program.view_identity]
    exact Program.factors _
  exact ((proposal _).exact (local_change retryReader.factors) (local_change fixed)).mp
    (sufficient _ ⟨rfl,fun _ _ => Iff.rfl⟩)

end RetryTrial

end Mettapedia.GSLT.Compilation.Correctness.AuthoredStages.Derived.Prefixes.Independent
