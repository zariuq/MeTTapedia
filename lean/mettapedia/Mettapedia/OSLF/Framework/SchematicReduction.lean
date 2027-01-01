module

public import Mettapedia.GSLT.Compilation.Correctness.ScopedDecisions
public import Mettapedia.OSLF.MeTTaIL.ScopedRoot
public import Mettapedia.OSLF.Formula

/-!
# Framed requests at the language interface

Use this interpreter when a guard can put a known variable under a
binder, when a request can introduce a variable, or when an occurrence
has explicit arguments. The fixed-input evaluator has a different
contract for those cases.

The procedures concern primitive rule steps. Equations and canonical
representatives belong to the generated logic. A positive answer always
has a witness. A negative answer requires complete local coverage, so
running out of fuel leaves the query open.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.OSLF.Framework.SchematicReduction

open Mettapedia.OSLF.MeTTaIL
open Mettapedia.OSLF.MeTTaIL.Syntax
open Engine (RelationEnv)
open Mettapedia.GSLT.Compilation.Correctness
open Mettapedia.OSLF.Formula

variable (env : RelationEnv) (lang : LanguageDef.Source)

/-- The witnessed alternatives found so far, in the scoped search order. -/
def schematicReducts (fuel : ℕ) (source : Pattern) : List Pattern :=
  (ScopedSearch.steps env lang fuel source).map Prod.snd

theorem schematic_sound {fuel : ℕ} {source target : Pattern}
    (listed : target ∈ schematicReducts env lang fuel source) : ReferenceStep.Step env lang source target := by
  obtain ⟨⟨w,t⟩,chosen,rfl⟩ := List.mem_map.mp listed
  exact ⟨w, ScopedSearch.steps_sound env lang chosen⟩

theorem schematic_eventual {source target : Pattern} (step : ReferenceStep.Step env lang source target) :
    ∃ needed, ∀ fuel ≥ needed, target ∈ schematicReducts env lang fuel source := by
  obtain ⟨w,valid⟩ := step
  obtain ⟨n,later⟩ := (ScopedSearch.eventual_step env lang []).mp valid
  exact ⟨n,fun fuel le => List.mem_map.mpr ⟨(w,target),later fuel le,rfl⟩⟩

theorem schematic_covered {fuel : ℕ} {source : Pattern}
    (covered : ScopedSearch.completeAt env lang fuel source = true) (target : Pattern) :
    target ∈ schematicReducts env lang fuel source ↔ ReferenceStep.Step env lang source target := by
  refine ⟨schematic_sound env lang,?_⟩
  rintro ⟨w,valid⟩
  exact List.mem_map.mpr ⟨(w,target),ScopedSearch.steps_complete env lang covered valid,rfl⟩

/-- Request the whole list only when every invocation is covered. -/
def schematicReducts? (fuel : ℕ) (source : Pattern) : Option (List Pattern) :=
  if ScopedSearch.completeAt env lang fuel source then some (schematicReducts env lang fuel source) else none

theorem schematicReducts_exact {fuel : ℕ} {source : Pattern} {results : List Pattern}
    (answered : schematicReducts? env lang fuel source = some results) (target : Pattern) :
    target ∈ results ↔ ReferenceStep.Step env lang source target := by
  unfold schematicReducts? at answered
  split at answered
  · rename_i covered
    cases answered
    exact schematic_covered env lang covered target
  · contradiction

/-- A discovered witness need not await exhaustive search. -/
def schematicStep? (fuel : ℕ) (source target : Pattern) : Option Bool :=
  if target ∈ schematicReducts env lang fuel source then some true
  else if ScopedSearch.completeAt env lang fuel source then some false
  else none

theorem schematicStep_exact {fuel : ℕ} {source target : Pattern} {answer : Bool}
    (settled : schematicStep? env lang fuel source target = some answer) :
    ReferenceStep.Step env lang source target ↔ answer = true := by
  unfold schematicStep? at settled
  split at settled
  · rename_i listed
    cases settled
    exact ⟨fun _ => rfl, fun _ => schematic_sound env lang listed⟩
  · rename_i missing
    split at settled
    · rename_i covered
      cases settled
      rw [← schematic_covered env lang covered target]
      simp [missing]
    · contradiction

theorem schematicStep_eventual {source target : Pattern} (step : ReferenceStep.Step env lang source target) :
    ∃ needed, ∀ fuel ≥ needed, schematicStep? env lang fuel source target = some true := by
  obtain ⟨n,later⟩ := schematic_eventual env lang step
  exact ⟨n,fun fuel le => by simp [schematicStep?, later fuel le]⟩

/-- On compatible inputs the two interpreters enumerate the same set of
targets. Their search budgets count different operations. -/
theorem schematicReducts_iff_fixed {region : Pattern → Prop}
    (forward : ReferenceStep.Inputs.CompatibleOn region env lang .literal .schematic)
    (backward : ReferenceStep.Inputs.CompatibleOn region env lang .schematic .literal)
    {source : Pattern} (inside : region source) (target : Pattern) :
    (∃ n, target ∈ schematicReducts env lang n source) ↔
      ∃ n, target ∈ ScopedReduction.reductsUsing env lang n source := by
  constructor
  · rintro ⟨n,listed⟩
    obtain ⟨w,valid⟩ := schematic_sound env lang listed
    exact ⟨w.depth, (ScopedReduction.schematic_iff_of_compatible forward backward inside _ _).mpr
      ⟨w,valid,le_rfl⟩⟩
  · rintro ⟨n,listed⟩
    obtain ⟨w,valid,_⟩ := (ScopedReduction.schematic_iff_of_compatible forward backward inside _ _).mp listed
    obtain ⟨k,later⟩ := schematic_eventual env lang (source := source) (target := target) ⟨w,valid⟩
    exact ⟨k,later k le_rfl⟩

/-- Bounded proof search over primitive schematic steps. This entry
establishes positive formulas. Use `schematicStep?` for a negative edge test. -/
def checkSchematicUsing (atoms : AtomCheck) (fuel : ℕ) (source : Pattern) (formula : OSLFFormula) : CheckResult :=
  check (schematicReducts env lang fuel) atoms fuel source formula

theorem checkSchematicUsing_sound {atoms : AtomCheck} {meaning : AtomSem}
    (sound : ∀ a p, atoms a p = true → meaning a p)
    {fuel : ℕ} {source : Pattern} {formula : OSLFFormula}
    (checked : checkSchematicUsing env lang atoms fuel source formula = .sat) :
    sem (ReferenceStep.Step env lang) meaning formula source :=
  check_sat_sound (step := schematicReducts env lang fuel) sound (fun _ _ h => schematic_sound env lang h) checked

end Mettapedia.OSLF.Framework.SchematicReduction
