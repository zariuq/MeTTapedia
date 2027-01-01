module

public import Mettapedia.OSLF.NativeTypes.GeneratedLogic.Search
public import Mettapedia.OSLF.MeTTaIL.RootQueries
public import Mettapedia.OSLF.MeTTaIL.ScopedReduction
public import Mettapedia.OSLF.Framework.TypeSynthesis

/-!
# The generated logic and scoped execution on equation-free languages

The fixed-input executor and the generated logic agree when the rules at a state
transfer between the two input readings. The executable target lists have a
bounded witness interpretation even when the raw contextual engine differs.

Many existing consumers state their semantics through the engine's one-step relation with a relation environment
(`langReducesUsing`), which is the least contextual relation over the environment's premises. For a language without
equations, rule alignment relates the engine to fixed-input calculation. At a state whose local rules also respect
binding and reply spelling, the two steps coincide (`step_any_iff_langReduces`). So a consumer's question
about a step is a native type at the front door:

- **some step to a given term** (`sat_possibly_is_iff`): `◇(is t)` at `s` holds exactly when the engine steps from `s`
  to `t`, for states `s` and `t`;
- **no step** (`sat_stuck_iff`): `□⊥` at a state holds exactly when the engine has no step to a state from it.
-/


@[expose] public section

set_option autoImplicit false

namespace Mettapedia.OSLF.NativeTypes.GeneratedLogic

open Mettapedia.OSLF.MeTTaIL.Syntax
open Mettapedia.OSLF.MeTTaIL.Engine (RelationEnv)
open Mettapedia.OSLF.MeTTaIL.ReferenceStep (ReferenceProfile contextualStep_iff_step LocalReading)
open Mettapedia.OSLF.MeTTaIL.ReferenceStep.RootQueries (checked included)
open Mettapedia.OSLF.Framework.TypeSynthesis (langReducesUsing)

variable {relEnv : RelationEnv} {language : LanguageDef.Source}

/-- A proof by a linear rule with variable queries survives the change
to the scoped reading, even for a service that renames its inputs. -/
theorem step_any_of_langReduces (profile : ReferenceProfile language) (queries : checked language)
    {source target : Pattern} (s : IsState source) (t : IsState target)
    (step : langReducesUsing relEnv language source target) :
    (referenceStructure relEnv language).step source .any target := by
  obtain ⟨w,ok⟩ := (contextualStep_iff_step relEnv language profile).mp step
  exact ⟨s,t,source,target,w,.refl _,s,included queries ok,t,.refl _,rfl⟩

/-- For scoped execution it suffices to compare how the two readings interpret inputs. -/
theorem step_any_iff_fixed (free : language.isEquationFree = true)
    {source target : Pattern} (read : LocalReading relEnv language source) :
    (referenceStructure relEnv language).step source .any target ↔
      IsState source ∧ IsState target ∧ MeTTaIL.ReferenceStep.Fixed.Step relEnv language source target := by
  constructor
  · rintro ⟨sourceState, targetState, redex, contractum, witness, toRedex, -, valid, -, toTarget, -⟩
    rw [placed_iff rfl] at toRedex
    rw [objectEquivalent_iff_eq_of_isEquationFree free] at toRedex toTarget
    subst toRedex toTarget
    exact ⟨sourceState, targetState, witness, read.iff.mpr valid⟩
  · rintro ⟨sourceState, targetState, witness, valid⟩
    exact ⟨sourceState, targetState, source, target, witness, Relation.EqvGen.refl _, sourceState, read.iff.mp valid,
      targetState, Relation.EqvGen.refl _, rfl⟩

/-- Local compatibility gives both discovery of every semantic successor
and soundness of every listed state, without a raw alignment assumption. -/
theorem step_any_iff_scoped (free : language.isEquationFree = true)
    {source target : Pattern} (read : LocalReading relEnv language source) :
    (referenceStructure relEnv language).step source .any target ↔
      IsState source ∧ IsState target ∧
        ∃ fuel, target ∈ MeTTaIL.ScopedReduction.reductsUsing relEnv language fuel source := by
  rw [step_any_iff_fixed free read, MeTTaIL.ScopedReduction.step_iff]

/-- Recover the contextual graph when the presentation is also aligned. -/
theorem step_any_iff_langReduces (profile : ReferenceProfile language) (free : language.isEquationFree = true)
    {source target : Pattern} (read : LocalReading relEnv language source) :
    (referenceStructure relEnv language).step source .any target ↔
      IsState source ∧ IsState target ∧ langReducesUsing relEnv language source target := by
  rw [step_any_iff_fixed free read, ← contextualStep_iff_step relEnv language profile]
  rfl

/-- **Some step to a given term** is the engine's step to it, between states. -/
theorem sat_possibly_is_iff (profile : ReferenceProfile language) (free : language.isEquationFree = true)
    {source target : Pattern} (read : LocalReading relEnv language source)
    (sourceState : IsState source) (targetState : IsState target) :
    (referenceStructure relEnv language).sat Env.closed (.possibly .any (.is target)) source ↔
      langReducesUsing relEnv language source target := by
  change (∃ next, (referenceStructure relEnv language).step source .any next ∧
    (IsObject next ∧ ObjectEquivalent relEnv language .syntax next target)) ↔ _
  constructor
  · rintro ⟨next, step, -, same⟩
    rw [objectEquivalent_iff_eq_of_isEquationFree free] at same
    subst same
    exact ((step_any_iff_langReduces profile free read).mp step).2.2
  · intro step
    exact ⟨target, (step_any_iff_langReduces profile free read).mpr ⟨sourceState, targetState, step⟩, targetState.2,
      Relation.EqvGen.refl _⟩

/-- **No step** at a state is the engine having no step to a state from it. -/
theorem sat_stuck_iff (profile : ReferenceProfile language) (free : language.isEquationFree = true)
    {source : Pattern} (read : LocalReading relEnv language source) (sourceState : IsState source) :
    (referenceStructure relEnv language).sat Env.closed (.necessarily .any .bot) source ↔
      ∀ target, IsState target → ¬ langReducesUsing relEnv language source target := by
  change (∀ next, (referenceStructure relEnv language).step source .any next → False) ↔ _
  constructor
  · intro none target targetState step
    exact none target ((step_any_iff_langReduces profile free read).mpr ⟨sourceState, targetState, step⟩)
  · intro none target step
    obtain ⟨-, targetState, step⟩ := (step_any_iff_langReduces profile free read).mp step
    exact none target targetState step

end Mettapedia.OSLF.NativeTypes.GeneratedLogic
