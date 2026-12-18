module

public import Mettapedia.Languages.MeTTa.Relay.CodeApplication
meta import Mettapedia.Languages.MeTTa.Relay.CodeApplication
meta import Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Instances.ExecutableTowerNumbersWeakHead
public import Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Instances.ExecutableTowerNumbersWeakHead

/-!
# Staging from the decisions of the annotated source checker

A positive certificate for the function and one for the argument suffice.
The supplier need not present a typing derivation for the application,
a universe level for its result or the substitution into the codomain.
Failure to obtain a certificate at a particular budget is inconclusive.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.MeTTa.Relay.CheckedApplication

open Mettapedia.TypeTheory.UniverseLevel
open Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation
open NativeSyntax TypedEquality TypedEquality.Normalization
open TowerNumbersModel ExecutableTowerNumbersWeakHead
open CodeApplication

abbrev Tree := Raw Tower.Head

def build (level : LevelExpr Nat) (budget : Nat) (op argument domain codomain : Tree) :
    Option (Tree × Tree) := do
  let f ← decode 0 op
  let a ← decode 0 argument
  let A ← decode 0 domain
  let B ← decode 1 codomain
  guard (acceptsSource level budget .nil f (.pi A B))
  guard (acceptsSource level budget .nil a A)
  assemble op argument codomain

/-- Both the returned program and the instantiated result type retain
the written domains of all lambdas. -/
def Valid (level : LevelExpr Nat) (source result : Tree) : Prop :=
  ∃ (t T : ATm Tower.Head 0) (u : Tower.Head),
    decode 0 source = some t ∧ decode 0 result = some T ∧
    (rules level).isUniverse u ∧ ATyped (rules level) .nil T (.head u) ∧
    ATyped (rules level) .nil t T.erase

theorem build_sound {level : LevelExpr Nat} {budget : Nat}
    {op argument domain codomain source result : Tree}
    (made : build level budget op argument domain codomain = some (source, result)) :
    Valid level source result := by
  cases h₁ : decode 0 op with
  | none => simp [build, h₁] at made
  | some f =>
    cases h₂ : decode 0 argument with
    | none => simp [build, h₁, h₂] at made
    | some a =>
      cases h₃ : decode 0 domain with
      | none => simp [build, h₁, h₂, h₃] at made
      | some A =>
        cases h₄ : decode 1 codomain with
        | none => simp [build, h₁, h₂, h₃, h₄] at made
        | some B =>
          cases fOk : acceptsSource level budget .nil f (.pi A B) with
          | false => simp [build, h₁, h₂, h₃, h₄, fOk] at made
          | true =>
            cases aOk : acceptsSource level budget .nil a A with
            | false => simp [build, h₁, h₂, h₃, h₄, aOk] at made
            | true =>
              have assembled : assemble op argument codomain = some (source, result) := by
                simpa [build, h₁, h₂, h₃, h₄, fOk, aOk] using made
              obtain ⟨g,b,C,rfl,rfl,rfl,rfl,rfl⟩ := assembles_iff.mp assembled
              simp only [decode_encode, Option.some.injEq] at h₁ h₂ h₄
              subst g b C
              have funTyped := acceptsSource_sound level fOk
              have argTyped := acceptsSource_sound level aOk
              obtain ⟨_,_,_,pi⟩ := acceptsSource_formation level fOk
              obtain ⟨_,v,_,_,_,family,univ,_,_⟩ := pi.generation
              refine ⟨.app f a, .inst0 a B, v, decode_encode _, decode_encode _, univ, ?_, ?_⟩
              · exact ATyped.instantiate family argTyped
              · rw [ATm.erase_inst0]
                exact ATyped.appElim funTyped argTyped

namespace Examples

def number : Tree := .const num
def origin : Tree := .const zero
def binder : Tree := .lamTyped number (.refl (.var 0))
def dependence : Tree := .id number (.var 0) (.var 0)

/-- Defining a new head for the argument would drop the application
from the observation. This example keeps the beta redex visible. -/
def exampleInput : Tree := .app (.lamTyped number (.var 0)) origin

#guard (build (.const 0) 48 binder exampleInput number dependence).isSome
#guard (build (.const 0) 0 binder exampleInput number dependence).isNone
#guard (build (.const 0) 48 (.lamTyped (.head u) (.refl (.var 0)))
  exampleInput number dependence).isNone
#guard (build (.const 0) 48 binder (.var 0) number dependence).isNone
#guard (build (.const 0) 48 binder origin number (.id number (.var 0) origin)).isNone

end Examples

end Mettapedia.Languages.MeTTa.Relay.CheckedApplication
