module

public import Mettapedia.GSLT.Compilation.Correctness.FiringObservations
public import Mettapedia.GSLT.Compilation.Correctness.CarrierRecoveryControls
public import Mettapedia.GSLT.LanguageDef.ModuleSource.BareCollectionSpelling

/-!
# An observable distinction between two operations of the same sort

The source has one rule and no premises. It reads a Group of one seed.
A More of one seed cannot fire. Giving the compiler both the element
sort and the result sort still cannot recover this distinction after
erasure. The counterexample works for every collection kind.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.CarrierChoices.Controls

open Mettapedia.OSLF.MeTTaIL Syntax Engine ReferenceStep
open CoreReduction (unwrap bareLabels)
open LanguageDef.ModuleSource.BareCollectionSpelling (wrappedGrammar)
open ScopedContexts (fires compile)

variable (k : CollType)

def selection : RewriteRule :=
  { (select (marked k)).rule with bindings := some ⟨[],[]⟩ }

def operations : LanguageDef.Source :=
  { wrappedGrammar (pair k (marked k)) with rewrites := [selection k] }

def eraseHead := unwrap (bareLabels (pair k (marked k)))

theorem retained :
    (wrappedGrammar (pair k (marked k))).toCore.toOption.map CoreLanguageDef.language =
      some (operations k) := by
  cases k <;> rfl

theorem collision : eraseHead k (marked k) = eraseHead k (other k) := by
  cases k <;> decide +kernel

theorem distinguishes (env : RelationEnv) (s : Nat → Bool) :
    fires .presentation s (compile env (operations k)) (marked k) (.rule 0 [] []) (.apply "Chosen" []) ∧
    ¬ ∃ w t, fires .presentation s (compile env (operations k)) (other k) w t := by
  simp only [ScopedContexts.fires_iff,ScopedContexts.policy]
  constructor
  · apply (checkStep_eq_some_iff env _ _).mp
    cases k <;> rfl
  · rintro ⟨w,t,h⟩
    cases h with
    | rule atIndex matchesLeft _ _ =>
      have one := List.mem_of_getElem? atIndex
      change _ ∈ [selection k] at one
      rw [List.mem_singleton] at one
      rw [one] at matchesLeft
      have empty : Inputs.schematic.matchLeft (selection k) (other k) = [] := by
        cases k <;> rfl
      rw [empty] at matchesLeft
      contradiction

/-- Even the existence observation is impossible to answer from the
unlabelled term. This argument makes no demand on proof identity. -/
theorem cannot_forget (env : RelationEnv) (s : Nat → Bool) :
    ¬ (ScopedContexts.observations env (operations k) .presentation s
      (fun _ _ => ())).SupportsReadout (eraseHead k) := by
  obtain ⟨yes,no⟩ := distinguishes k env s
  apply Mettapedia.GSLT.Core.PolicyFamily.not_supportsReadout_of_policy_collision
    _ _ (collision k) ()
  intro same
  obtain ⟨w,t,step,_⟩ := Eq.mp same ⟨_,_,yes,rfl⟩
  exact no ⟨w,t,step⟩

#print axioms retained
#print axioms distinguishes
#print axioms cannot_forget

end Mettapedia.GSLT.Compilation.Correctness.CarrierChoices.Controls
