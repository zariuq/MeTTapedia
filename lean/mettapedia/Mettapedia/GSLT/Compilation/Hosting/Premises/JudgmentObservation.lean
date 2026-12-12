module

public import Mettapedia.GSLT.Compilation.Hosting.Premises.OrderedDerivations
public import Mathlib.Logic.Equiv.Prod

/-!
# Observing the arguments of a judgment

A judgment's ordered arguments form one tuple. An observation can supply
some arguments and ask for the others. Completing the observed pair recovers
the tuple, including argument positions whose types coincide.

An ordered inference system can be read through any bijective observation
of its judgments. Its rule witnesses and premise positions still determine
its finite derivations, which gives both directions of the least-model law.
This construction makes no assumption about the scheduling of a search.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Hosting.Premises

universe u v

namespace JudgmentObservation

/-- Every argument occurs once in one of the two observations. -/
def split {I K U : Type u} (ports : K ⊕ U ≃ I) (Argument : I → Type v) :
    ((i : I) → Argument i) ≃
      ((k : K) → Argument (ports (.inl k))) × ((j : U) → Argument (ports (.inr j))) :=
  (Equiv.piCongrLeft Argument ports).symm.trans
    (Equiv.sumPiEquivProdPi (fun slot => Argument (ports slot)))

@[simp] theorem split_input {I K U : Type u} (ports : K ⊕ U ≃ I) (Argument : I → Type v)
    (args : (i : I) → Argument i) (k : K) :
    (split ports Argument args).1 k = args (ports (.inl k)) := rfl

@[simp] theorem split_output {I K U : Type u} (ports : K ⊕ U ≃ I) (Argument : I → Type v)
    (args : (i : I) → Argument i) (j : U) :
    (split ports Argument args).2 j = args (ports (.inr j)) := rfl

end JudgmentObservation

namespace CallReturn.OrderedRuleSystem

open Mettapedia.TypeTheory (IndexedPolynomial)

variable {R V Q W Site : Type u}
variable (system : OrderedRuleSystem.{u, v} R V Site) (view : (R × V) ≃ (Q × W))

/-- Read the same rule and the same premise positions through the observation. -/
def observed : OrderedRuleSystem Q W Site where
  Rule conclusion := { source : Σ j, system.Rule j // view source.1 = conclusion }
  premises rule := List.map view (system.premises rule.val.2)
  site rule := system.site rule.val.2

private noncomputable def observeTree {j : R × V} (proof : system.signature.Fix () j) :
    (system.observed view).signature.Fix () (view j) := by
  refine IndexedPolynomial.Fix.eliminate system.signature
    (fun _ j _ => (system.observed view).signature.Fix () (view j)) ?_ () j proof
  intro _ j rule _ ih
  let observedRule : (system.observed view).Rule (view j) := ⟨⟨j, rule⟩, rfl⟩
  refine .roll observedRule fun p => ?_
  have size : (system.premises rule).length = ((system.observed view).premises observedRule).length := by
    simp [observed, observedRule]
  let position : Fin (system.premises rule).length := ⟨p.val, size.symm ▸ p.isLt⟩
  simpa [signature, observed, observedRule, position, List.get_eq_getElem] using ih position

private noncomputable def forgetObservation {j : Q × W}
    (proof : (system.observed view).signature.Fix () j) :
    system.signature.Fix () (view.symm j) := by
  refine IndexedPolynomial.Fix.eliminate (system.observed view).signature
    (fun _ j _ => system.signature.Fix () (view.symm j)) ?_ () j proof
  intro _ j observedRule _ ih
  obtain ⟨⟨conclusion, rule⟩, rfl⟩ := observedRule
  rw [view.symm_apply_apply]
  refine .roll rule fun position => ?_
  let p : Fin (List.map view (system.premises rule)).length :=
    ⟨position.val, by simpa using position.isLt⟩
  simpa [signature, observed, p, List.get_eq_getElem] using ih p

/-- Both views have the same finite derivations, read in the chosen fields. -/
theorem observed_derivable_iff (q : R) (value : V) :
    Nonempty ((system.observed view).Derivation (view (q, value)).1 (view (q, value)).2) ↔
      Nonempty (system.Derivation q value) := by
  constructor
  · rintro ⟨proof⟩
    exact ⟨by simpa using system.forgetObservation view proof⟩
  · rintro ⟨proof⟩
    exact ⟨system.observeTree view proof⟩

/-- A change of observer preserves and reflects the declarative answers. -/
theorem observed_leastModel_iff [DecidableEq V] [DecidableEq W] (q : R) (value : V) :
    (system.observed view).calls.leastModel (view (q, value)).1 (view (q, value)).2 ↔
      system.calls.leastModel q value :=
  ((system.observed view).nonempty_derivation_iff_leastModel _ _).symm.trans
    ((system.observed_derivable_iff view q value).trans (system.nonempty_derivation_iff_leastModel q value))

end CallReturn.OrderedRuleSystem

namespace JudgmentObservation.Examples

open Mettapedia.TypeTheory (IndexedPolynomial)

def rightFirst : Unit ⊕ Unit ≃ Bool where
  toFun := Sum.elim (fun _ => true) (fun _ => false)
  invFun b := if b then .inl () else .inr ()
  left_inv := by rintro (_ | _) <;> rfl
  right_inv := by intro b; cases b <;> rfl

/-- Two ports with the same argument type still have their own positions. -/
theorem right_first : split rightFirst (fun _ => Nat) (fun b => if b then 9 else 4) =
    ((fun _ => 9), (fun _ => 4)) := by rfl

def returnsTrue : CallReturn.OrderedRuleSystem Unit Bool Unit where
  Rule conclusion := PLift (conclusion.2 = true)
  premises _ := []
  site _ := ()

/-- Supplying the answer field as input still gives a proof of the same judgment. -/
theorem accepted_after_swap :
    (returnsTrue.observed (Equiv.prodComm Unit Bool)).calls.leastModel true () :=
  (returnsTrue.observed_leastModel_iff (Equiv.prodComm Unit Bool) () true).mpr
    ((returnsTrue.nonempty_derivation_iff_leastModel () true).mp
      ⟨.roll ⟨rfl⟩ (fun i => Fin.elim0 i)⟩)

/-- A caller observing the other result cannot prove it by changing the port layout. -/
theorem refused_after_swap :
    ¬ (returnsTrue.observed (Equiv.prodComm Unit Bool)).calls.leastModel false () := by
  intro accepted
  obtain ⟨proof⟩ := (returnsTrue.nonempty_derivation_iff_leastModel () false).mpr
    ((returnsTrue.observed_leastModel_iff (Equiv.prodComm Unit Bool) () false).mp accepted)
  let rule : PLift (false = true) := (IndexedPolynomial.Fix.out returnsTrue.signature proof).1
  exact Bool.noConfusion rule.down

end JudgmentObservation.Examples

#print axioms JudgmentObservation.split_input
#print axioms CallReturn.OrderedRuleSystem.observed_derivable_iff
#print axioms CallReturn.OrderedRuleSystem.observed_leastModel_iff

end Mettapedia.GSLT.Compilation.Hosting.Premises
