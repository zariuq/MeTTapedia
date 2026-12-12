module

public import Mettapedia.GSLT.Compilation.Hosting.Soup.RhoPotential

import all Mettapedia.GSLT.Compilation.Hosting.Soup.RhoPotential
import all Mettapedia.GSLT.Compilation.Hosting.Soup.RhoReadBack
import all Mettapedia.GSLT.Compilation.Hosting.Soup.RhoInstance
import all Mettapedia.GSLT.Compilation.Hosting.Soup.SourceBisimulation
import all Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.FragmentsOfTheStep.ReflectiveCalculus.ByInstantiation.ReactComparison
import all Init.Core
import all Init.Prelude
import all Init.WF
import all Init.SizeOf
import all Init.WFTactics
import all Init.Data.Nat.Basic
import all Init.Data.Nat.Div.Basic
import all Init.Data.Nat.Lemmas
import all Init.Data.List.Basic
import all Init.Data.List.Impl
import all Init.Data.List.TakeDrop
import all Init.Data.List.Sort.Basic
import all Init.Data.List.Sort.Impl
import all Init.Data.String.Basic
import all Init.Data.String.Legacy
import all Init.Data.String.Decode
import all Init.Data.String.Slice
import all Init.Data.String.Search
import all Init.Data.String.Pattern.String
import all Init.Data.ByteArray.Basic
import all Init.Data.Option.Basic
import all Init.Data.Bool

import all Mathlib.Data.Nat.Pairing
import all Mathlib.Data.List.Sort

@[expose] public section

/-! # Exact cost of the compiled soup's structural firings

The structural transitions of a compiled soup are silent at readback,
but not free. Each removes one constructor from the unheated spine.
This counts firings, not the work of matching or committing a firing. -/

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Hosting.Soup

open Mettapedia.OSLF.Binding hiding instantiate instantiateArgs
open Mettapedia.OSLF.Binding.ContextualFamily
open Mettapedia.Languages.ProcessCalculi.RhoCalculus.Canonical (canonicalize)
open Mettapedia.Languages.ProcessCalculi.RhoCalculus.LanguageDefGSLT
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.FragmentsOfTheStep.ReflectiveCalculus.ByInstantiation

variable {S : Signature}

private theorem heat_cost (B : BagFormer S) (h : Grounding S B.heat.frame) :
    ((B.heat.take.map (instantiate h)).map B.weight).sum =
      ((B.heat.make.map (instantiate h)).map B.weight).sum + 1 := by
  obtain ⟨a,l,take,make⟩ := B.heat_instance h
  rw [take,make]
  simp [B.weight_bagT_consT]

private theorem clearBag_cost (B : BagFormer S) (h : Grounding S B.clearBag.frame) :
    ((B.clearBag.take.map (instantiate h)).map B.weight).sum =
      ((B.clearBag.make.map (instantiate h)).map B.weight).sum + 1 := by
  have take : B.clearBag.take.map (instantiate h) = [B.bagT B.nilT] :=
    congrArg (fun t => [t]) ((B.instantiate_bagT h _).trans
      (congrArg B.bagT (B.instantiate_nilT h)))
  rw [take]
  simp [B.weight_bagT_nilT, BagFormer.clearBag]

private theorem clearUnit_cost (B : BagFormer S) (h : Grounding S B.clearUnit.frame) :
    ((B.clearUnit.take.map (instantiate h)).map B.weight).sum =
      ((B.clearUnit.make.map (instantiate h)).map B.weight).sum + 1 := by
  have take : B.clearUnit.take.map (instantiate h) = [B.unitT] :=
    congrArg (fun t => [t]) (B.instantiate_unitT h)
  rw [take]
  simp [B.weight_unitT, BagFormer.clearUnit]

/-- Lift a debit on a grounded rule instance to the potential of the
actual symbolic firing. Unselected occurrences contribute identically. -/
private theorem reaction_debit {P : Presentation S} (admissible : P.Admissible)
    {s : SoupState S} {v : ℕ → ClosedTerm S P.former.proc} (reads : P.Reads s v)
    (x : Reaction S P.former.proc) (determined : P.Determines x)
    (f : SoupFiring (compile P) s) (rule : f.rule = P.former.reactionRule x)
    (admitted : f.Admits (knowledgeOf P.similarity) s) {n : Nat}
    (debit : ∀ h : Grounding S x.frame,
      ((x.take.map (instantiate h)).map P.former.weight).sum =
        ((x.make.map (instantiate h)).map P.former.weight).sum + n) :
    P.potential s = P.potential (f.result (knowledgeOf P.similarity) s) + n := by
  obtain ⟨h,_,takes,makes,occurrences,reads'⟩ := reads.fires P admissible.inhabited f x rule determined admitted
  obtain ⟨before,after⟩ := P.sums_of_fires occurrences takes makes P.former.weight
    (fun _ _ => admissible.weight_alike)
  rw [admissible.potential_eq reads, admissible.potential_eq reads', before, after, debit h, Nat.add_assoc]

/-- The compiler's `heat`, `clearBag` and `clearUnit` spend exactly one
unit of potential. This is stronger than strict decrease. -/
theorem Presentation.Admissible.structural_unit_debit {P : Presentation S} (admissible : P.Admissible)
    {s : SoupState S} {v : ℕ → ClosedTerm S P.former.proc} (reads : P.Reads s v)
    (f : SoupFiring (compile P) s) (admitted : f.Admits (knowledgeOf P.similarity) s)
    (structural : f.rule = P.former.heatRule ∨ f.rule = P.former.clearBagRule ∨
      f.rule = P.former.clearUnitRule) :
    P.potential s = P.potential (f.result (knowledgeOf P.similarity) s) + 1 := by
  rcases structural with heat | clearBag | clearUnit
  · exact reaction_debit admissible reads _ admissible.heat_determined f heat (admitted := admitted) (heat_cost _)
  · exact reaction_debit admissible reads _ P.clearBag_structural.determined f clearBag admitted (clearBag_cost _)
  · exact reaction_debit admissible reads _ P.clearUnit_structural.determined f clearUnit admitted (clearUnit_cost _)

namespace RhoAdministrativeCost

private theorem reads_of_rep {P : RhoProcess} {s : State} {v : ℕ → G [] .pr}
    (rep : RepresentsBy s P v) : rhoTyped.Reads s v := by
  refine ⟨rep.solvable, fun g known o present => ?_⟩
  obtain ⟨_, observed, similar⟩ := rep.determined g known o present
  exact (congrArg (fun z => ObsSimilar z ⟨[], .pr, v o⟩) observed).mpr (.mk similar)

theorem potential_eq_spine {P : RhoProcess} {s : State} {v : ℕ → G [] .pr}
    (rep : RepresentsBy s P v) : rhoTyped.potential s = weightOf s.present v := by
  rw [rhoTyped_admissible.potential_eq (reads_of_rep rep)]
  exact Finset.sum_congr rfl fun o _ => rhoFormer_weight (v o)

theorem unit_debit {P : RhoProcess} {s t : State} {v : ℕ → G [] .pr}
    (rep : RepresentsBy s P v) (admin : Administers s t) :
    rhoTyped.potential s = rhoTyped.potential t + 1 := by
  obtain ⟨f, rule, ready, rfl⟩ := admin
  exact rhoTyped_admissible.structural_unit_debit (reads_of_rep rep) f ready rule

/-- Charges are exact at every prefix, not just when heating finishes. -/
theorem run_debit {P : RhoProcess} {s t : State} {v : ℕ → G [] .pr} {n : Nat}
    (rep : RepresentsBy s P v) (run : AdministrativeRun n s t) :
    rhoTyped.potential s = rhoTyped.potential t + n := by
  induction run generalizing v with
  | refl => simp
  | head first _ rest =>
      obtain ⟨_, rep', _⟩ := administration_decreases rep first
      rw [unit_debit rep first, rest rep', Nat.add_assoc]

theorem complete_length {P : RhoProcess} {s t : State} {v w : ℕ → G [] .pr} {n : Nat}
    (rep : RepresentsBy s P v) (run : AdministrativeRun n s t) (after : RepresentsBy t P w)
    (ready : ∀ o ∈ t.present, spine (w o) = 0) : n = weightOf s.present v := by
  have zero : weightOf t.present w = 0 := Finset.sum_eq_zero ready
  have cost := run_debit rep run
  rw [potential_eq_spine rep, potential_eq_spine after, zero, Nat.zero_add] at cost
  exact cost.symm

private theorem count_admin {s t : State} (reach : Relation.ReflTransGen Administers s t) :
    ∃ n, AdministrativeRun n s t := by
  induction reach using Relation.ReflTransGen.head_induction_on with
  | refl => exact ⟨0,.refl _⟩
  | head first _ rest =>
      obtain ⟨n,run⟩ := rest
      exact ⟨n+1,.head first run⟩

theorem exists_complete_with_exact_budget {P : RhoProcess} {s : State} {v : ℕ → G [] .pr}
    (rep : RepresentsBy s P v) : ∃ t w, AdministrativeRun (weightOf s.present v) s t ∧
      RepresentsBy t P w ∧ ∀ o ∈ t.present, spine (w o) = 0 := by
  obtain ⟨t,w,reach,rep',ready⟩ := heats_to_primes rep
  obtain ⟨n,run⟩ := count_admin reach
  exact ⟨t,w,complete_length rep run rep' ready ▸ run,rep',ready⟩

theorem insufficient_budget {P : RhoProcess} {s t : State} {v w : ℕ → G [] .pr} {n : Nat}
    (rep : RepresentsBy s P v) (run : AdministrativeRun n s t) (after : RepresentsBy t P w)
    (short : n < weightOf s.present v) : ∃ o ∈ t.present, spine (w o) ≠ 0 := by
  by_contra! ready
  exact (Nat.ne_of_lt short) (complete_length rep run after ready)

/-- Equal source observations can start at different administrative costs. -/
theorem equal_observation_different_cost :
    let a : G [] .pr := zeroT
    let b : G [] .pr := bagT (pconsT zeroT pnilT)
    canonicalize (read a) = canonicalize (read b) ∧ spine a = 1 ∧ spine b = 3 := by
  decide +kernel

end RhoAdministrativeCost
end Mettapedia.GSLT.Compilation.Hosting.Soup
