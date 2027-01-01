module

public import Mettapedia.GSLT.Compilation.Correctness.OrderedConversionExact
public import Mettapedia.GSLT.Compilation.Correctness.ConditionalGrowth

/-!
# Two mutually conditional equations and one enabling rule

A concrete two-level proof, an obstruction to every one-level proof,
and an obstruction at every level before the enabling rule is installed.
This distinguishes a true lower bound from failure of one certificate.
-/

@[expose] public section
set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.AuthoredStages.Derived.Ordered.Native.Copying.Converting.Proof

open Mettapedia.OSLF.MeTTaIL Syntax ReferenceStep
open Engine (RelationEnv)
open EngineCoded.Schematic.Uniform Conversion
open EquationClosure (level)

namespace TwoLevels

open ScopedPremiseCorrespondence.Controls (atom)
open ConditionalGrowth.Examples
open EquationClosure (Instance)
open ScopedEquationExecution (Orientation orientedRule)

def law (j : ℕ) (subject redex : Pattern) (i : ℕ) (prior : Proof) :=
  let fired := Witness.premiseStep (.rule i [] []) (atom "End") [] []
  let step := Proof.infer (.rule []) [.infer .nil []]
  let condition := Proof.infer (.premiseStep redex (atom "End") (atom "End"))
    [prior,step,.refl,.refl]
  Proof.infer (.edge [] subject (atom "Base") (.raw j .forward [] [fired] []))
    [.infer (.cons []) [condition,.infer .nil []]]

def first := law 1 (atom "Q") (atom "P") 0 .refl
def second := law 0 (atom "P") (atom "Base") 1 first
def claim := Claim.conv (atom "P") (atom "Base")

theorem replay :
    checkAt emptyEnv extended 2 claim second ∧
    ¬checkAt emptyEnv extended 1 claim second ∧
    ¬checkAt emptyEnv extended 2 claim (law 0 (atom "P") (atom "Base") 1 .refl) ∧
    ¬checkAt emptyEnv extended 2 claim (law 0 (atom "P") (atom "Base") 0 first) ∧
    ¬checkAt emptyEnv initial 2 claim second := by
  decide +kernel

theorem stuck_q (t : Pattern) : ¬ StepWith .presentation emptyEnv extended (atom "Q") t := by
  rintro ⟨w,h⟩
  cases h with
  | @rule _ _ _ r _ _ _ found matched _ _ =>
    have inside : r = seed ∨ r = finish ∨ r = use := by
      simpa [extended,LanguageDef.Source.ofRows] using List.mem_of_getElem? found
    have none : Inputs.schematic.matchLeft r (atom "Q") = [] := by
      rcases inside with rfl|rfl|rfl <;> decide +kernel
    rw [none] at matched
    cases matched

theorem unavailable {sites initialBindings ws final} :
    ¬ Inputs.PremisesValid .schematic emptyEnv extended sites initialBindings
      [.congruence (atom "Q") (atom "End")] ws final := by
  intro h
  cases h with
  | cons first _ =>
    cases first with
    | base bad _ => contradiction
    | step ends read step _ _ =>
      cases Option.some.inj ends
      have unchanged : ∀ bs d result, Inputs.schematic.request? sites bs d (atom "Q") result =
          some (atom "Q") := by
        intro bs d result
        rcases sites with ⟨_,_ | _⟩ <;> rfl
      have same := Option.some.inj ((unchanged initialBindings _ _).symm.trans read)
      cases same
      exact stuck_q _ ⟨_,step⟩

theorem seed_only {e : Equation} {d : Orientation} {depth : ℕ} {a b : Pattern}
    (given : e ∈ extended.equations)
    (step : Instance .schematic emptyEnv extended (level .schematic emptyEnv extended 0)
      e d depth a b) : a ≠ atom "P" ∧ b ≠ atom "P" := by
  have possible : e = toP ∨ e = toQ := by
    simpa [extended,LanguageDef.Source.ofRows] using given
  have raw : Mettapedia.GSLT.LanguageDef.EquationSemantics.readsRaw e = true := by
    rcases possible with rfl|rfl <;> decide +kernel
  rw [Instance,ite_eq_left raw] at step
  obtain ⟨_,bs,matchAt,ws,final,h,out⟩ := step
  rcases possible with rfl|rfl
  · have literal := premisesValid_presentation_of_equational (fun _ _ => Iff.rfl) ws h
    rw [EquationFirings.same_premises] at literal
    exact (unavailable literal).elim
  constructor
  · rintro rfl
    have none : EquationClosure.ordinary .schematic (orientedRule toQ d).left (atom "P") = [] := by
      cases d <;> decide +kernel
    rw [none] at matchAt
    cases matchAt
  · rintro rfl
    cases d with
    | forward => exact (by decide +kernel : atom "Base" ≠ atom "P") (Option.some.inj out)
    | reverse => exact (by decide +kernel : atom "Q" ≠ atom "P") (Option.some.inj out)

theorem first_only {x y : Pattern} (h : (level .schematic emptyEnv extended 1).r x y) :
    x = atom "P" ↔ y = atom "P" := by
  change Relation.EqvGen _ x y at h
  induction h with
  | refl => exact Iff.rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ a b => exact a.trans b
  | rel _ _ e =>
    cases e with
    | apply c arg =>
      rcases arg with h|⟨_,inside,_,_,proof⟩
      · cases h with
        | bagPerm m _ _ | setPerm m _ _ | setDedup m _ => cases m
        | flatten r _ _ | singleton r _ _ | unitElim r _ _ | emptyUnit r _ _ => cases r.authored
      · obtain ⟨a,b⟩ := seed_only inside proof
        cases c with
        | hole => exact iff_of_false a b
        | _ => simp [DerivedContexts.OneHoleContext.fill,atom]

theorem sharp :
    (∃ h, checkAt emptyEnv extended 2 claim h) ∧
      ¬ (∃ h, checkAt emptyEnv extended 1 claim h) ∧
      (∀ n, ¬∃ h, checkAt emptyEnv initial n claim h) := by
  refine ⟨⟨second,replay.1⟩,?_,?_⟩
  · rintro ⟨h,yes⟩
    exact (by decide +kernel : atom "Base" ≠ atom "P")
      ((first_only (x := atom "P") (y := atom "Base") (checkAt_sound _ _ yes)).mp rfl)
  · rintro n ⟨h,yes⟩
    exact (by decide +kernel : atom "P" ≠ atom "Base")
      (no_seed _ _ ⟨n,checkAt_sound _ _ yes⟩)

end TwoLevels

end Mettapedia.GSLT.Compilation.Correctness.AuthoredStages.Derived.Ordered.Native.Copying.Converting.Proof
