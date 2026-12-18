module

public import Mettapedia.Logic.TierZero.Adequacy.RhoPresAdequacy
public import Mettapedia.Logic.TierZero.Adequacy.RhoPresWorlds

/-!
# The rho calculus as a tier-0 presentation: controls

Verdicts of the kernel on small claims, checked by Lean's kernel (`decide +kernel`):

* `rules_admitted`: the five-space kernel admits every rule of `rhoRules`;
* `comm_accepted`: one COMM, `@0!(0) | for (y <- @0) *y` to `0`, is accepted (4 nodes);
* `rearranged_accepted`, `rearrangement_needs_congruence`: the same redex written input first is
  accepted with a swap node, and refused without it: COMM reads its redex only up to structural
  congruence;
* `forged_channels_refused`: a COMM between `@0` and `@(@0!(0))` claimed by name reflexivity is
  refused;
* `hand_world`: of the ten claims of `Certificates.handClaims`, exactly the two genuine steps are
  accepted.

`comm_steps_in_reference`: the accepted COMM is, by `step_iff`, a step of the in-tree closed rho
GSLT, `rhoLanguageDefGSLT.Step`.

`alias_differs`: why the adequacy theorems ask for sealed processes. On the unsealed body `*(@*y)`,
a drop of a quotation of a drop of the bound name, the kernel's substitution replaces the inner
drop and leaves `*@0`, while the paper's whole-name test sees the bound name and runs `0`.
-/


@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Logic.TierZero.Adequacy.Rho.Controls

open Mettapedia.GSLT.LanguageDef.SignatureIndexedABT
open Mettapedia.Languages.ProcessCalculi.GuardedMultisetRewriting.Thinnings
open Mettapedia.Logic.TierZero
open Mettapedia.Logic.TierZero.LogicalFramework
open Mettapedia.Logic.TierZero.LogicalFramework.Examples (world)
open Mettapedia.GSLT.Contracts.PaperRho
open Mettapedia.Logic.TierZero.Adequacy.Rho.Certificates
open Mettapedia.Languages.ProcessCalculi.RhoCalculus.LanguageDefGSLT

/-- **The presentation is admitted**: the five-space kernel puts every rule on its board. -/
theorem rules_admitted :
    (runWorld 100 (world admissions [])).L.rules.map Prod.fst = rhoRules.map Prod.fst := by
  decide +kernel

/-- **A COMM step is accepted.** -/
theorem comm_accepted :
    (stepClaim "core-comm" coreComm .zero coreCommStep).verdict rhoTable rhoTable_determined = true := by
  decide +kernel

/-- **A rearrangement is accepted up to structural congruence**: input first, then a swap node. -/
theorem rearranged_accepted :
    (stepClaim "swapped-redex" coreCommSwapped .zero swappedStep).verdict rhoTable
      rhoTable_determined = true := by
  decide +kernel

/-- **…and only up to structural congruence**: without the swap node it is refused. -/
theorem rearrangement_needs_congruence :
    (stepClaim "swapped-redex-no-swap" coreCommSwapped .zero swappedNoSwap).verdict rhoTable
      rhoTable_determined = false := by
  decide +kernel

/-- **A forged step is refused**: COMM between different channels, by name reflexivity. -/
theorem forged_channels_refused :
    (stepClaim "forged-channels" mismatched .zero forgedMismatch).verdict rhoTable
      rhoTable_determined = false := by
  decide +kernel

/-- **The hand-written world**: exactly the two genuine steps of its ten claims are accepted. -/
theorem hand_world : (runWorld 1000 (rhoWorld handClaims)).T = ["core-comm", "swapped-redex"] := by
  decide +kernel

theorem coreComm_sealed : sealedP 0 coreComm = true := by decide

theorem zero_sealed : sealedP 0 (.zero : Process) = true := rfl

/-- **The accepted COMM is a step of the in-tree closed rho GSLT**: the kernel's verdict, through
`verdict_sound` and `step_iff`. -/
theorem comm_steps_in_reference :
    rhoLanguageDefGSLT.Step (closedProc coreComm coreComm_sealed) (closedProc .zero zero_sealed) := by
  have acc := comm_accepted
  obtain ⟨hs, g, hh, hg, d⟩ := verdict_sound acc
  have hs_eq : hs = [givenTm (procT coreComm), givenTm (nameT at0), givenTm nilT,
      givenTm (absT (procT (.drop (.bound 0))))] := by
    have : (stepClaim "core-comm" coreComm .zero coreCommStep).citedHypotheses =
        some [givenTm (procT coreComm), givenTm (nameT at0), givenTm nilT,
          givenTm (absT (procT (.drop (.bound 0))))] := by
      decide +kernel
    rw [this] at hh
    exact (Option.some.inj hh).symm
  have g_eq : g = stepT (procT coreComm) (procT .zero) := by
    have : (stepClaim "core-comm" coreComm .zero coreCommStep).goal =
        some (stepT (procT coreComm) (procT .zero)) := by
      decide +kernel
    rw [this] at hg
    exact (Option.some.inj hg).symm
  subst hs_eq g_eq
  refine (step_iff coreComm_sealed zero_sealed).mp ⟨_, ?_, d⟩
  intro h m
  simp only [List.mem_cons, List.not_mem_nil, or_false] at m
  rcases m with rfl | rfl | rfl | rfl <;> exact ⟨_, rfl⟩

/-- **Sealing is needed**: on `*(@*y)` the kernel's substitution and the paper's differ. -/
theorem alias_differs :
    substT (commPairs nilT) (openT (procT (.drop (.quote (.drop (.bound 0))))) holeT) =
        procT (.drop (.quote .zero)) ∧
      substitute .zero 0 (.drop (.quote (.drop (.bound 0)))) = .zero ∧
      sealedP 1 (.drop (.quote (.drop (.bound 0)))) = false :=
  ⟨by decide, rfl, rfl⟩

/-! ## Axioms of the headline theorems -/

#print axioms sc_iff
#print axioms sc_iff_equations
#print axioms ne_iff
#print axioms subst_iff
#print axioms step_iff
#print axioms step_raw_sound
#print axioms run_iff
#print axioms accepts_iff_derivG
#print axioms accepts_step_iff
#print axioms good_of_derivable
#print axioms sc_complete
#print axioms step_complete
#print axioms run_complete
#print axioms comm_steps_in_reference
#print axioms hand_world

end Mettapedia.Logic.TierZero.Adequacy.Rho.Controls
