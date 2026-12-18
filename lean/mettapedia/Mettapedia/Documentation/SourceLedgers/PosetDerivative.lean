module

public import Mettapedia.Documentation.SourceLedgers.FindingMind

/-!
# Poset-Derivative on Rho Combinators source-obligation ledger

Companion ledger covering the standalone paper
`poset-derivative/derivative-on-rho-combinators.tex` (commit
`19e2d833931e847200af96caa1245ef1c09703af`, 2026-12-01).

All eight numbered environments (`theorem`, `proposition`, `lemma`,
`corollary`, `definition`, `example`, `finding`, `remark`) share a single
`[section]` counter, yielding 30 numbered entries (`2.1` through `6.7`,
including `Finding 5.4`, `5.5`, `6.2`, and `6.5`).

Only the underlying 13-shape rho-combinator calculus (`Comb`, `Shape`, forward
translation) exists in `Mettapedia/Languages/ProcessCalculi/RhoCombinators/`.
None of the `RC+` distributive process semiring, demotion poset, Leibniz
derivation `D`, nilpotency/covariance proofs, decoding `⟦-⟧`, or bounded
high-watermark relay protocol findings is formalized in Lean yet; all 30 rows
are therefore honestly recorded as `openHere`.
-/

@[expose] public section

namespace Mettapedia.Documentation.SourceLedgers.PosetDerivative

open Mettapedia.Documentation.SourceLedgers.FindingMind

set_option autoImplicit false

/-- Publication revision supplying `derivative-on-rho-combinators.tex`. -/
def sourceRevision : String := "19e2d833931e847200af96caa1245ef1c09703af"

/-- Source file inventoried by this module. -/
def sourceDocument : String := "poset-derivative/derivative-on-rho-combinators.tex"

/-- All 30 numbered obligations (shared `[section]` counter; `chapter` stores the section number). -/
def entries : List Obligation :=
  [ { chapter := 2, citation := "Definition 2.1"
      statement := "RC+: extends the rho-combinator process sort with "
        ++ "associative/commutative sum p + q, zero 0, absorbing p | 0 = 0, "
        ++ "and distributivity p | (q + r) = (p | q) + (p | r); normal form "
        ++ "sum_j n_j M_j of monomials. (§2.2, L192-L212, def:rcplus)"
      sourceProves := false
      construction := "Related base combinator syntax only (no additive "
        ++ "distributive process semiring RC+): "
        ++ "Languages/ProcessCalculi/RhoCombinators/Basic.lean (Comb)"
      provedTheorem := "", instanceWitness := "", negativeControl := ""
      audited := true, standing := .openHere }
  , { chapter := 2, citation := "Remark 2.2"
      statement := "Which summation this is (semantic clarification): "
        ++ "linear-time pre-execution choice (distributive law holds, unlike "
        ++ "pi-calculus guarded choice); keeps N-multiplicities without "
        ++ "idempotence. (§2.2, L220-L238, rem:whichsum)"
      sourceProves := false
      construction := "", provedTheorem := "", instanceWitness := "", negativeControl := ""
      audited := true, standing := .openHere }
  , { chapter := 2, citation := "Remark 2.3"
      statement := "Sums and quotation (well-formedness constraint): no sum "
        ++ "on the name sort; D is defined so it never quotes a sum. "
        ++ "(§2.2, L240-L245)"
      sourceProves := false
      construction := "", provedTheorem := "", instanceWitness := "", negativeControl := ""
      audited := true, standing := .openHere }
  , { chapter := 2, citation := "Definition 2.4"
      statement := "The order on kinds: demotion partial order <= on the 13 "
        ++ "combinator kinds (m at bottom; bl, br, sy incomparable above m; "
        ++ "d, e, k, q, cons_| incomparable above the base; q < fw; etc.). "
        ++ "(§2.3, L253-L268, def:order)"
      sourceProves := false
      construction := "Related kind enumeration only (no demotion poset or "
        ++ "height function): "
        ++ "Languages/ProcessCalculi/RhoCombinators/Occupancy.lean (Shape)"
      provedTheorem := "", instanceWitness := "", negativeControl := ""
      audited := true, standing := .openHere }
  , { chapter := 2, citation := "Remark 2.5"
      statement := "What is read off and what is assumed: audits which edges "
        ++ "of <= come from rho-combinators draft 3 vs are assumed "
        ++ "(bl, br, sy pairwise incomparable). (§2.3, L306-L316, rem:orderstatus)"
      sourceProves := false
      construction := "", provedTheorem := "", instanceWitness := "", negativeControl := ""
      audited := true, standing := .openHere }
  , { chapter := 3, citation := "Definition 3.1"
      statement := "Demotion of an atom: for atom alpha of kind kappa and "
        ++ "height h, delta(alpha) is the h-th parallel power of the sum of "
        ++ "positional-transfer lambda-products over kinds lambda covered by "
        ++ "kappa. (§3.1, L323-L354, def:Datom)"
      sourceProves := false
      construction := "", provedTheorem := "", instanceWitness := "", negativeControl := ""
      audited := true, standing := .openHere }
  , { chapter := 3, citation := "Remark 3.2"
      statement := "The multiplier is a number of copies: parallel composition "
        ++ "is multiplication in RC+, so h copies is a parallel power h rather "
        ++ "than a scalar coefficient. (§3.1, L356-L367, rem:copies)"
      sourceProves := false
      construction := "", provedTheorem := "", instanceWitness := "", negativeControl := ""
      audited := true, standing := .openHere }
  , { chapter := 3, citation := "Remark 3.3"
      statement := "Positional transfer is a convention (keeping the subject "
        ++ "so products form a choice about one message; notes alternative "
        ++ "definition-based demotion). (§3.1, L369-L379, rem:transfer)"
      sourceProves := false
      construction := "", provedTheorem := "", instanceWitness := "", negativeControl := ""
      audited := true, standing := .openHere }
  , { chapter := 3, citation := "Definition 3.4"
      statement := "The derivative D : RC+ -> RC+: unique Leibniz derivation "
        ++ "with D(nil) = 0, D(p | q) = (Dp | q) + (p | Dq), additive on +, "
        ++ "and D(alpha) = delta(alpha) + sum over argument positions i of "
        ++ "faults inside name i. (§3.1, L381-L398, def:D)"
      sourceProves := false
      construction := "", provedTheorem := "", instanceWitness := "", negativeControl := ""
      audited := true, standing := .openHere }
  , { chapter := 3, citation := "Proposition 3.5"
      statement := "Single-point mutants: D M is the finite weighted sum over "
        ++ "all positions pi of M and monomials N of delta of the atom at pi, "
        ++ "replacing that atom by N. (§3.2, L411-L417, prop:mutants)"
      sourceProves := true
      construction := "", provedTheorem := "", instanceWitness := "", negativeControl := ""
      audited := true, standing := .openHere }
  , { chapter := 3, citation := "Proposition 3.6"
      statement := "Nilpotency: for every monomial M there exists k with "
        ++ "D^k M = 0; for flat names with no stored processes, least k is "
        ++ "1 + sum_alpha T(hgt(alpha)) where T(1) = 1 and "
        ++ "T(h) = 1 + h * T(h - 1) (1, 3, 10, 41). (§3.2, L425-L432, prop:nilpotent)"
      sourceProves := true
      construction := "", provedTheorem := "", instanceWitness := "", negativeControl := ""
      audited := true, standing := .openHere }
  , { chapter := 3, citation := "Proposition 3.7"
      statement := "Covariance: for any permutation sigma of names extended "
        ++ "homomorphically to terms, D(sigma M) = sigma(D M). "
        ++ "(§3.2, L451-L455, prop:covariant)"
      sourceProves := true
      construction := "", provedTheorem := "", instanceWitness := "", negativeControl := ""
      audited := true, standing := .openHere }
  , { chapter := 3, citation := "Proposition 3.8"
      statement := "Faults split channels: a summand of D M arising from a "
        ++ "fault inside a name changes exactly one occurrence of that name, "
        ++ "leaving all other occurrences unchanged. (§3.2, L468-L472, prop:split)"
      sourceProves := false
      construction := "", provedTheorem := "", instanceWitness := "", negativeControl := ""
      audited := true, standing := .openHere }
  , { chapter := 3, citation := "Remark 3.9"
      statement := "Relation to the simultaneous derivative: D is a derivation, "
        ++ "so exp(tD) is multiplicative and D generates the simultaneous "
        ++ "decay flow to first order. (§3.2, L478-L482)"
      sourceProves := false
      construction := "", provedTheorem := "", instanceWitness := "", negativeControl := ""
      audited := true, standing := .openHere }
  , { chapter := 3, citation := "Remark 3.10"
      statement := "Multiplicities as rates: D(alpha^n) = n * alpha^(n-1) | D(alpha) "
        ++ "makes D the generator of a continuous-time mass-action fault "
        ++ "process exp(tD) M. (§3.2, L484-L492, rem:rates)"
      sourceProves := false
      construction := "", provedTheorem := "", instanceWitness := "", negativeControl := ""
      audited := true, standing := .openHere }
  , { chapter := 3, citation := "Definition 3.11"
      statement := "Loss and duplication adversary operators for a message "
        ++ "atom mu = m(a, v): Loss_mu := d/dmu and Dup_mu := mu^2 * d/dmu "
        ++ "in N[A]. (§3.3, L499-L508, def:adversary)"
      sourceProves := false
      construction := "", provedTheorem := "", instanceWitness := "", negativeControl := ""
      audited := true, standing := .openHere }
  , { chapter := 4, citation := "Definition 4.1"
      statement := "Decoding [[-]] from RC+ monomials back to rho processes "
        ++ "(atom-by-atom inverse of combinator encoding). "
        ++ "(§4.2, L563-L586, def:dec)"
      sourceProves := false
      construction := "Related forward rho-to-Comb translation only (no "
        ++ "inverse Comb-to-rho decoding): "
        ++ "Languages/ProcessCalculi/RhoCombinators/Translation.lean"
      provedTheorem := "", instanceWitness := "", negativeControl := ""
      audited := true, standing := .openHere }
  , { chapter := 4, citation := "Definition 4.2"
      statement := "The derivative of a rho process: D P := [[D [P]]]. "
        ++ "(§4.2, L597-L600, def:DP)"
      sourceProves := false
      construction := "", provedTheorem := "", instanceWitness := "", negativeControl := ""
      audited := true, standing := .openHere }
  , { chapter := 5, citation := "Definition 5.1"
      statement := "Bounded high-watermark relay HW(xs, xt) with N >= 1 "
        ++ "sequence numbers and K >= N unpacker capacity. "
        ++ "(§5.2, L625-L646, def:hw)"
      sourceProves := false
      construction := "Related 1-step forwarder bound only (not the K-capacity "
        ++ "N-stage high-watermark protocol HW): "
        ++ "Languages/ProcessCalculi/RhoCombinators/Termination.lean (relay_bounded)"
      provedTheorem := "", instanceWitness := "", negativeControl := ""
      audited := true, standing := .openHere }
  , { chapter := 5, citation := "Remark 5.2"
      statement := "What is bounded and what is assumed: N messages, K "
        ++ "unpacks, shared sequence names, adversary acts only on xs without "
        ++ "forging acknowledgements. (§5.2, L656-L664, rem:assumptions)"
      sourceProves := false
      construction := "", provedTheorem := "", instanceWitness := "", negativeControl := ""
      audited := true, standing := .openHere }
  , { chapter := 5, citation := "Definition 5.3"
      statement := "Protocol classifications: safe (emitted sequence on xt is "
        ++ "a prefix of D_1..D_N), live (every maximal run emits all), intact "
        ++ "(safe and live), may stall, always stalls. (§5.3, L671-L677)"
      sourceProves := false
      construction := "", provedTheorem := "", instanceWitness := "", negativeControl := ""
      audited := true, standing := .openHere }
  , { chapter := 5, citation := "Finding 5.4"
      statement := "Computational finding (K = 3, N = 2): [P] | [HW] | [Q] is "
        ++ "intact with 4,645-state reduction graph; f1r3comb runs under 8 "
        ++ "scheduler seeds reach quiescence with 9 residual atoms. "
        ++ "(§5.4, L713-L723, find:intact)"
      sourceProves := false
      construction := "", provedTheorem := "", instanceWitness := "", negativeControl := ""
      audited := true, standing := .openHere }
  , { chapter := 5, citation := "Finding 5.5"
      statement := "Computational finding (K = 3, N = 2 adversary table): "
        ++ "packet loss stalls safely; single/both duplications stay intact; "
        ++ "double duplication of packet 1 is safe and may stall. "
        ++ "(§5.4, L725-L745, find:adversary)"
      sourceProves := false
      construction := "", provedTheorem := "", instanceWitness := "", negativeControl := ""
      audited := true, standing := .openHere }
  , { chapter := 6, citation := "Remark 6.1"
      statement := "The genericity assumption can fail: if names are adjacent "
        ++ "under decay (e.g., unary numerals), a name fault cross-wires "
        ++ "sequence numbers. (§6.1, L768-L776, rem:generic)"
      sourceProves := false
      construction := "", provedTheorem := "", instanceWitness := "", negativeControl := ""
      audited := true, standing := .openHere }
  , { chapter := 6, citation := "Finding 6.2"
      statement := "Exhaustive exploration of all 353 single-fault summands "
        ++ "of D HW (277 atom demotions + 76 name faults): 58 intact, 156 may "
        ++ "stall, 139 always stall, 0 unsafe. (§6.2, L785-L801, find:dhw)"
      sourceProves := false
      construction := "", provedTheorem := "", instanceWitness := "", negativeControl := ""
      audited := true, standing := .openHere }
  , { chapter := 6, citation := "Remark 6.3"
      statement := "Without the multiplier power in delta(alpha), D HW yields "
        ++ "171 summands (30 intact, 72 may stall, 69 always stall, 0 unsafe) "
        ++ "with identical safety classes. (§6.2, L823-L829, rem:nocopies)"
      sourceProves := false
      construction := "", provedTheorem := "", instanceWitness := "", negativeControl := ""
      audited := true, standing := .openHere }
  , { chapter := 6, citation := "Example 6.4"
      statement := "Four decoded single-fault summands read back by [[-]] "
        ++ "into concrete rho-calculus protocol bugs. (§6.2, L831-L850)"
      sourceProves := false
      construction := "", provedTheorem := "", instanceWitness := "", negativeControl := ""
      audited := true, standing := .openHere }
  , { chapter := 6, citation := "Finding 6.5"
      statement := "Two faults D^2 [HW]: 124,599 ordered pairs with distinct "
        ++ "fresh faulted names; uniform random sample of 1,200 distinct "
        ++ "double faults yields 29 intact, 232 may stall, 939 always stall, "
        ++ "0 unsafe. (§6.3, L885-L891, find:d2)"
      sourceProves := false
      construction := "", provedTheorem := "", instanceWitness := "", negativeControl := ""
      audited := true, standing := .openHere }
  , { chapter := 6, citation := "Example 6.6"
      statement := "An unsafe double-fault pair inside stored body I_1 of "
        ++ "stage 1 (sy -> m^2 and dd -> sy | N) delivering an unauthenticated "
        ++ "value. (§6.3, L895-L917, ex:unsafe)"
      sourceProves := false
      construction := "", provedTheorem := "", instanceWitness := "", negativeControl := ""
      audited := true, standing := .openHere }
  , { chapter := 6, citation := "Remark 6.7"
      statement := "Coincident faulted names yield 1 unsafe pair in 1,200 "
        ++ "(6 without multiplier), witnessing failure of genericity "
        ++ "(Remark 6.1) and channel splitting (Proposition 3.8). "
        ++ "(§6.3, L926-L934)"
      sourceProves := false
      construction := "", provedTheorem := "", instanceWitness := "", negativeControl := ""
      audited := true, standing := .openHere }
  ]

/-- The Poset-Derivative ledger (30 rows). -/
def ledger : List Obligation := entries

theorem ledger_integrity : ledger.all rowIntegrity = true := by decide +kernel

def entered : Nat := ledger.length

theorem entered_eq : entered = 30 := by decide +kernel

def countBy (st : Standing) : Nat :=
  (ledger.filter (fun row => row.standing == st)).length

theorem standing_tally :
    countBy .provedHere = 0 ∧ countBy .constructedHere = 0
      ∧ countBy .refutedHere = 0 ∧ countBy .respectedHere = 0
      ∧ countBy .openHere = 30 := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel⟩

theorem tally_is_total :
    countBy .provedHere + countBy .constructedHere + countBy .refutedHere
      + countBy .observedHere + countBy .respectedHere + countBy .openHere
      = entered := by decide +kernel

end Mettapedia.Documentation.SourceLedgers.PosetDerivative
