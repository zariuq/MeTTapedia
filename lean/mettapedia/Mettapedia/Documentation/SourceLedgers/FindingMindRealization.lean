module

public import Mettapedia.Documentation.SourceLedgers.FindingMind

/-!
# Finding Mind Chapters 24–26 source-obligation ledger (Realization)

Companion ledger to `FindingMind.lean` covering Draft-34 Chapters 24–26:
- Chapter 24 (`FindingMind/draft34/src/TheTurn/turn_real_ch01.tex`):
  *The Store Is the Denotation* (8 numbered environments).
- Chapter 25 (`FindingMind/draft34/src/TheTurn/turn_real_ch02.tex`):
  *Names Without Names: Combinators and the Matrix Machine* (12 numbered environments).
- Chapter 26 (`FindingMind/draft34/src/TheTurn/turn_real_ch03.tex`):
  *What the Machine Prices* (2 numbered environments).

Core rho-combinator theorems (`defect`, succinctness / exponential blowup vs
linear reflective encoding, multiset structural congruence, name-growth and
strong-normalization axes) are formalized in
`Mettapedia/Languages/ProcessCalculi/RhoCombinators/`. RSpace
polarity-homogeneous key-wise tables with eager zip, resource bisimilarity,
Fock creation/annihilation transfer operators, hash-cons intern tables, and
layer-width coordinate equivalences remain honestly recorded as open.
-/

@[expose] public section

namespace Mettapedia.Documentation.SourceLedgers.FindingMindRealization

open Mettapedia.Documentation.SourceLedgers.FindingMind

set_option autoImplicit false

/-- Publication revision supplying Draft-34 Chapters 24–26. -/
def sourceRevision : String := "816ff1b0c21ed3fa97b4ed88d80865715ff3b6e7"

/-- SHA-256 of the pinned Draft-34 compiled PDF. -/
def sourcePdfSha256 : String :=
  "db60c4968b32be844d43afeef2de9a8b09769a7002add16cbcc7c3eff49ab755"

/-- Recorded numbered-obligation counts across Chapters 24–26. -/
def chapterObligationCount : List (Nat × Nat) := [(24, 8), (25, 12), (26, 2)]

/-! ## Chapter 24: The Store Is the Denotation (`turn_real_ch01.tex`) -/

def chapter24 : List Obligation :=
  [ { chapter := 24, citation := "Definition 24.1"
      statement := "Tables: finite partial maps from content-addressed names "
        ++ "(quoted processes) to polarity-homogeneous multisets of produce "
        ++ "payloads (+) or consume continuations (-), never a mixture. "
        ++ "(§24.2, L47-L55, rs:def:table)"
      sourceProves := false
      construction := "Related flat prime-process bag quotient (not name-keyed "
        ++ "polarity-homogeneous RSpace tables): "
        ++ "Languages/ProcessCalculi/RhoCalculus/CanonicalBag.lean "
        ++ "(quotientEquiv / append / empty)"
      provedTheorem := "", instanceWitness := "", negativeControl := ""
      audited := true
      standing := .openHere }
  , { chapter := 24, citation := "Definition 24.2"
      statement := "The RSpace denotation: [[0]] = empty, [[P | Q]] = [[P]] ⊎_k [[Q]] "
        ++ "(key-wise multiset union), singleton produce/consume bags at [[x]], "
        ++ "and drop/quote clauses. (§24.2, L57-L70, rs:def:rspace)"
      sourceProves := false
      construction := "", provedTheorem := "", instanceWitness := "", negativeControl := ""
      audited := true
      standing := .openHere }
  , { chapter := 24, citation := "Proposition 24.1"
      statement := "Exact homomorphism: [[-]] is a commutative monoid "
        ++ "homomorphism from parallel composition into RSpace tables, so "
        ++ "parallel structural congruence holds as literal table equality and "
        ++ "P ≡ Q implies [[P]] = [[Q]]. (§24.2, L72-L77, rs:prop:hom)"
      sourceProves := true
      construction := "Related flat prime-bag monoid quotient (not key-wise "
        ++ "polarity-homogeneous RSpace tables): "
        ++ "Languages/ProcessCalculi/RhoCalculus/CanonicalBag.lean "
        ++ "(fromProcess_eq_iff / append_assoc / append_comm / append_empty)"
      provedTheorem := "", instanceWitness := "", negativeControl := ""
      audited := true
      standing := .openHere }
  , { chapter := 24, citation := "Definition 24.3"
      statement := "Eager reaction (the zip): colliding produce- and "
        ++ "consume-bags at key x choose underlying lists, zip matched pairs "
        ++ "by (y_i)P_i · Q_i = P_i{@Q_i/y_i}, merge results by ⊎_k, and "
        ++ "leave |m - n| unmatched items homogeneous at x. "
        ++ "(§24.2, L96-L104, rs:def:zip)"
      sourceProves := false
      construction := "", provedTheorem := "", instanceWitness := "", negativeControl := ""
      audited := true
      standing := .openHere }
  , { chapter := 24, citation := "Remark 24.1"
      statement := "Store monad plus zip: the table functor carries a monad "
        ++ "structure and RSpace adds eager reaction as a Turi-Plotkin "
        ++ "distributive law / bialgebra. (§24.2, L115-L124, rs:rmk:bialgebra)"
      sourceProves := false
      construction := "Related general Turi-Plotkin bialgebra / distributive-law "
        ++ "machinery (not instantiated on RSpace tables + eager zip): "
        ++ "CategoryTheory/CoalgebraMonadBialgebra.lean and "
        ++ "CategoryTheory/CoalgebraMonadDistributive.lean"
      provedTheorem := "", instanceWitness := "", negativeControl := ""
      audited := true
      standing := .openHere }
  , { chapter := 24, citation := "Definition 24.4"
      statement := "Resource bisimilarity: coalgebraic bisimilarity on tables "
        ++ "(same keys, same multiplicities at each key, matching successors "
        ++ "under eager reaction), refining context bisimilarity. "
        ++ "(§24.3, L139-L145, rs:def:resbis)"
      sourceProves := false
      construction := "Related flat canonical-bag partner coalgebra (not "
        ++ "key-wise RSpace resource bisimilarity): "
        ++ "Languages/ProcessCalculi/RhoCalculus/CanonicalPartnerCoalgebra.lean "
        ++ "(coalgebra / coalgebra_readout / quotient_public_readout)"
      provedTheorem := "", instanceWitness := "", negativeControl := ""
      audited := true
      standing := .openHere }
  , { chapter := 24, citation := "Remark 24.2"
      statement := "What the formal model does not cover: formal denotation "
        ++ "covers only monadic single-channel input without joins, spatial "
        ++ "pattern matching, persistence, or non-consuming reads. "
        ++ "(§24.3, L169-L178, rs:rmk:gap)"
      sourceProves := false
      construction := "Respected by this ledger: Definitions 24.1–24.4 and "
        ++ "Proposition 24.1 stay explicitly open and are never conflated "
        ++ "with joins, spatial patterns, or flat CanonicalBag results"
      provedTheorem := "", instanceWitness := "", negativeControl := ""
      audited := true
      standing := .respectedHere }
  , { chapter := 24, citation := "Remark 24.3"
      statement := "Epistemic audit of Chapter 24 claims distinguishing "
        ++ "implemented store features from formally stated proofs and "
        ++ "sketches. (§24.5, L288-L298, rs:rmk:claims)"
      sourceProves := false
      construction := "Respected by this ledger: all unformalized RSpace "
        ++ "denotation and eager-zip claims remain recorded as openHere"
      provedTheorem := "", instanceWitness := "", negativeControl := ""
      audited := true
      standing := .respectedHere }
  ]

/-! ## Chapter 25: Names Without Names (`turn_real_ch02.tex`) -/

def chapter25 : List Obligation :=
  [ { chapter := 25, citation := "Proposition 25.1"
      statement := "The defect: if drop and the destructor ev coincide as one "
        ++ "constructor and *@p = p, then for all P, Q, Q | m(@Q, @P) -> P. "
        ++ "(§25.2, L82-L86, cb:prop:defect)"
      sourceProves := true
      construction := "Languages/ProcessCalculi/RhoCombinators/Basic.lean: "
        ++ "DefectCong (adding dropQuote : DefectCong (ev q) q) and StepMinus"
      provedTheorem := "Languages/ProcessCalculi/RhoCombinators/Basic.lean: "
        ++ "defect (StepMinus DefectCong (par q (mm q p)) p for all p, q)"
      instanceWitness := "Languages/ProcessCalculi/RhoCombinators/Basic.lean: "
        ++ "DefectCong.dropQuote / defect"
      negativeControl := "Languages/ProcessCalculi/RhoCombinators/Inertness.lean: "
        ++ "hasMatchingPair_of_step and CostNotSaturated.lean: discarder_inert "
        ++ "(under plain Cong without dropQuote, unmatched terms cannot fire)"
      audited := true
      standing := .provedHere }
  , { chapter := 25, citation := "Proposition 25.2"
      statement := "Succinctness: on an explicit depth-d nested-input family, "
        ++ "Yoshida's distributed elimination produces (3^(d-1)+1)/2 atoms "
        ++ "where reflective encoding produces 3d+1; the two-phase translation "
        ++ "of P has O(|P|) atoms. (§25.2, L123-L128, cb:prop:blowup)"
      sourceProves := false
      construction := "Languages/ProcessCalculi/RhoCombinators/{Blowup,"
        ++ "Translation,EncodingLinearity}.lean"
      provedTheorem := "Languages/ProcessCalculi/RhoCombinators/Blowup.lean: "
        ++ "two_mul_distributedAtoms / distributedAtoms_ge / "
        ++ "reflective_lt_distributed; "
        ++ "Languages/ProcessCalculi/RhoCombinators/Translation.lean: "
        ++ "size_nestedInputs / storedAtoms_translate_le / "
        ++ "translation_linear_distribution_exponential; "
        ++ "Languages/ProcessCalculi/RhoCombinators/EncodingLinearity.lean: "
        ++ "encodeOutputSubjectInput_linear / encodeQuotedOccurrenceInput_linear"
      instanceWitness := "Languages/ProcessCalculi/RhoCombinators/Translation.lean: "
        ++ "atomCount_translate_nestedInputs / storedAtoms_translate_nestedInputs"
      negativeControl := "Languages/ProcessCalculi/RhoCombinators/Blowup.lean: "
        ++ "no_separation_below_crossover (separation requires depth d >= 3)"
      audited := true
      standing := .provedHere }
  , { chapter := 25, citation := "Definition 25.1"
      statement := "Species (head symbol + arity-matched tuple of names), "
        ++ "state as finite occupation vector gamma : Spec -> N, and state "
        ++ "space as the free module / free commutative algebra generated by "
        ++ "species. (§25.3, L185-L193, cb:def:species)"
      sourceProves := false
      construction := "Languages/ProcessCalculi/RhoCombinators/SoupInstance.lean "
        ++ "(combSoup_components / cong_iff_components_via_soup) and "
        ++ "Occupancy.lean (Shape / Occ) formalize finite atomic component "
        ++ "multisets; the free-module / Fock monomial algebra is not yet "
        ++ "formalized"
      provedTheorem := "", instanceWitness := "", negativeControl := ""
      audited := true
      standing := .constructedHere }
  , { chapter := 25, citation := "Principle 25.1"
      statement := "Structural congruence is free: ACU of parallel composition "
        ++ "is the multiset algebra; *@p = p and @*a = a are discharged once "
        ++ "at interning time with no run-time cost. "
        ++ "(§25.3, L195-L201, cb:prin:free)"
      sourceProves := false
      construction := "Languages/ProcessCalculi/RhoCombinators/SoupInstance.lean "
        ++ "(cong_iff_soupCong / cong_iff_components_via_soup) and "
        ++ "NameGrowth.lean (cong_iff_components) prove the ACU multiset "
        ++ "characterization; the intern-table cost claim for *@p/@*a remains open"
      provedTheorem := "Languages/ProcessCalculi/RhoCombinators/NameGrowth.lean: "
        ++ "cong_iff_components; SoupInstance.lean: cong_iff_components_via_soup"
      instanceWitness := "", negativeControl := ""
      audited := true
      standing := .constructedHere }
  , { chapter := 25, citation := "Definition 25.2"
      statement := "The rule operator in creation/annihilation operators "
        ++ "a^dagger_sigma, a_sigma and schematic transfer operator "
        ++ "T = sum_r H_r. (§25.3, L210-L217, cb:def:operator)"
      sourceProves := false
      construction := "Related complex unitary/isometric transfer operator "
        ++ "(not combinatorial Fock creation/annihilation operators on "
        ++ "rho combinators): GSLT/Amplitude/TransferOperator.lean (overlap / "
        ++ "overlap_eq)"
      provedTheorem := "", instanceWitness := "", negativeControl := ""
      audited := true
      standing := .openHere }
  , { chapter := 25, citation := "Proposition 25.3"
      statement := "Matrix elements <gamma' | T | gamma> count distinct rule "
        ++ "instances carrying gamma to gamma', given by the mass-action "
        ++ "product of premise multiplicities. (§25.3, L219-L224, cb:prop:massaction)"
      sourceProves := false
      construction := "", provedTheorem := "", instanceWitness := "", negativeControl := ""
      audited := true
      standing := .openHere }
  , { chapter := 25, citation := "Definition 25.3"
      statement := "The intern table realizing the name set as a bijection "
        ++ "between integers and canonical component multisets (quote = "
        ++ "hash-cons encode, drop = table read decode). "
        ++ "(§25.3, L246-L251, cb:def:intern)"
      sourceProves := false
      construction := "", provedTheorem := "", instanceWitness := "", negativeControl := ""
      audited := true
      standing := .openHere }
  , { chapter := 25, citation := "Theorem 25.1"
      statement := "The lattice classifies the matrix: (i) constructor axis "
        ++ "S = empty gives finite reachable species, else free S-algebra; "
        ++ "(ii) destructor axis (no ev) gives nilpotency/termination; "
        ++ "(iii) third finiteness axis. (§25.3, L253-L268, cb:thm:three)"
      sourceProves := false
      construction := "Operational lattice axes are proved in "
        ++ "Languages/ProcessCalculi/RhoCombinators/Basic.lean "
        ++ "(noNameCreation / constructor_creates_name), Occupancy.lean "
        ++ "(RuleClosed / openerPoint_ruleClosed / brokenPoint_not_ruleClosed), "
        ++ "Termination.lean (weight_lt_of_step / chain_length_le_weight / "
        ++ "opener_unbounds / duplicationFreeStart_cycles / "
        ++ "duplicationFreeStart_not_accessible), and NameGrowth.lean "
        ++ "(growth_is_exponential_in_atom_count / buildPar_name_grows); "
        ++ "matrix/Fock-operator nilpotency phrasing awaits Definition 25.2"
      provedTheorem := "Languages/ProcessCalculi/RhoCombinators/Basic.lean: "
        ++ "noNameCreation; Termination.lean: chain_length_le_weight / "
        ++ "duplicationFreeStart_not_accessible"
      instanceWitness := "", negativeControl := ""
      audited := true
      standing := .constructedHere }
  , { chapter := 25, citation := "Remark 25.1"
      statement := "One atom (ev), three characterizations: carrier of Turing "
        ++ "power (strong normalization without it), unique breaker of the "
        ++ "grading, and unique rule whose operator cannot be written "
        ++ "schematically in advance. (§25.3, L279-L289, cb:rmk:evthrice)"
      sourceProves := false
      construction := "First two characterizations proved in "
        ++ "Languages/ProcessCalculi/RhoCombinators/Termination.lean "
        ++ "(chain_length_le_weight / opener_unbounds / "
        ++ "duplicationFreeStart_not_accessible); third (non-schematic matrix "
        ++ "operator) awaits Definition 25.2"
      provedTheorem := "", instanceWitness := "", negativeControl := ""
      audited := true
      standing := .constructedHere }
  , { chapter := 25, citation := "Principle 25.2"
      statement := "Reflection is an intern table: decode is a table lookup "
        ++ "and bulk copy; constructors are concurrent hash-cons "
        ++ "insert-or-get primitives. (§25.4, L317-L329, cb:prin:reflection)"
      sourceProves := false
      construction := "", provedTheorem := "", instanceWitness := "", negativeControl := ""
      audited := true
      standing := .openHere }
  , { chapter := 25, citation := "Principle 25.3"
      statement := "The width thesis: accelerator speedup equals the mean "
        ++ "width of reduction and nothing else (falsifiable empirical thesis). "
        ++ "(§25.5, L355-L362, cb:prin:width)"
      sourceProves := false
      construction := "", provedTheorem := "", instanceWitness := "", negativeControl := ""
      audited := true
      standing := .openHere }
  , { chapter := 25, citation := "Remark 25.2"
      statement := "What is nascent, stated directly: no store-backed matrix "
        ++ "machine, no browser build, partial erection coverage, graphics "
        ++ "dependency discrepancy. (§25.6, L406-L417, cb:rmk:nascent)"
      sourceProves := false
      construction := "Respected by this ledger: all unbuilt matrix-machine "
        ++ "and intern-table claims stay explicitly openHere"
      provedTheorem := "", instanceWitness := "", negativeControl := ""
      audited := true
      standing := .respectedHere }
  ]

/-! ## Chapter 26: What the Machine Prices (`turn_real_ch03.tex`) -/

def chapter26 : List Obligation :=
  [ { chapter := 26, citation := "Remark 26.1"
      statement := "Two ledgers, one quantity: the cost monad charges per "
        ++ "event and the width thesis prices per parallel layer (coordinate "
        ++ "change between store and matrix). (§26.2, L45-L56, pr:rmk:ledgers)"
      sourceProves := false
      construction := "Related congruence-invariant non-saturated atom count "
        ++ "(not an event-cost vs layer-width coordinate theorem): "
        ++ "Languages/ProcessCalculi/RhoCombinators/CostNotSaturated.lean "
        ++ "(cost_not_saturated / no_cost_classifier / "
        ++ "atomCount_congruence_invariant)"
      provedTheorem := "", instanceWitness := "", negativeControl := ""
      audited := true
      standing := .openHere }
  , { chapter := 26, citation := "Remark 26.2"
      statement := "Part-level epistemic audit of Chapters 24–26 claims "
        ++ "(including step soundness: firing a maximal independent set per "
        ++ "step counts causal depth). (§26.5, L174-L183, pr:rmk:claims)"
      sourceProves := false
      construction := "Respected by this ledger: maximal-independent-set "
        ++ "foundations exist in GSLT/Amplitude/Contention.lean "
        ++ "(IsMaximalMatching / isMaximalMatching_iff), while step soundness "
        ++ "for causal depth is not yet formalized and remains open if "
        ++ "promoted to a theorem obligation"
      provedTheorem := "", instanceWitness := "", negativeControl := ""
      audited := true
      standing := .respectedHere }
  ]

/-- Combined Realization ledger (Chapters 24–26, 22 rows). -/
def ledger : List Obligation := chapter24 ++ chapter25 ++ chapter26

theorem ledger_integrity : ledger.all rowIntegrity = true := by decide +kernel

def entered : Nat := ledger.length

theorem entered_eq : entered = 22 := by decide +kernel

def countBy (st : Standing) : Nat :=
  (ledger.filter (fun row => row.standing == st)).length

theorem standing_tally :
    countBy .provedHere = 2 ∧ countBy .constructedHere = 4
      ∧ countBy .refutedHere = 0 ∧ countBy .respectedHere = 4
      ∧ countBy .openHere = 12 := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel⟩

theorem tally_is_total :
    countBy .provedHere + countBy .constructedHere + countBy .refutedHere
      + countBy .observedHere + countBy .respectedHere + countBy .openHere
      = entered := by decide +kernel

end Mettapedia.Documentation.SourceLedgers.FindingMindRealization
