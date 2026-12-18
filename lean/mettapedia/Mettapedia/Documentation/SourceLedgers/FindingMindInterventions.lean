module

public import Mettapedia.Documentation.SourceLedgers.FindingMind

/-!
# Finding Mind Chapter 15 source-obligation ledger (Interventions at the Cut)

Companion ledger to `FindingMind.lean` covering Draft-34 Chapter 15
(`FindingMind/draft34/src/TheTurn/turn_gslt_ch13.tex`, 21 numbered environments:
7 definitions, 5 propositions, 1 principle, 1 observation, 1 lemma, 3 theorems,
2 remarks, and 1 corollary).

Discrete finite-domain Causal Bayesian Network machinery (truncated
factorization, Pearl's three do-calculus rules, regime-model soundness,
back-door/front-door, and identification) is formalized in
`Mettapedia/GSLT/Causality/DoCalculus/`. The rho-calculus `do(C) in P`
membrane calculus, flat lowering, ancilla-race gadget `[[M]]`, and
exogenous-record replay counterfactuals remain honestly recorded as open.
-/

@[expose] public section

namespace Mettapedia.Documentation.SourceLedgers.FindingMindInterventions

open Mettapedia.Documentation.SourceLedgers.FindingMind

set_option autoImplicit false

/-- Publication revision supplying Draft-34 Chapter 15. -/
def sourceRevision : String := "816ff1b0c21ed3fa97b4ed88d80865715ff3b6e7"

/-- SHA-256 of the pinned Draft-34 compiled PDF. -/
def sourcePdfSha256 : String :=
  "db60c4968b32be844d43afeef2de9a8b09769a7002add16cbcc7c3eff49ab755"

/-- Source file inventoried by this module. -/
def sourceDocument : String := "FindingMind/draft34/src/TheTurn/turn_gslt_ch13.tex"

/-- Chapter 15's 21 numbered obligations. -/
def chapter15 : List Obligation :=
  [ { chapter := 15, citation := "Definition 15.1"
      statement := "Causal Bayesian network M = (G, {P_i}) over finite domains "
        ++ "with joint product distribution Pr_M(v_1..v_n) = prod_i P_i(v_i | pa_i), "
        ++ "positivity, and truncated interventional factorization. "
        ++ "(§15.2, L53-L63, do:def:cbn)"
      sourceProves := false
      construction := "GSLT/Causality/DoCalculus/TruncatedFactorization.lean: "
        ++ "truncatedFactor / doFinset / surgeryPMF; "
        ++ "GSLT/Causality/DoCalculus/MultiIntervention.lean: "
        ++ "intervenedFinset_jointWeight_eq_truncatedWeight"
      provedTheorem := "GSLT/Causality/DoCalculus/TruncatedFactorization.lean: "
        ++ "truncatedWeight_none_eq_jointWeight / truncatedWeight_sum_eq_one / "
        ++ "surgeryPMF_apply_eq_truncatedWeight; "
        ++ "GSLT/Causality/DoCalculus/MultiIntervention.lean: "
        ++ "intervenedFinset_jointWeight_eq_truncatedWeight"
      instanceWitness := "GSLT/Causality/DoCalculus/RuleControls.lean: "
        ++ "chain_rule1_conditional_eq; "
        ++ "GSLT/Causality/DoCalculus/WeightReading.lean: front_door_of_cell_joint"
      negativeControl := "GSLT/Causality/DoCalculus/RuleControls.lean: "
        ++ "copy_rule1_conditional_ne / bow_rule2_conditional_ne"
      audited := true
      standing := .provedHere }
  , { chapter := 15, citation := "Definition 15.2"
      statement := "Semantic intervention at a receipt site r of P: replacing "
        ++ "the clause map psi_r : Cand(P, r) -> R with another such map "
        ++ "(hard = singleton indicator, set-valued = subset indicator, "
        ++ "soft = general). (§15.3, L82-L88, do:def:intervention)"
      sourceProves := false
      construction := "", provedTheorem := "", instanceWitness := "", negativeControl := ""
      audited := true
      standing := .openHere }
  , { chapter := 15, citation := "Proposition 15.1"
      statement := "Deterministic communication is intervention-transparent: at "
        ++ "a site with exactly one candidate, every intervention is either the "
        ++ "identity on the normalized dynamics or disables the site. "
        ++ "(§15.3, L90-L95, do:prop:transparent)"
      sourceProves := true
      construction := "", provedTheorem := "", instanceWitness := "", negativeControl := ""
      audited := true
      standing := .openHere }
  , { chapter := 15, citation := "Proposition 15.2"
      statement := "No hard intervention by context over R>=0: for a race r in P, "
        ++ "no rho context C[-] makes C[P] resolve r to a chosen candidate with "
        ++ "probability 1 under normalized R>=0 semantics unless C consumes "
        ++ "competing candidates in a prior race won with probability < 1. "
        ++ "(§15.3, L107-L113, do:prop:nocontext)"
      sourceProves := true
      construction := "Related finite 2-variable separation (not arbitrary rho "
        ++ "contexts or normalized R>=0 races): "
        ++ "GSLT/Dynamics/InterventionalValueBoundary.lean "
        ++ "(valueClampAlone_not_predictiveCodingIntervention)"
      provedTheorem := "", instanceWitness := "", negativeControl := ""
      audited := true
      standing := .openHere }
  , { chapter := 15, citation := "Principle 15.1"
      statement := "Interventions are metered because they are races: reading "
        ++ "the trace is free, whereas intervening via COMM is charged by the "
        ++ "ledger. (§15.3, L130-L134, do:prin:metered)"
      sourceProves := false
      construction := "", provedTheorem := "", instanceWitness := "", negativeControl := ""
      audited := true
      standing := .openHere }
  , { chapter := 15, citation := "Definition 15.3"
      statement := "The do(C) in P membrane syntax extending graded rho with "
        ++ "crisp/graded constraints C ::= y |= phi | y |= psi | C & C. "
        ++ "(§15.4, L149-L159, do:def:do)"
      sourceProves := false
      construction := "", provedTheorem := "", instanceWitness := "", negativeControl := ""
      audited := true
      standing := .openHere }
  , { chapter := 15, citation := "Definition 15.4"
      statement := "Membrane semantics: at a constrained receipt occurrence r, "
        ++ "multiply psi_r by the constraint evaluated under the candidate's "
        ++ "substitution and normalize within the contention component after "
        ++ "restriction. (§15.4, L167-L176, do:def:membrane)"
      sourceProves := false
      construction := "Related contention-component maximal-matching layer "
        ++ "(not do-membrane operational semantics): "
        ++ "GSLT/Amplitude/Contention.lean (conflict / IsMaximalMatching / "
        ++ "maximalMatchingEquiv)"
      provedTheorem := "", instanceWitness := "", negativeControl := ""
      audited := true
      standing := .openHere }
  , { chapter := 15, citation := "Definition 15.5"
      statement := "Lowering floor(do(C) in P) on flat scopes where every "
        ++ "constrained receipt is syntactically present on a literal or "
        ++ "new-bound channel, pushing constraints into receipt clauses and "
        ++ "erasing the membrane. (§15.4, L178-L184, do:def:lowering)"
      sourceProves := false
      construction := "", provedTheorem := "", instanceWitness := "", negativeControl := ""
      audited := true
      standing := .openHere }
  , { chapter := 15, citation := "Proposition 15.3"
      statement := "Lowering is exact on flat scopes (no drop *z at a position "
        ++ "that can come to contain a receipt): do(C) in P and its lowering "
        ++ "have the same weighted transition system, graded denotation, and "
        ++ "causal-history likelihoods. (§15.4, L186-L191, do:prop:lowering)"
      sourceProves := true
      construction := "", provedTheorem := "", instanceWitness := "", negativeControl := ""
      audited := true
      standing := .openHere }
  , { chapter := 15, citation := "Observation 15.1"
      statement := "Restrict, not override: the membrane multiplies the clause "
        ++ "by the constraint (allowing zero weight / waiting) rather than "
        ++ "forcing an override; coincides with Pearl's override on embedded "
        ++ "positive models. (§15.4, L204-L212, do:obs:restrict)"
      sourceProves := false
      construction := "", provedTheorem := "", instanceWitness := "", negativeControl := ""
      audited := true
      standing := .openHere }
  , { chapter := 15, citation := "Proposition 15.4"
      statement := "A compressed DNF constraint with pairwise exclusive guards "
        ++ "denotes a weight map on the fibre at y's site (and every weight map "
        ++ "is so denoted); nested membranes compose commutatively and "
        ++ "associatively with identity do(y |= top). "
        ++ "(§15.4, L214-L222, do:prop:dnf)"
      sourceProves := false
      construction := "GSLT/Weighting/ClauseNormalForm.lean (linearClause / "
        ++ "linearClause_eq_lookup / partition_of_lookup) proves the DNF "
        ++ "partition-lookup equivalence for linear clauses, and "
        ++ "GSLT/Causality/DoCalculus/MultiIntervention.lean "
        ++ "(do_then_do_comm_eq_union) proves commutative multi-intervention "
        ++ "composition on finite BNs; the do(C) in P membrane composition "
        ++ "theorem remains open"
      provedTheorem := "GSLT/Weighting/ClauseNormalForm.lean: "
        ++ "linearClause_eq_lookup / partition_of_lookup; "
        ++ "GSLT/Causality/DoCalculus/MultiIntervention.lean: "
        ++ "do_then_do_comm_eq_union"
      instanceWitness := "", negativeControl := ""
      audited := true
      standing := .constructedHere }
  , { chapter := 15, citation := "Definition 15.6"
      statement := "The ancilla-race gadget [[M]] encoding each CBN node V_i "
        ++ "as a rho join over parent channels and a fresh ancilla channel w_i "
        ++ "carrying domain D_i with a DNF probability-table clause. "
        ++ "(§15.5.1, L240-L259, do:def:gadget)"
      sourceProves := false
      construction := "Related 1-gate deterministic chain/collider bridge (not "
        ++ "the general finite-domain probabilistic ancilla-race rho gadget "
        ++ "[[M]]): GSLT/Causality/DoCalculus/RungBridge.lean "
        ++ "(chain / chain_plug_eq_surgery / chain_do_is_rung2)"
      provedTheorem := "", instanceWitness := "", negativeControl := ""
      audited := true
      standing := .openHere }
  , { chapter := 15, citation := "Lemma 15.1"
      statement := "Staging: in [[M]], every receipt is its own contention "
        ++ "component, each gadget fires exactly once, and the causal order of "
        ++ "every history is a linear extension of G. "
        ++ "(§15.5.1, L268-L272, do:lem:staging)"
      sourceProves := true
      construction := "Related abstract block-factorization of maximal "
        ++ "matchings (not staging of [[M]]): GSLT/Amplitude/Contention.lean "
        ++ "(isMaximalMatching_iff_blocks / maximalMatching_unique_iff)"
      provedTheorem := "", instanceWitness := "", negativeControl := ""
      audited := true
      standing := .openHere }
  , { chapter := 15, citation := "Theorem 15.1"
      statement := "Adequacy of the embedding: causal histories of [[M]] "
        ++ "reaching a normal form biject with assignments (v_1..v_n) on the "
        ++ "readout channels with history likelihood equal to Pr_M(v_1..v_n). "
        ++ "(§15.5.1, L280-L285, do:thm:adequacy)"
      sourceProves := true
      construction := "Related topological-order evaluation on discrete BNs "
        ++ "(not the rho gadget [[M]]): "
        ++ "GSLT/Causality/DoCalculus/TruncatedFactorization.lean "
        ++ "(foldEval_isSolution / surgeryPMF_none_eq_jointWeight)"
      provedTheorem := "", instanceWitness := "", negativeControl := ""
      audited := true
      standing := .openHere }
  , { chapter := 15, citation := "Remark 15.1"
      statement := "The gadget is a stochastic matrix and has a quantum twin "
        ++ "(the one-qubit complex gadget of GradedQuantum). "
        ++ "(§15.5.1, L299-L312, do:rmk:shor)"
      sourceProves := false
      construction := "Related shared graded/amplitude infrastructure: "
        ++ "GSLT/Amplitude/Contention.lean (conflict / prod_eq_prod_blocks) and "
        ++ "GSLT/Amplitude/GradedDenotation.lean (denote / interference_deficit)"
      provedTheorem := "", instanceWitness := "", negativeControl := ""
      audited := true
      standing := .openHere }
  , { chapter := 15, citation := "Theorem 15.2"
      statement := "Graph surgery is restriction of the ancilla race: for "
        ++ "positive M, V_i in V, v in D_i, [[do(u_1 = v) in [[M]]]] = "
        ++ "[[M_{V_i=v}]] as weighted transition systems up to structural "
        ++ "congruence, hence Pr_{[[M]]}(y | do(V_i = v)) = Pr_M(y | do(V_i = v)). "
        ++ "(§15.5.2, L316-L325, do:thm:surgery)"
      sourceProves := true
      construction := "GSLT/Causality/DoCalculus/DoRules.lean "
        ++ "(intervened_jointWeight_eq_truncatedWeight), "
        ++ "TruncatedFactorization.lean (surgeryPMF_apply_eq_truncatedWeight), "
        ++ "and RhoMechanisms.lean (chain_context_agrees_with_surgery) prove "
        ++ "graph-surgery = truncated factorization on discrete BNs and check "
        ++ "a 3-gate deterministic chain; the ancilla-race membrane identity "
        ++ "for arbitrary positive [[M]] remains open"
      provedTheorem := "GSLT/Causality/DoCalculus/DoRules.lean: "
        ++ "intervened_jointWeight_eq_truncatedWeight; "
        ++ "GSLT/Causality/DoCalculus/TruncatedFactorization.lean: "
        ++ "surgeryPMF_apply_eq_truncatedWeight"
      instanceWitness := "", negativeControl := ""
      audited := true
      standing := .constructedHere }
  , { chapter := 15, citation := "Remark 15.2"
      statement := "Positivity is starvation: when P_i(v | pa) = 0 for a "
        ++ "reachable parent assignment, the restricted gadget evaluates to 0 "
        ++ "and deadlocks by starvation rather than dividing by zero. "
        ++ "(§15.5.2, L345-L353, do:rmk:positivity)"
      sourceProves := false
      construction := "", provedTheorem := "", instanceWitness := "", negativeControl := ""
      audited := true
      standing := .openHere }
  , { chapter := 15, citation := "Corollary 15.1"
      statement := "The do-calculus is derived: for positive M and disjoint "
        ++ "X, Y, Z, W, Pearl's three rules of do-calculus hold of [[M]] under "
        ++ "do(C). (§15.5.2, L355-L369, do:cor:rules)"
      sourceProves := true
      construction := "All three Pearl do-calculus rules, regime-model "
        ++ "soundness, back-door/front-door derivations, and identification "
        ++ "are proved in Lean for discrete finite BNs in "
        ++ "GSLT/Causality/DoCalculus/{DoRules,Rule1Mass,RegimeModel,Soundness,"
        ++ "Identification}.lean; transporting them through the open rho "
        ++ "ancilla-race embedding [[M]] (Theorem 15.2) remains open"
      provedTheorem := "GSLT/Causality/DoCalculus/DoRules.lean: rule1_condIndep "
        ++ "/ rule1_condIndep_of_outgoing; "
        ++ "GSLT/Causality/DoCalculus/Rule1Mass.lean: rule1_condMass; "
        ++ "GSLT/Causality/DoCalculus/RegimeModel.lean: rule2_regime / "
        ++ "rule3_regime / rule2_parents_of_regime / rule3_no_external_of_regime; "
        ++ "GSLT/Causality/DoCalculus/Soundness.lean: rule2_parent_sound / "
        ++ "rule3_no_external_child_sound; "
        ++ "GSLT/Causality/DoCalculus/Identification.lean: "
        ++ "front_door_separates_id / bow_id_returns_hedge"
      instanceWitness := "GSLT/Causality/DoCalculus/RuleControls.lean: "
        ++ "chain_rule1_conditional_eq / copy_rule2_conditional_eq / "
        ++ "chain_rule3_conditional_eq"
      negativeControl := "GSLT/Causality/DoCalculus/RuleControls.lean: "
        ++ "copy_rule1_conditional_ne / bow_rule2_conditional_ne / "
        ++ "copy_rule3_conditional_ne"
      audited := true
      standing := .constructedHere }
  , { chapter := 15, citation := "Definition 15.7"
      statement := "Exogenous record u (vector of fired ancilla classes of a "
        ++ "run of [[M]]) and replay of a run under do(C) from pre-state S. "
        ++ "(§15.5.3, L392-L400, do:def:record)"
      sourceProves := false
      construction := "Related finite-population counterfactual probabilities "
        ++ "(not rho exogenous-record replay): "
        ++ "GSLT/Causality/ProbabilitiesOfCausation.lean (observational_eq_mass)"
      provedTheorem := "", instanceWitness := "", negativeControl := ""
      audited := true
      standing := .openHere }
  , { chapter := 15, citation := "Theorem 15.3"
      statement := "Counterfactuals are replay: for positive M and exogenous "
        ++ "record u, replaying under do(u_1^(i) = x) from initial state S "
        ++ "preserves non-descendants and yields Y_{V_i = x}(u) on i and its "
        ++ "descendants without taking the resample branch on the staged "
        ++ "fragment. (§15.5.3, L402-L409, do:thm:cf)"
      sourceProves := true
      construction := "Related finite-population counterfactual layer (not "
        ++ "exogenous-record replay on [[M]]): "
        ++ "GSLT/Causality/ProbabilitiesOfCausation.lean (observational_eq_mass)"
      provedTheorem := "", instanceWitness := "", negativeControl := ""
      audited := true
      standing := .openHere }
  , { chapter := 15, citation := "Proposition 15.5"
      statement := "The practical fragment (staged, flat, finite-domain, "
        ++ "confined terms with finite-set indicator constraints): lowering at "
        ++ "elaboration, one structural-congruence test per element, decidable "
        ++ "vacuity/fatality, and static mutilated DAG semantics. "
        ++ "(§15.6, L484-L493, do:prop:practical)"
      sourceProves := true
      construction := "", provedTheorem := "", instanceWitness := "", negativeControl := ""
      audited := true
      standing := .openHere }
  ]

/-- The Chapter 15 ledger. -/
def ledger : List Obligation := chapter15

theorem ledger_integrity : ledger.all rowIntegrity = true := by decide +kernel

def entered : Nat := ledger.length

theorem entered_eq : entered = 21 := by decide +kernel

def countBy (st : Standing) : Nat :=
  (ledger.filter (fun row => row.standing == st)).length

theorem standing_tally :
    countBy .provedHere = 1 ∧ countBy .constructedHere = 3
      ∧ countBy .refutedHere = 0 ∧ countBy .respectedHere = 0
      ∧ countBy .openHere = 17 := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel⟩

theorem tally_is_total :
    countBy .provedHere + countBy .constructedHere + countBy .refutedHere
      + countBy .observedHere + countBy .respectedHere + countBy .openHere
      = entered := by decide +kernel

end Mettapedia.Documentation.SourceLedgers.FindingMindInterventions
