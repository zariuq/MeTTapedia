module

public import Mettapedia.GSLT.Meredith.InteractiveGSLT
public import Mettapedia.GSLT.Meredith.Bisimulation
public import Mettapedia.GSLT.Meredith.WeaknessBridge
public import Mettapedia.GSLT.Meredith.RhoExample

/-! # Agent Population

A population of agents modeled as bisimulation classes of GSLT processes,
with interaction witnesses tracked between ordered pairs. -/

@[expose] public section

namespace Mettapedia.GSLT.Meredith

open Bisimulation

/-- Classical (noncomputable) decidability of equality for bisimulation quotients. -/
noncomputable instance bisimQuotientDecidableEq (S : GSLT) : DecidableEq (BisimQuotient S) :=
  Classical.decEq _

/-! # Agent Population -/

/-- An agent population: a finite set of agents (bisimulation classes)
    and a function assigning interaction witnesses to each ordered pair. -/
structure AgentPopulation (S : GSLT) (W : Type*) where
  agents : Finset (BisimQuotient S)
  interactions : BisimQuotient S → BisimQuotient S → List W

/-- A cost-tracked agent population using RhoDirectCutWitness as witness type. -/
structure CostTrackedAgentPopulation (S : GSLT) extends
    AgentPopulation S RhoExample.RhoDirectCutWitness

/-- An empty agent population: no agents, no interactions. -/
def emptyAgentPopulation (S : GSLT) (W : Type*) : AgentPopulation S W where
  agents := ∅
  interactions := fun _ _ => []

/-- A singleton agent population: one agent, no interactions. -/
def singletonAgentPopulation (S : GSLT) [DecidableEq (BisimQuotient S)]
    (a : BisimQuotient S) (W : Type*) : AgentPopulation S W where
  agents := {a}
  interactions := fun _ _ => []

/-- A two-agent population with a single directed interaction. -/
def twoAgentPopulation (S : GSLT) [DecidableEq (BisimQuotient S)]
    (W : Type*) (a b : BisimQuotient S) (_hab : a ≠ b) (w : W) :
    AgentPopulation S W where
  agents := {a, b}
  interactions := fun x y =>
    if x = a ∧ y = b then [w] else []

/-- Count total interaction witnesses across all agent pairs. -/
noncomputable def countInteractions (S : GSLT) (W : Type*)
    (pop : AgentPopulation S W) : Nat :=
  pop.agents.sum (fun a =>
    pop.agents.sum (fun b =>
      (pop.interactions a b).length))

/-! ## Concrete Example: ρ-Calculus Agent Population -/

/-- The empty cost-tracked agent population for the ρ-calculus. -/
def emptyRhoCostTrackedPopulation : CostTrackedAgentPopulation RhoExample.rhoGSLT where
  agents := ∅
  interactions := fun _ _ => []

/-- The empty population has zero interactions. -/
theorem countInteractions_empty (S : GSLT) (W : Type*) :
    countInteractions S W (emptyAgentPopulation S W) = 0 := by
  simp [countInteractions, emptyAgentPopulation]

/-- A singleton population has zero interactions. -/
theorem countInteractions_singleton (S : GSLT) [DecidableEq (BisimQuotient S)] (W : Type*) (a : BisimQuotient S) :
    countInteractions S W (singletonAgentPopulation S a W) = 0 := by
  simp [countInteractions, singletonAgentPopulation]

/-- A two-agent population with one directed interaction has exactly one. -/
theorem countInteractions_two (S : GSLT) [DecidableEq (BisimQuotient S)]
    (W : Type*) (a b : BisimQuotient S) (hab : a ≠ b) (w : W) :
    countInteractions S W (twoAgentPopulation S W a b hab w) = 1 := by
  simp [countInteractions, twoAgentPopulation, hab, hab.symm]

/-- Whether a population has any interactions at all. -/
noncomputable def hasInteractions (S : GSLT) (W : Type*)
    (pop : AgentPopulation S W) : Bool :=
  countInteractions S W pop > 0

/-- An empty population has no interactions. -/
theorem hasInteractions_empty (S : GSLT) (W : Type*) :
    hasInteractions S W (emptyAgentPopulation S W) = false := by
  simp [hasInteractions, countInteractions_empty]

/-- A singleton population has no interactions. -/
theorem hasInteractions_singleton (S : GSLT) [DecidableEq (BisimQuotient S)]
    (W : Type*) (a : BisimQuotient S) :
    hasInteractions S W (singletonAgentPopulation S a W) = false := by
  simp [hasInteractions, countInteractions_singleton]

/-- Two-agent population: has interactions (one from a to b). -/
theorem hasInteractions_two (S : GSLT) [DecidableEq (BisimQuotient S)]
    (W : Type*) (a b : BisimQuotient S) (hab : a ≠ b) (w : W) :
    hasInteractions S W (twoAgentPopulation S W a b hab w) = true := by
  simp [hasInteractions, countInteractions_two]

/-- The empty ρ-cost-tracked population has zero interactions. -/
theorem countInteractions_emptyRhoCostTracked :
    countInteractions RhoExample.rhoGSLT RhoExample.RhoDirectCutWitness
      emptyRhoCostTrackedPopulation.toAgentPopulation = 0 := by
  simp [countInteractions, emptyRhoCostTrackedPopulation]

/-- The empty ρ-cost-tracked population has no interactions. -/
theorem hasInteractions_emptyRhoCostTracked :
    hasInteractions RhoExample.rhoGSLT RhoExample.RhoDirectCutWitness
      emptyRhoCostTrackedPopulation.toAgentPopulation = false := by
  simp [hasInteractions, countInteractions_emptyRhoCostTracked]

/-- A singleton cost-tracked population for the ρ-calculus. -/
noncomputable def singletonRhoCostTrackedPopulation (a : BisimQuotient RhoExample.rhoGSLT) :
    CostTrackedAgentPopulation RhoExample.rhoGSLT :=
  { agents := {a}
    interactions := fun _ _ => [] }

/-- A singleton cost-tracked population has zero interactions. -/
theorem countInteractions_singletonRhoCostTracked (a : BisimQuotient RhoExample.rhoGSLT) :
    countInteractions RhoExample.rhoGSLT RhoExample.RhoDirectCutWitness
      (singletonRhoCostTrackedPopulation a).toAgentPopulation = 0 := by
  simp [countInteractions, singletonRhoCostTrackedPopulation]

/-- A singleton cost-tracked population has no interactions. -/
theorem hasInteractions_singletonRhoCostTracked (a : BisimQuotient RhoExample.rhoGSLT) :
    hasInteractions RhoExample.rhoGSLT RhoExample.RhoDirectCutWitness
      (singletonRhoCostTrackedPopulation a).toAgentPopulation = false := by
  simp [hasInteractions, countInteractions_singletonRhoCostTracked]

/-- A two-agent cost-tracked population for the ρ-calculus (no interactions). -/
noncomputable def twoRhoCostTrackedPopulation
    (a b : BisimQuotient RhoExample.rhoGSLT) (_hab : a ≠ b) :
    CostTrackedAgentPopulation RhoExample.rhoGSLT :=
  { agents := {a, b}
    interactions := fun _ _ => [] }

/-- A two-agent cost-tracked population has zero interactions. -/
theorem countInteractions_twoRhoCostTracked
    (a b : BisimQuotient RhoExample.rhoGSLT) (hab : a ≠ b) :
    countInteractions RhoExample.rhoGSLT RhoExample.RhoDirectCutWitness
      (twoRhoCostTrackedPopulation a b hab).toAgentPopulation = 0 := by
  simp [countInteractions, twoRhoCostTrackedPopulation]

/-- A two-agent cost-tracked population has no interactions. -/
theorem hasInteractions_twoRhoCostTracked
    (a b : BisimQuotient RhoExample.rhoGSLT) (hab : a ≠ b) :
    hasInteractions RhoExample.rhoGSLT RhoExample.RhoDirectCutWitness
      (twoRhoCostTrackedPopulation a b hab).toAgentPopulation = false := by
  simp [hasInteractions, countInteractions_twoRhoCostTracked]

/-- Two bisimulation classes are distinguished when they are distinct. -/
def IsDistinguishedClass (S : GSLT) (a b : BisimQuotient S) : Prop := a ≠ b

/-- A consciousness candidate: a cluster of bisimulation classes containing a
self that distinguishes itself from an environment outside the cluster. -/
structure ConsciousnessCandidate (S : GSLT) where
  cluster : Set (BisimQuotient S)
  self : BisimQuotient S
  self_mem : self ∈ cluster
  env : BisimQuotient S
  env_not_mem : env ∉ cluster
  selfDistinguishing : IsDistinguishedClass S self env

/-- The self of a consciousness candidate is never its environment. -/
theorem ConsciousnessCandidate.self_ne_env {S : GSLT}
    (c : ConsciousnessCandidate S) : c.self ≠ c.env :=
  c.selfDistinguishing

/-- A coherent consciousness candidate: a consciousness candidate equipped with
quantale-valued evidence whose non-distinction weakness (self-similarity)
meets a coherence threshold. -/
structure CoherentCandidate (S : GSLT) (Q : Type*)
    [Fintype (BisimQuotient S)] [DecidableEq (BisimQuotient S)]
    [Monoid Q] [CompleteLattice Q] extends ConsciousnessCandidate S where
  evidence : WeaknessBridge.GSLTEvidence (BisimQuotient S) Q
  threshold : Q
  coherent : threshold ≤ WeaknessBridge.nonDistinctionWeakness evidence

/-- A coherent candidate still distinguishes its self from its environment. -/
theorem CoherentCandidate.self_ne_env {S : GSLT} {Q : Type*}
    [Fintype (BisimQuotient S)] [DecidableEq (BisimQuotient S)]
    [Monoid Q] [CompleteLattice Q]
    (c : CoherentCandidate S Q) : c.self ≠ c.env :=
  c.selfDistinguishing

/-- A toy finite GSLT on `Bool`: `true` can loop, `false` is stuck.
Equations are plain equality; the single rewrite rule is `true → true`. -/
def toyGSLT : GSLT where
  Term := Bool
  equations := { r := Eq, iseqv := ⟨fun _ => rfl, Eq.symm, Eq.trans⟩ }
  rewrites := fun t u => t = true ∧ u = true
  rewrites_resp_left := by
    intro t t' u h hstep
    cases h
    exact ⟨u, hstep, rfl⟩
  rewrites_resp_right := by
    intro t u u' hstep h
    cases h
    exact hstep

/-- In the toy GSLT, `true` steps to itself. -/
theorem toy_step_true : toyGSLT.Step true true := ⟨rfl, rfl⟩

/-- In the toy GSLT, `false` is stuck: it admits no step. -/
theorem toy_false_stuck : ∀ u, ¬ toyGSLT.Step false u :=
  fun _ h => Bool.noConfusion h.1

/-- `true` and `false` are not bisimilar in the toy GSLT: `true` can step
but `false` cannot answer. -/
theorem toy_not_bisim : ¬ toyGSLT.Bisimilar true false := by
  rintro ⟨R, ⟨hfwd, _⟩, hR⟩
  obtain ⟨u', hstep, _⟩ := hfwd hR toy_step_true
  exact toy_false_stuck u' hstep

/-- The bisimulation classes of `true` and `false` are distinct. -/
theorem toy_classes_ne :
    toBisimClass toyGSLT true ≠ toBisimClass toyGSLT false := fun h =>
  toy_not_bisim (Quotient.exact h)

/-- A concrete consciousness candidate: in the toy GSLT, the class of the
looping term `true` distinguishes itself from the stuck environment `false`. -/
def toyCandidate : ConsciousnessCandidate toyGSLT where
  cluster := {toBisimClass toyGSLT true}
  self := toBisimClass toyGSLT true
  self_mem := Set.mem_singleton _
  env := toBisimClass toyGSLT false
  env_not_mem := fun h => toy_classes_ne (Set.mem_singleton_iff.mp h).symm
  selfDistinguishing := toy_classes_ne

instance : Fintype toyGSLT.Term := inferInstanceAs (Fintype Bool)

/-- The toy GSLT has a finite bisimulation quotient (classically). -/
noncomputable instance : Fintype (BisimQuotient toyGSLT) := by
  classical
  exact Quotient.fintype _

noncomputable instance : DecidableEq (BisimQuotient toyGSLT) :=
  Classical.decEq _

/-- With uniform unit evidence, the non-distinction weakness over the toy
quotient is exactly `1`: the diagonal event is nonempty and every product is `1`. -/
theorem toy_nonDistinctionWeakness_eq_one :
    WeaknessBridge.nonDistinctionWeakness
      (⟨fun _ => 1⟩ : WeaknessBridge.GSLTEvidence (BisimQuotient toyGSLT) ENNReal) = 1 := by
  unfold WeaknessBridge.nonDistinctionWeakness WeaknessBridge.gsltWeakness
    Mettapedia.Algebra.QuantaleWeakness.weakness
  apply le_antisymm
  · apply sSup_le
    rintro x ⟨p, _, rfl⟩
    simp [WeaknessBridge.GSLTEvidence.toWeightFn]
  · apply le_sSup
    exact ⟨(toBisimClass toyGSLT true, toBisimClass toyGSLT true),
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩,
      by simp [WeaknessBridge.GSLTEvidence.toWeightFn]⟩

/-- A concrete coherent candidate with a *non-trivial* threshold: uniform
`ENNReal` evidence gives non-distinction weakness exactly `1`, and the
candidate is coherent at that exact level. -/
noncomputable def toyCoherent : CoherentCandidate toyGSLT ENNReal :=
  { toyCandidate with
    evidence := ⟨fun _ => 1⟩
    threshold := 1
    coherent := le_of_eq toy_nonDistinctionWeakness_eq_one.symm }

/-- Non-uniform evidence: the self-class weighs `2`, every other class `1`. -/
noncomputable def toyEvidence2 :
    WeaknessBridge.GSLTEvidence (BisimQuotient toyGSLT) ENNReal :=
  ⟨fun c => if c = toBisimClass toyGSLT true then 2 else 1⟩

/-- With non-uniform weighting the non-distinction weakness rises to `4`:
the self-diagonal pair contributes `2·2`, so the measure genuinely varies. -/
theorem toy_nonDistinctionWeakness_two_eq_four :
    WeaknessBridge.nonDistinctionWeakness toyEvidence2 = 4 := by
  unfold WeaknessBridge.nonDistinctionWeakness WeaknessBridge.gsltWeakness
    Mettapedia.Algebra.QuantaleWeakness.weakness
  apply le_antisymm
  · apply sSup_le
    rintro x ⟨p, _, rfl⟩
    simp only [toyEvidence2, WeaknessBridge.GSLTEvidence.toWeightFn]
    split_ifs <;> norm_num
  · apply le_sSup
    exact ⟨(toBisimClass toyGSLT true, toBisimClass toyGSLT true),
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩,
      by simp only [toyEvidence2, WeaknessBridge.GSLTEvidence.toWeightFn]; norm_num⟩

/-- Monotonicity: pointwise larger evidence yields larger non-distinction weakness. -/
theorem nonDistinctionWeakness_mono {U : Type*} [Fintype U] [DecidableEq U]
    (ev₁ ev₂ : WeaknessBridge.GSLTEvidence U ENNReal)
    (h : ∀ c, ev₁.weight c ≤ ev₂.weight c) :
    WeaknessBridge.nonDistinctionWeakness ev₁ ≤
      WeaknessBridge.nonDistinctionWeakness ev₂ := by
  unfold WeaknessBridge.nonDistinctionWeakness WeaknessBridge.gsltWeakness
    Mettapedia.Algebra.QuantaleWeakness.weakness
  apply sSup_le
  rintro x ⟨p, hp, rfl⟩
  refine le_trans ?_ (le_sSup ⟨p, hp, rfl⟩)
  simp only [WeaknessBridge.GSLTEvidence.toWeightFn]
  exact mul_le_mul' (h _) (h _)

open RhoExample
open Mettapedia.Languages.ProcessCalculi.RhoCalculus
open Mettapedia.Languages.ProcessCalculi.RhoCalculus.Reduction
open Mettapedia.OSLF.MeTTaIL.Syntax

/-! ## A finite fragment of the ρ-calculus

We carve out a two-term fragment of the real ρ-calculus: a COMM redex and its
reduct. The GSLT structure is pulled back along the embedding. -/

/-- Two-term fragment: a COMM redex and its reduct. -/
inductive FragTerm : Type
  | redex
  | reduct
  deriving DecidableEq

instance : Fintype FragTerm :=
  ⟨{FragTerm.redex, FragTerm.reduct}, by intro x; cases x <;> simp⟩

/-- Embed the fragment into ρ-calculus patterns. -/
def fragEmbed : FragTerm → Pattern
  | .redex => .collection .hashBag
      [.apply "POutput" [nilProcess, nilProcess],
       .apply "PInput" [nilProcess, .lambda none nilProcess]] none
  | .reduct => .collection .hashBag [semanticCommSubst nilProcess nilProcess] none

/-- The fragment GSLT: equations and rewrites pulled back along `fragEmbed`.
All dynamics are genuine ρ-calculus dynamics. -/
def fragGSLT : GSLT where
  Term := FragTerm
  equations := Setoid.comap fragEmbed rhoEquivSetoid
  rewrites t u := rhoRewrites (fragEmbed t) (fragEmbed u)
  rewrites_resp_left := by
    intro t tt u h hstep
    obtain ⟨r⟩ := hstep
    exact ⟨u,
      ⟨Reduces.equiv (StructuralCongruence.symm _ _ h) r (StructuralCongruence.refl _)⟩,
      StructuralCongruence.refl _⟩
  rewrites_resp_right := by
    intro t u uu hstep h
    obtain ⟨r⟩ := hstep
    exact ⟨Reduces.equiv (StructuralCongruence.refl _) r h⟩

/-- The fragment really steps: the COMM redex reduces to its reduct,
via the genuine ρ-calculus COMM rule. -/
theorem frag_step : fragGSLT.Step .redex .reduct :=
  ⟨Reduces.comm⟩

instance : Fintype fragGSLT.Term := inferInstanceAs (Fintype FragTerm)

/-- The fragment has a finite bisimulation quotient (classically). -/
noncomputable instance : Fintype (BisimQuotient fragGSLT) := by
  classical
  exact Quotient.fintype _

noncomputable instance : DecidableEq (BisimQuotient fragGSLT) :=
  Classical.decEq _

/-- COMM substitution of nil into nil is nil. -/
theorem frag_subst_nil : semanticCommSubst nilProcess nilProcess = nilProcess := rfl

/-- The reduct is stuck: its bag is SC-equivalent to the empty bag. -/
theorem frag_reduct_stuck (u : FragTerm) : ¬ fragGSLT.rewrites .reduct u := by
  intro hstep
  obtain ⟨r⟩ := hstep
  have hsub := frag_subst_nil
  have hsc : StructuralCongruence (.collection .hashBag [] none) (fragEmbed .reduct) := by
    show StructuralCongruence (.collection .hashBag [] none)
      (.collection .hashBag [semanticCommSubst nilProcess nilProcess] none)
    rw [hsub]
    exact StructuralCongruence.trans _ _ _ StructuralCongruence.par_empty
      (StructuralCongruence.symm _ _ (StructuralCongruence.par_singleton _))
  exact emptyBag_SC_irreducible hsc r

/-- The COMM redex and its reduct are not bisimilar: the redex steps, the reduct is stuck. -/
theorem frag_not_bisim : ¬ fragGSLT.Bisimilar .redex .reduct := by
  rintro ⟨R, ⟨hfwd, _⟩, hR⟩
  obtain ⟨u', hstep, _⟩ := hfwd hR frag_step
  exact frag_reduct_stuck u' hstep

/-- The bisimulation classes of the redex and reduct are distinct. -/
theorem frag_classes_ne :
    toBisimClass fragGSLT .redex ≠ toBisimClass fragGSLT .reduct := fun h =>
  frag_not_bisim (Quotient.exact h)

/-- A consciousness candidate living inside the real ρ-calculus: the class of
the COMM redex distinguishes itself from its stuck reduct environment. -/
def fragCandidate : ConsciousnessCandidate fragGSLT where
  cluster := {toBisimClass fragGSLT .redex}
  self := toBisimClass fragGSLT .redex
  self_mem := Set.mem_singleton _
  env := toBisimClass fragGSLT .reduct
  env_not_mem := fun h => frag_classes_ne (Set.mem_singleton_iff.mp h).symm
  selfDistinguishing := frag_classes_ne

/-- Uniform evidence over the fragment's bisimulation quotient. -/
noncomputable def fragEvidence :
    WeaknessBridge.GSLTEvidence (BisimQuotient fragGSLT) ENNReal :=
  ⟨fun _ => 1⟩

/-- With uniform unit evidence, the fragment's non-distinction weakness is exactly `1`. -/
theorem frag_nonDistinctionWeakness_eq_one :
    WeaknessBridge.nonDistinctionWeakness fragEvidence = 1 := by
  unfold WeaknessBridge.nonDistinctionWeakness WeaknessBridge.gsltWeakness
    Mettapedia.Algebra.QuantaleWeakness.weakness
  apply le_antisymm
  · apply sSup_le
    rintro x ⟨p, _, rfl⟩
    simp [fragEvidence, WeaknessBridge.GSLTEvidence.toWeightFn]
  · apply le_sSup
    exact ⟨(toBisimClass fragGSLT .redex, toBisimClass fragGSLT .redex),
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩,
      by simp [fragEvidence, WeaknessBridge.GSLTEvidence.toWeightFn]⟩

/-- A coherent consciousness candidate living inside the real ρ-calculus:
the COMM redex's class, certified coherent (trivial threshold for now). -/
noncomputable def fragCoherent : CoherentCandidate fragGSLT ENNReal :=
  { fragCandidate with
    evidence := fragEvidence
    threshold := 1
    coherent := le_of_eq frag_nonDistinctionWeakness_eq_one.symm }

/-- Non-uniform evidence on the fragment: the redex class weighs `2`, others `1`. -/
noncomputable def fragEvidence2 :
    WeaknessBridge.GSLTEvidence (BisimQuotient fragGSLT) ENNReal :=
  ⟨fun c => if c = toBisimClass fragGSLT .redex then 2 else 1⟩

/-- With non-uniform weighting the fragment's non-distinction weakness rises to `4`:
the self-diagonal pair contributes `2·2`, so the measure genuinely varies on the real calculus. -/
theorem frag_nonDistinctionWeakness_two_eq_four :
    WeaknessBridge.nonDistinctionWeakness fragEvidence2 = 4 := by
  unfold WeaknessBridge.nonDistinctionWeakness WeaknessBridge.gsltWeakness
    Mettapedia.Algebra.QuantaleWeakness.weakness
  apply le_antisymm
  · apply sSup_le
    rintro x ⟨p, _, rfl⟩
    simp only [fragEvidence2, WeaknessBridge.GSLTEvidence.toWeightFn]
    split_ifs <;> norm_num
  · apply le_sSup
    exact ⟨(toBisimClass fragGSLT .redex, toBisimClass fragGSLT .redex),
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩,
      by simp only [fragEvidence2, WeaknessBridge.GSLTEvidence.toWeightFn]; norm_num⟩

/-- The COMM redex embedding has structural mass 0: every subterm is nil. -/
theorem frag_mass_redex : rhoPatternMass (fragEmbed .redex) = 0 := by
  simp [fragEmbed, nilProcess, rhoPatternMass]

/-- The reduct embedding also has mass 0 (its bag holds just nil). -/
theorem frag_mass_reduct : rhoPatternMass (fragEmbed .reduct) = 0 := by
  simp only [fragEmbed]
  rw [frag_subst_nil]
  simp [nilProcess, rhoPatternMass]

/-- Mass-derived evidence: each class weighs the structural mass of its
representative plus one. Both masses are 0 on this tiny fragment (all subterms
nil), so the weighting is degenerate-uniform — but the bridge from the cost
accounting layer (rhoPatternMass) to the coherence measure is genuine. -/
noncomputable def fragMassEvidence :
    WeaknessBridge.GSLTEvidence (BisimQuotient fragGSLT) ENNReal :=
  ⟨fun c => if c = toBisimClass fragGSLT .redex
    then (rhoPatternMass (fragEmbed .redex) + 1 : ENNReal)
    else (rhoPatternMass (fragEmbed .reduct) + 1)⟩

/-- With mass-derived evidence the fragment's non-distinction weakness is `1`. -/
theorem frag_massWeakness_eq_one :
    WeaknessBridge.nonDistinctionWeakness fragMassEvidence = 1 := by
  unfold WeaknessBridge.nonDistinctionWeakness WeaknessBridge.gsltWeakness
    Mettapedia.Algebra.QuantaleWeakness.weakness
  apply le_antisymm
  · apply sSup_le
    rintro x ⟨p, _, rfl⟩
    simp only [fragMassEvidence, WeaknessBridge.GSLTEvidence.toWeightFn]
    split_ifs <;> simp [frag_mass_redex, frag_mass_reduct]
  · apply le_sSup
    exact ⟨(toBisimClass fragGSLT .redex, toBisimClass fragGSLT .redex),
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩,
      by simp [fragMassEvidence, WeaknessBridge.GSLTEvidence.toWeightFn, frag_mass_redex]⟩

/-! ## A second fragment: reflection with non-degenerate mass

`frag1`'s two terms both have structural mass `0`, so its mass-derived
weighting is degenerate-uniform — honest, but the bridge from the cost layer
carries no information. This fragment fixes that: the redex has mass `3` and
the reduct mass `0`, so `rhoPatternMass` genuinely separates the two classes
and the mass weighting does real work for the first time.

The step is also sharper. Here the input body is a *bound drop*, so COMM
substitutes `NQuote(q)` for `BVar 0` inside `PDrop`, and quote-drop cancels:
the reduct is `q` itself. That is genuine ρ-calculus reflection —
`semanticCommSubst_collapses_bound_drop` — not a step into a vacuous nil. -/

/-- Two-term reflection fragment: a COMM redex over a free name whose
continuation drops the received name. -/
inductive Frag2Term : Type
  | redex2
  | reduct2
  deriving DecidableEq

instance : Fintype Frag2Term :=
  ⟨{Frag2Term.redex2, Frag2Term.reduct2}, by intro x; cases x <;> simp⟩

/-- Embed the reflection fragment into ρ-calculus patterns. The redex sends
`nil` on the free name `n` to a receiver that drops what it receives. -/
def frag2Embed : Frag2Term → Pattern
  | .redex2 => .collection .hashBag
      [.apply "POutput" [.fvar "n", nilProcess],
       .apply "PInput" [.fvar "n", .lambda none (.apply "PDrop" [.bvar 0])]] none
  | .reduct2 => .collection .hashBag [nilProcess] none

/-- Reflection in one line: COMM substitutes `NQuote nil` for the bound
variable under `PDrop`, and quote-drop collapses it back to `nil`. -/
theorem frag2_subst_drop :
    semanticCommSubst (.apply "PDrop" [.bvar 0]) nilProcess = nilProcess := by
  rw [semanticCommSubst_collapses_bound_drop]
  rfl

/-- The reflection fragment's GSLT: equations and rewrites pulled back along
`frag2Embed`, exactly as for `fragGSLT`. -/
def frag2GSLT : GSLT where
  Term := Frag2Term
  equations := Setoid.comap frag2Embed rhoEquivSetoid
  rewrites t u := rhoRewrites (frag2Embed t) (frag2Embed u)
  rewrites_resp_left := by
    intro t tt u h hstep
    obtain ⟨r⟩ := hstep
    exact ⟨u,
      ⟨Reduces.equiv (StructuralCongruence.symm _ _ h) r (StructuralCongruence.refl _)⟩,
      StructuralCongruence.refl _⟩
  rewrites_resp_right := by
    intro t u uu hstep h
    obtain ⟨r⟩ := hstep
    exact ⟨Reduces.equiv (StructuralCongruence.refl _) r h⟩

/-- The reflection redex really steps, by the genuine COMM rule. -/
theorem frag2_step : frag2GSLT.Step .redex2 .reduct2 := by
  refine ⟨?_⟩
  have h := Reduces.comm (n := .fvar "n") (q := nilProcess)
    (p := .apply "PDrop" [.bvar 0]) (rest := [])
  simpa [frag2Embed, frag2_subst_drop] using h

instance : Fintype frag2GSLT.Term := inferInstanceAs (Fintype Frag2Term)

noncomputable instance : Fintype (BisimQuotient frag2GSLT) := by
  classical
  exact Quotient.fintype _

noncomputable instance : DecidableEq (BisimQuotient frag2GSLT) :=
  Classical.decEq _

/-- The reduct is stuck: its bag is SC-equivalent to the empty bag. -/
theorem frag2_reduct_stuck (u : Frag2Term) : ¬ frag2GSLT.rewrites .reduct2 u := by
  intro hstep
  obtain ⟨r⟩ := hstep
  have hsc : StructuralCongruence (.collection .hashBag [] none) (frag2Embed .reduct2) := by
    show StructuralCongruence (.collection .hashBag [] none)
      (.collection .hashBag [nilProcess] none)
    exact StructuralCongruence.trans _ _ _ StructuralCongruence.par_empty
      (StructuralCongruence.symm _ _ (StructuralCongruence.par_singleton _))
  exact emptyBag_SC_irreducible hsc r

/-- Redex and reduct are not bisimilar: the redex reflects, the reduct is stuck. -/
theorem frag2_not_bisim : ¬ frag2GSLT.Bisimilar .redex2 .reduct2 := by
  rintro ⟨R, ⟨hfwd, _⟩, hR⟩
  obtain ⟨u', hstep, _⟩ := hfwd hR frag2_step
  exact frag2_reduct_stuck u' hstep

/-- Their bisimulation classes are therefore distinct. -/
theorem frag2_classes_ne :
    toBisimClass frag2GSLT .redex2 ≠ toBisimClass frag2GSLT .reduct2 := fun h =>
  frag2_not_bisim (Quotient.exact h)

/-- A consciousness candidate on the reflection fragment. -/
def frag2Candidate : ConsciousnessCandidate frag2GSLT where
  cluster := {toBisimClass frag2GSLT .redex2}
  self := toBisimClass frag2GSLT .redex2
  self_mem := Set.mem_singleton _
  env := toBisimClass frag2GSLT .reduct2
  env_not_mem := fun h => frag2_classes_ne (Set.mem_singleton_iff.mp h).symm
  selfDistinguishing := frag2_classes_ne

/-- The redex carries structural mass `3`: two free-name occurrences and the
bound name under the drop. -/
theorem frag2_mass_redex : rhoPatternMass (frag2Embed .redex2) = 3 := by
  simp [frag2Embed, nilProcess, rhoPatternMass]

/-- The reduct carries mass `0`: reflection consumed everything. -/
theorem frag2_mass_reduct : rhoPatternMass (frag2Embed .reduct2) = 0 := by
  simp [frag2Embed, nilProcess, rhoPatternMass]

/-- Mass-derived evidence that is genuinely NON-degenerate: the redex class
weighs `3 + 1 = 4`, the reduct class `0 + 1 = 1`. -/
noncomputable def frag2MassEvidence :
    WeaknessBridge.GSLTEvidence (BisimQuotient frag2GSLT) ENNReal :=
  ⟨fun c => if c = toBisimClass frag2GSLT .redex2
    then (rhoPatternMass (frag2Embed .redex2) + 1 : ENNReal)
    else (rhoPatternMass (frag2Embed .reduct2) + 1)⟩

/-- With mass-derived weights `4` and `1`, the non-distinction weakness is
`16`: the self-diagonal pair at the redex contributes `4 · 4`. Unlike
`frag1`, this number is produced by the structural mass of the terms. -/
theorem frag2_massWeakness_eq_sixteen :
    WeaknessBridge.nonDistinctionWeakness frag2MassEvidence = 16 := by
  unfold WeaknessBridge.nonDistinctionWeakness WeaknessBridge.gsltWeakness
    Mettapedia.Algebra.QuantaleWeakness.weakness
  apply le_antisymm
  · apply sSup_le
    rintro x ⟨p, _, rfl⟩
    simp only [frag2MassEvidence, WeaknessBridge.GSLTEvidence.toWeightFn]
    split_ifs <;> simp [frag2_mass_redex, frag2_mass_reduct] <;> norm_num
  · apply le_sSup
    exact ⟨(toBisimClass frag2GSLT .redex2, toBisimClass frag2GSLT .redex2),
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩,
      by simp [frag2MassEvidence, WeaknessBridge.GSLTEvidence.toWeightFn,
        frag2_mass_redex]; norm_num⟩

/-! ## Mass Evidence for General Agent Populations

Generalizes `frag2MassEvidence` from a two-element fragment to arbitrary
`AgentPopulation`. Each agent class is weighted by `rhoPatternMass r + 1`
where `r` is a representative term, ensuring positive weight (non-degenerate).
The non-distinction weakness is the supremum of squared weights — the maximum
per-agent self-weight, not an aggregate sum.
-/

/-- The carrier of a population: subtype of bisimulation classes in `pop.agents`. -/
def PopulationCarrier {S : GSLT} {W : Type*} (pop : AgentPopulation S W) : Type :=
  { a : BisimQuotient S // a ∈ pop.agents }

/-- Obligation 1: The carrier is finite because `pop.agents` is a `Finset`. -/
instance populationCarrierFintype {S : GSLT} {W : Type*} (pop : AgentPopulation S W) :
    Fintype (PopulationCarrier pop) :=
  ⟨pop.agents.attach, fun _ => Finset.mem_attach _ _⟩

/-- Obligation 2: Mass-derived evidence for general agent populations.
Each agent class is weighted by `rhoPatternMass (embed representative) + 1`,
ensuring positive (non-degenerate) weights. -/
noncomputable def massEvidence {S : GSLT} {W : Type*} (pop : AgentPopulation S W)
    (embed : S.Term → Pattern) :
    WeaknessBridge.GSLTEvidence (PopulationCarrier pop) ENNReal :=
  ⟨fun c => (rhoPatternMass (embed (Quotient.out c.val)) + 1 : ENNReal)⟩

noncomputable instance {S : GSLT} {W : Type*} (pop : AgentPopulation S W) :
    DecidableEq (PopulationCarrier pop) := Classical.decEq _

/-- Obligation 3: The non-distinction weakness of mass evidence equals
the supremum of squared per-agent weights. Diagonal pairs (c, c) in the
non-distinction event give weight c * weight c, and every agent appears
on the diagonal. -/
theorem mass_nonDistinctionWeakness_eq_iSup_sq
    {S : GSLT} {W : Type*} (pop : AgentPopulation S W) (embed : S.Term → Pattern) :
    WeaknessBridge.nonDistinctionWeakness (massEvidence pop embed) =
    ⨆ c : PopulationCarrier pop,
      (massEvidence pop embed).weight c * (massEvidence pop embed).weight c := by
  classical
  unfold WeaknessBridge.nonDistinctionWeakness WeaknessBridge.gsltWeakness
    Mettapedia.Algebra.QuantaleWeakness.weakness
    Mettapedia.Algebra.QuantaleWeakness.nonDistinctionEvent
  apply le_antisymm
  · apply sSup_le
    rintro x ⟨p, hp, rfl⟩
    rw [Finset.mem_filter] at hp
    obtain ⟨_, hdiag⟩ := hp
    rw [hdiag]
    simp only [WeaknessBridge.GSLTEvidence.toWeightFn, massEvidence]
    exact le_iSup (fun c : PopulationCarrier pop =>
      (rhoPatternMass (embed (Quotient.out c.val)) + 1 : ENNReal) *
      (rhoPatternMass (embed (Quotient.out c.val)) + 1 : ENNReal)) p.2
  · apply iSup_le
    intro c
    apply le_sSup
    exact ⟨(c, c), Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩,
      by simp only [WeaknessBridge.GSLTEvidence.toWeightFn, massEvidence]⟩

/-- Obligation 4a: Each agent's mass-evidence weight is at least 1,
since rhoPatternMass is a natural number and we add 1. -/
theorem massEvidence_weight_ge_one
    {S : GSLT} {W : Type*} (pop : AgentPopulation S W) (embed : S.Term → Pattern)
    (c : PopulationCarrier pop) :
    1 ≤ (massEvidence pop embed).weight c := by
  simp only [massEvidence]
  exact_mod_cast Nat.succ_le_succ (Nat.zero_le _)

/-- Obligation 4b: Monotonicity of nonDistinctionWeakness for mass evidence.
Follows from the generic `nonDistinctionWeakness_mono` above. -/
theorem mass_nonDistinctionWeakness_mono
    {S : GSLT} {W : Type*} (pop : AgentPopulation S W) (embed embed' : S.Term → Pattern)
    (h : ∀ c, (massEvidence pop embed).weight c ≤ (massEvidence pop embed').weight c) :
    WeaknessBridge.nonDistinctionWeakness (massEvidence pop embed) ≤
      WeaknessBridge.nonDistinctionWeakness (massEvidence pop embed') :=
  nonDistinctionWeakness_mono _ _ h

/-- Obligation 5a: General diagonal reduction — nonDistinctionWeakness equals
the supremum of squared weights for any GSLTEvidence over ENNReal. -/
theorem gslt_nonDistinctionWeakness_eq_iSup_sq
    {U : Type*} [Fintype U] [DecidableEq U]
    (ev : WeaknessBridge.GSLTEvidence U ENNReal) :
    WeaknessBridge.nonDistinctionWeakness ev =
    ⨆ c : U, ev.weight c * ev.weight c := by
  unfold WeaknessBridge.nonDistinctionWeakness WeaknessBridge.gsltWeakness
    Mettapedia.Algebra.QuantaleWeakness.weakness
    Mettapedia.Algebra.QuantaleWeakness.nonDistinctionEvent
  apply le_antisymm
  · apply sSup_le
    rintro x ⟨p, hp, rfl⟩
    rw [Finset.mem_filter] at hp
    obtain ⟨_, hdiag⟩ := hp
    rw [hdiag]
    simp only [WeaknessBridge.GSLTEvidence.toWeightFn]
    exact le_iSup (fun c : U => ev.weight c * ev.weight c) p.2
  · apply iSup_le
    intro c
    apply le_sSup
    exact ⟨(c, c), Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩,
      by simp only [WeaknessBridge.GSLTEvidence.toWeightFn]⟩

/-- Obligation 5b: If all weights are zero, nonDistinctionWeakness is zero. -/
theorem gslt_nonDistinctionWeakness_zero
    {U : Type*} [Fintype U] [DecidableEq U]
    (ev : WeaknessBridge.GSLTEvidence U ENNReal) (h : ∀ c, ev.weight c = 0) :
    WeaknessBridge.nonDistinctionWeakness ev = 0 := by
  rw [gslt_nonDistinctionWeakness_eq_iSup_sq]
  simp [h]

/-- Obligation 5c: Empty carrier gives zero weakness. -/
theorem gslt_nonDistinctionWeakness_empty
    {U : Type*} [Fintype U] [DecidableEq U] [IsEmpty U]
    (ev : WeaknessBridge.GSLTEvidence U ENNReal) :
    WeaknessBridge.nonDistinctionWeakness ev = 0 := by
  rw [gslt_nonDistinctionWeakness_eq_iSup_sq]
  simp

/-- Obligation 6: massEvidence weight is determined by the Quotient.out representative.
The weight is well-defined: for each bisim class, Quotient.out picks a deterministic
representative and rhoPatternMass computes its structural size.
Note: NOT bisim-invariant -- obligation 7 addresses presentation dependence. -/
theorem massEvidence_weight_eq
    {S : GSLT} {W : Type*} (pop : AgentPopulation S W) (embed : S.Term -> Pattern)
    (c : PopulationCarrier pop) :
    (massEvidence pop embed).weight c =
    (rhoPatternMass (embed (Quotient.out c.val)) + 1 : ENNReal) := by
  simp only [massEvidence]

/-! Obligation 7: Presentation Dependence.

The `massEvidence` weight function depends on the choice of `Quotient.out` representative
from each bisimilarity class. Since `rhoPatternMass` is a structural size measure (counting
binders and applications), bisimilar terms may have different pattern masses: e.g., a redex
and its reduct are bisimilar but may differ in structural size.

This means `massEvidence` is NOT bisim-invariant: two populations whose agents are bisimilar
but presented with different syntactic forms may yield different `nonDistinctionWeakness` values.
This presentation dependence is a known limitation of the structural-cost approach.

Future work: investigate invariant mass functions (e.g., normal-form-based measures) or
quotient the pattern space by structural equivalence before computing mass. -/

/-- Obligation 8: Recover fragEvidence2 weakness=4 via the general iSup_sq theorem.

The general theorem `gslt_nonDistinctionWeakness_eq_iSup_sq` proves weakness equals
the supremum of squared weights for ANY `GSLTEvidence`. The specific `fragEvidence2`
(weight 2 on the redex class, 1 elsewhere) was proven to have weakness 4 by direct computation.
This theorem confirms the iSup of squared weights also equals 4, showing the general
framework is consistent with and subsumes the specific fragment proof. -/
theorem frag_iSup_sq_eq_four :
    ⨆ c : BisimQuotient fragGSLT, fragEvidence2.weight c * fragEvidence2.weight c = 4 := by
  rw [← gslt_nonDistinctionWeakness_eq_iSup_sq]
  exact frag_nonDistinctionWeakness_two_eq_four

end Mettapedia.GSLT.Meredith
