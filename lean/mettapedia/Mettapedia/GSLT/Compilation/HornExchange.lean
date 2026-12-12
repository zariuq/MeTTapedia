module

public import Mettapedia.GSLT.Compilation.TransformHornRound
public import Mettapedia.GSLT.Parsing.CanonicalSourceHornElaboration
public import Mettapedia.Languages.MeTTa.PeTTa.Bridges.FiniteHornRound
public import Mettapedia.Data.List.OptionMapM

/-! # One Horn presentation executed by PeTTa and Transform

Ground declarations supply the common seed. A choice of route assigns each
remaining rule to one engine. Each engine sees the same finite snapshot at
the start of a round, and only published conclusions enter the next round.
-/


@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.HornExchange

open Mettapedia.GSLT.Parsing HornCertificate
open Mettapedia.GSLT.LanguageDef.CanonicalSourceGSLT (Source)
open Mettapedia.Languages.MeTTa.PeTTa.Bridges
open Mettapedia.Languages.MeTTa.PeTTa
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting
open HornFactEncoding (Syntax fact readFact)
open FiniteHornRounds
open Mettapedia.Data.List (option_mapM_forall₂ option_mapM_origin)

inductive Route where
  | petta | transform
  deriving DecidableEq

structure Partition where
  seed : List GroundAtom
  petta : Program
  transform : Program

def factRules (program : Program) : Program := program.filter fun rule => rule.body.isEmpty

def routeRules (program : Program) (route : Rule → Route) (target : Route) : Program :=
  program.filter fun rule => !rule.body.isEmpty && decide (route rule = target)

def partition? (program : Program) (route : Rule → Route) : Option Partition := do
  let seed ← (factRules program).mapM fun rule => instantiateAtom [] rule.head
  pure ⟨seed, routeRules program route .petta, routeRules program route .transform⟩

private theorem seed_of_member {rules : Program} {seeds : List GroundAtom}
    (read : rules.mapM (fun rule => instantiateAtom [] rule.head) = some seeds)
    (rule : Rule) (member : rule ∈ rules) :
    ∃ value ∈ seeds, instantiateAtom [] rule.head = some value := by
  have pairs := option_mapM_forall₂ _ _ _ read
  clear read
  induction pairs with
  | nil => simp at member
  | @cons first value rest values built _ ih =>
    rcases List.mem_cons.mp member with rfl | later
    · exact ⟨value, List.mem_cons_self, built⟩
    · obtain ⟨fact, shown, head⟩ := ih later
      exact ⟨fact, List.mem_cons_of_mem _ shown, head⟩

theorem partition_conclusions (program : Program) (route : Rule → Route) (part : Partition)
    (emitted : partition? program route = some part) (known : Set GroundAtom) :
    conclusions program known = conclusions (part.petta ++ part.transform) known ∪ {fact | fact ∈ part.seed} := by
  cases read : (factRules program).mapM (fun rule => instantiateAtom [] rule.head) with
  | none => simp [partition?, read] at emitted
  | some seeds =>
    have shape : (⟨seeds, routeRules program route .petta, routeRules program route .transform⟩ : Partition) = part := by
      simpa [partition?, read] using emitted
    subst part
    ext fact
    constructor
    · rintro ⟨rule, member, bindings, valid, head, body⟩
      cases empty : rule.body.isEmpty with
      | true =>
        have input : rule ∈ factRules program := List.mem_filter.mpr ⟨member, empty⟩
        obtain ⟨value, seeded, instantiated⟩ := seed_of_member read _ input
        have same := Option.some.inj
          ((instantiateAtom_of_extends (HornGroundMatching.Extends.nil bindings) instantiated).symm.trans head)
        exact Or.inr (same ▸ seeded)
      | false =>
        have target : rule ∈ routeRules program route .petta ++ routeRules program route .transform := by
          cases routeIs : route rule <;> simp [routeRules, member, empty, routeIs]
        exact Or.inl ⟨rule, target, bindings, valid, head, body⟩
    · intro member
      rcases member with derived | seed
      · obtain ⟨rule, selected, rest⟩ := derived
        have inBoth := List.mem_append.mp selected
        exact ⟨rule, inBoth.elim (fun found => (List.mem_filter.mp found).1)
          (fun found => (List.mem_filter.mp found).1), rest⟩
      · obtain ⟨rule, selected, initialized⟩ := option_mapM_origin _ _ _ read fact seed
        obtain ⟨member, empty⟩ := List.mem_filter.mp selected
        refine ⟨rule, member, [], by decide, initialized, ?_⟩
        intro premise present
        simp [List.isEmpty_iff.mp empty] at present

theorem partition_leastModel (program : Program) (route : Rule → Route) (part : Partition)
    (emitted : partition? program route = some part) :
    leastModel program ∅ = leastModel (part.petta ++ part.transform) {fact | fact ∈ part.seed} := by
  unfold leastModel
  congr 1
  apply OrderHom.ext
  funext known
  change conclusions program known ∪ ∅ = conclusions (part.petta ++ part.transform) known ∪ {fact | fact ∈ part.seed}
  rw [Set.union_empty]
  exact partition_conclusions program route part emitted known

structure Emission where
  partition : Partition
  petta : List String
  transform : List String

def emit? (sources : List Source) (route : Rule → Route) : Option Emission := do
  let authored ← CanonicalSourceHornElaboration.elaborateProgram? sources
  let partition ← partition? authored route
  let petta ← FiniteHornRound.emit? "&self" partition.petta
  let transform ← TransformHornRound.emit? partition.transform
  pure ⟨partition, petta, transform⟩

/-- The read model of a completed round, projected onto the common facts. -/
def next (partition : Partition) (known : List GroundAtom) : Finset GroundAtom :=
  known.toFinset ∪ (round partition.petta known).toFinset ∪ (round partition.transform known).toFinset

theorem next_exact (partition : Partition) (known : List GroundAtom)
    (pettaSafe : ∀ rule ∈ partition.petta, rangeRestricted rule = true)
    (transformSafe : ∀ rule ∈ partition.transform, rangeRestricted rule = true) :
    (next partition known : Set GroundAtom) =
      {fact | fact ∈ known} ∪ conclusions (partition.petta ++ partition.transform) {fact | fact ∈ known} := by
  ext fact
  rw [conclusions_append]
  change fact ∈ next partition known ↔ fact ∈ known ∨
    (fact ∈ conclusions partition.petta {v | v ∈ known} ∨ fact ∈ conclusions partition.transform {v | v ∈ known})
  simp only [next, Finset.mem_union, List.mem_toFinset, mem_round_iff _ _ pettaSafe, mem_round_iff _ _ transformSafe]
  exact or_assoc

/-- Decode a round at the two engines' execution boundaries. The PeTTa
side evaluates the generated queries. The Transform side settles the
generated read/make rules on the same snapshot. -/
def ExecutedRound (partition : Partition) (known later : List GroundAtom) : Prop :=
  ∃ (program : SpaceSemantics.Program) (state : Effects.State) (payloads : List (List Syntax)) (after : Finset Syntax),
    (Effects.readHandle (.symbol "&self") >>= state.read) = some (known.map (fact "known")) ∧
    List.Forall₂ (fun rule payload =>
      Eval.PureReturns program [] state (FiniteHornRound.ruleQuery "&self" rule) state (.expression payload))
      partition.petta payloads ∧
    Relation.ReflTransGen (RuleSyntax.SetStoreClosure.Step
      (TransformHornRound.effect (rules := partition.transform.map TransformHornRound.compile)))
      (TransformHornRound.initial known) after ∧
    RuleSyntax.SetStoreClosure.Terminal
      (TransformHornRound.effect (rules := partition.transform.map TransformHornRound.compile)) after ∧
    ∀ value, value ∈ later ↔ value ∈ known ∨
      fact "published" value ∈ payloads.flatten ∨ fact "published" value ∈ after

theorem executed_round_exact (partition : Partition) (known later : List GroundAtom)
    (pettaSafe : ∀ rule ∈ partition.petta, rangeRestricted rule = true)
    (transformSafe : ∀ rule ∈ partition.transform, rangeRestricted rule = true)
    (ran : ExecutedRound partition known later) : later.toFinset = next partition known := by
  obtain ⟨program, state, payloads, after, snapshot, queries, transformRun, settled, readback⟩ := ran
  have left := FiniteHornRound.all_queries_return program state "&self" known snapshot partition.petta pettaSafe payloads queries
  have right := TransformHornRound.terminal_round partition.transform known transformSafe after transformRun settled
  have injective : Function.Injective (fact "published") := fun _ _ equal =>
    Option.some.inj (by simpa only [HornFactEncoding.readFact_fact] using congrArg (readFact "published") equal)
  ext value
  simp only [List.mem_toFinset, next, Finset.mem_union] at *
  rw [readback, left, right, TransformHornRound.published_iff]
  simp [List.mem_map, injective.eq_iff, or_assoc]

theorem executed_rounds_at_rest (program : Program) (route : Rule → Route) (partition : Partition)
    (loaded : partition? program route = some partition) (states : ℕ → List GroundAtom)
    (initial : states 0 = partition.seed)
    (pettaSafe : ∀ rule ∈ partition.petta, rangeRestricted rule = true)
    (transformSafe : ∀ rule ∈ partition.transform, rangeRestricted rule = true)
    (n : ℕ) (rounds : ∀ k ≤ n, ExecutedRound partition (states k) (states (k + 1)))
    (settled : (states (n + 1)).toFinset = (states n).toFinset) :
    ((states n).toFinset : Set GroundAtom) = leastModel program ∅ := by
  rw [partition_leastModel program route partition loaded]
  let known (k : ℕ) : Set GroundAtom := (states k).toFinset
  have step (k : ℕ) (within : k ≤ n) :
      known (k + 1) = known k ∪ conclusions (partition.petta ++ partition.transform) (known k) := by
    rw [show known (k + 1) = ((states (k + 1)).toFinset : Set GroundAtom) from rfl,
      executed_round_exact partition _ _ pettaSafe transformSafe (rounds k within), next_exact partition _ pettaSafe transformSafe]
    simp [known]
  refine mixed_stop_exact partition.petta partition.transform {fact | fact ∈ partition.seed} known n
    (by ext fact; simp [known, initial]) (fun k within => ?_) ?_ (fun k within => ?_) ?_
  · rw [step k (Nat.le_of_lt within)]
    exact Set.subset_union_left
  · rw [step n le_rfl]
    exact Set.subset_union_right
  · rw [step k (Nat.le_of_lt within), conclusions_append]
    intro fact member
    rcases member with old | left | right
    · exact Or.inl old
    · exact Or.inr (Or.inl (by
        rw [← Uniform.Glue.relative_fixed (conclusions partition.petta) (known k)]
        exact (conclusions partition.petta).mono le_sup_right left))
    · exact Or.inr (Or.inr (by
        rw [← Uniform.Glue.relative_fixed (conclusions partition.transform) (known k)]
        exact (conclusions partition.transform).mono le_sup_right right))
  · exact congrArg (fun s : Finset GroundAtom => (s : Set GroundAtom)) settled

/-- Successful compilation and a settled trace of the two emitted routes
give exactly the ground queries with finite derivations in the source GSLT. -/
theorem emitted_exchange_reaches_iff (sources : List Source) (route : Rule → Route) (emission : Emission)
    (compiled : emit? sources route = some emission) (states : ℕ → List GroundAtom)
    (initial : states 0 = emission.partition.seed) (n : ℕ)
    (rounds : ∀ k ≤ n, ExecutedRound emission.partition (states k) (states (k + 1)))
    (settled : (states (n + 1)).toFinset = (states n).toFinset) :
    ∃ program, CanonicalSourceHornElaboration.elaborateProgram? sources = some program ∧
      ∀ value, value ∈ states n ↔ ∃ fuel, (HornCertificateGSLT.theory program).MultiStep [(fuel, value)] [] := by
  cases authored : CanonicalSourceHornElaboration.elaborateProgram? sources with
  | none => simp [emit?, authored] at compiled
  | some program =>
    cases loaded : partition? program route with
    | none => simp [emit?, authored, loaded] at compiled
    | some part =>
      cases left : FiniteHornRound.emit? "&self" part.petta with
      | none => simp [emit?, authored, loaded, left] at compiled
      | some queries =>
        cases right : TransformHornRound.emit? part.transform with
        | none => simp [emit?, authored, loaded, left, right] at compiled
        | some rules =>
          have shape : (⟨part, queries, rules⟩ : Emission) = emission := by
            simpa [emit?, authored, loaded, left, right] using compiled
          subst emission
          have leftAdmitted : part.petta.all rangeRestricted = true := by
            by_contra refused
            simp [FiniteHornRound.emit?, refused] at left
          have rightAdmitted : part.transform.all rangeRestricted = true := by
            by_contra refused
            simp [TransformHornRound.emit?, refused] at right
          have model := executed_rounds_at_rest program route part loaded states initial
            (List.all_eq_true.mp leftAdmitted) (List.all_eq_true.mp rightAdmitted) n rounds settled
          refine ⟨program, rfl, fun value => ?_⟩
          rw [← List.mem_toFinset]
          change value ∈ ((states n).toFinset : Set GroundAtom) ↔ _
          rw [model]
          exact leastModel_iff_reachability program value

end Mettapedia.GSLT.Compilation.HornExchange
