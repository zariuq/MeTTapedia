module

public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Data.ENNReal.BigOperators
public import Mathlib.Data.ENNReal.Inv
public import Mathlib.Data.List.Nodup
public import Mettapedia.GSLT.Causality.DoCalculus.TruncatedFactorization
public import Mettapedia.ProbabilityTheory.BayesianNetworks.DSeparation

/-!
# Back-door adjustment for one treatment

On a finite acyclic causal model with one shared value type, the parents of a
treatment are a back-door set whenever the outcome is not itself a parent of
the treatment.  For that set the g-formula collapses to parent adjustment:

`P(y | do(x)) = Σ_{pa} P(y | x, pa) P(pa)`,

provided the treatment's conditional table is positive on every parent row.
The identity is the sum over parent rows of the observational conditional; it
is not claimed for an arbitrary back-door set.

## References

- J. Pearl, *Causality: Models, Reasoning, and Inference* (2nd ed.), Cambridge
  University Press (2009), Ch. 3 (§3.2.3 truncated factorization, Def. 3.3.1
  back-door criterion, Thm. 3.3.2 back-door / parent adjustment).
- J. M. Robins, *A new approach to causal inference in mortality studies with
  a sustained exposure period*, Mathematical Modelling 7(9–12) (1986),
  1393–1512 (g-computation formula).
- D. Koller and N. Friedman, *Probabilistic Graphical Models: Principles and
  Techniques*, MIT Press (2009), Ch. 9 (topological variable elimination).
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Causality.DoCalculus

open Mettapedia.ProbabilityTheory.BayesianNetworks
open BayesianNetwork
open DirectedGraph
open scoped BigOperators ENNReal

variable {V β : Type}
variable [Fintype V] [DecidableEq V]
variable [Fintype β] [DecidableEq β] [MeasurableSpace β]

variable (graph : DirectedGraph V)
variable (hAcyclic : graph.IsAcyclic)
variable [DecidableRel graph.edges]

/-! ## Mutilating the graph -/

/-- Delete every edge that leaves `forbidden`. -/
def deleteOutgoing (forbidden : Finset V) : DirectedGraph V where
  edges u v := graph.edges u v ∧ u ∉ forbidden

/-- Delete every edge that enters `forbidden`. -/
def deleteIncoming (forbidden : Finset V) : DirectedGraph V where
  edges u v := graph.edges u v ∧ v ∉ forbidden

omit [Fintype V] [DecidableEq V] [Fintype β] [DecidableEq β] [MeasurableSpace β]
  [DecidableRel graph.edges] in
/-- A path that uses only a subset of the edges is a path of the original graph. -/
lemma reachable_of_edge_subset {H : DirectedGraph V}
    (hsub : ∀ u v, H.edges u v → graph.edges u v) {a b : V}
    (path : H.Reachable a b) : graph.Reachable a b := by
  induction path with
  | refl => exact reachable_refl graph _
  | step hedge _ ih => exact Path.step (hsub _ _ hedge) ih

include hAcyclic in
omit [Fintype V] [DecidableEq V] [Fintype β] [DecidableEq β] [MeasurableSpace β]
  [DecidableRel graph.edges] in
private lemma isAcyclic_of_edge_subset {H : DirectedGraph V}
    (hsub : ∀ u v, H.edges u v → graph.edges u v) : H.IsAcyclic :=
  fun v ⟨u, hedge, hreach⟩ =>
    hAcyclic v ⟨u, hsub _ _ hedge, reachable_of_edge_subset graph hsub hreach⟩

include hAcyclic in
omit [Fintype V] [DecidableEq V] [Fintype β] [DecidableEq β] [MeasurableSpace β]
  [DecidableRel graph.edges] in
lemma deleteOutgoing_acyclic (forbidden : Finset V) :
    (deleteOutgoing graph forbidden).IsAcyclic :=
  isAcyclic_of_edge_subset graph hAcyclic fun _ _ => And.left

include hAcyclic in
omit [Fintype V] [DecidableEq V] [Fintype β] [DecidableEq β] [MeasurableSpace β]
  [DecidableRel graph.edges] in
lemma deleteIncoming_acyclic (forbidden : Finset V) :
    (deleteIncoming graph forbidden).IsAcyclic :=
  isAcyclic_of_edge_subset graph hAcyclic fun _ _ => And.left

omit [Fintype β] [DecidableEq β] [MeasurableSpace β] in
/-- **Back-door criterion** for one treatment and one outcome.

`Z` contains neither the treatment nor a descendant of it, and in the graph
with the arrows out of the treatment removed, the treatment is fully
d-separated from the outcome by `Z`. In that graph the only surviving paths
are the back-door paths.
-/
structure BackDoorCriterion (treatment outcome : V) (Z : Set V) : Prop where
  avoidsTreatment : ∀ z ∈ Z, z ≠ treatment
  avoidsDescendants : ∀ z ∈ Z, z ∉ graph.descendants treatment
  separated :
    DSeparation.DSeparatedFull (deleteOutgoing graph {treatment}) {treatment} {outcome} Z

include hAcyclic in
omit [Fintype V] [DecidableEq V] [Fintype β] [DecidableEq β] [MeasurableSpace β]
  [DecidableRel graph.edges] in
lemma parent_not_descendant (treatment parent : V)
    (hedge : graph.edges parent treatment) :
    parent ∉ graph.descendants treatment :=
  fun hdesc => hAcyclic parent ⟨treatment, hedge, hdesc.1⟩

include hAcyclic in
omit [Fintype V] [DecidableEq V] [Fintype β] [DecidableEq β] [MeasurableSpace β]
  [DecidableRel graph.edges] in
lemma parent_ne_treatment (treatment parent : V)
    (hedge : graph.edges parent treatment) : parent ≠ treatment :=
  fun h => graph.isAcyclic_irrefl hAcyclic treatment (h ▸ hedge)

omit [Fintype V] [Fintype β] [DecidableEq β] [MeasurableSpace β] [DecidableRel graph.edges] in
/-- An edge out of a vertex whose outgoing edges were deleted has to be incoming. -/
lemma incoming_of_undirected_deleted {forbidden : Finset V} {u v : V}
    (hu : u ∈ forbidden)
    (hedge : DSeparation.UndirectedEdge (deleteOutgoing graph forbidden) u v) :
    graph.edges v u ∧ v ∉ forbidden := by
  rcases hedge with hout | hin
  · exact absurd hout.2 (by simpa using hu)
  · exact hin

include hAcyclic in
omit [Fintype β] [DecidableEq β] [MeasurableSpace β] in
/-- **Parents meet the back-door criterion** when the outcome is not a parent
of the treatment. A direct arrow from the outcome into the treatment is a
back-door path with no intermediate vertex, so no conditioning set blocks it.
-/
theorem parents_satisfy_backDoor (treatment outcome : V)
    (hnotParent : ¬ graph.edges outcome treatment) :
    BackDoorCriterion graph treatment outcome
      (parentsFinset graph treatment : Set V) where
  avoidsTreatment z hz :=
    parent_ne_treatment graph hAcyclic treatment z
      ((mem_parentsFinset_iff graph z treatment).1 hz)
  avoidsDescendants z hz :=
    parent_not_descendant graph hAcyclic treatment z
      ((mem_parentsFinset_iff graph z treatment).1 hz)
  separated := by
    intro x hx y hy hxy ⟨_p, _, hends, hact⟩
    simp only [Set.mem_singleton_iff] at hx hy
    subst hx hy
    exact DSeparation.ActiveTrail.casesOn
      (motive := fun p _ => DSeparation.PathEndpoints p = some (x, y) → False)
      hact
      (fun v hpe => by
        simp only [DSeparation.PathEndpoints, Option.some.injEq, Prod.mk.injEq] at hpe
        exact hxy (hpe.1.symm.trans hpe.2))
      (fun {u v : V} hEdge hpe => by
        simp only [DSeparation.PathEndpoints, List.getLast_singleton,
          Option.some.injEq, Prod.mk.injEq] at hpe
        rcases hpe with ⟨rfl, rfl⟩
        exact hnotParent (incoming_of_undirected_deleted graph
          (Finset.mem_singleton_self u) hEdge).1)
      (fun {a b c : V} {_rest : List V} hab hbc hac hAct _hTail hpe => by
        simp only [DSeparation.PathEndpoints, Option.some.injEq, Prod.mk.injEq] at hpe
        rcases hpe with ⟨rfl, _⟩
        have hedge := (incoming_of_undirected_deleted graph
          (Finset.mem_singleton_self a) hab).1
        have hnotCol :
            ¬ DSeparation.IsCollider (deleteOutgoing graph {a})
              ⟨a, b, c, hab, hbc, hac⟩ :=
          fun hcol => hcol.1.2 (Finset.mem_singleton_self a)
        exact hAct (Or.inl ⟨hnotCol,
          Finset.mem_coe.mpr ((mem_parentsFinset_iff graph b a).2 hedge)⟩))
      hends

/-! ## Elimination of a topological suffix -/

/-- One g-formula factor, with the node's own value written into the store. -/
noncomputable def stepFactor (cpt : (network (β := β) graph hAcyclic).DiscreteCPT)
    (omitNode : V → Bool) (store : V → β) (v : V) (b : β) : ℝ≥0∞ :=
  if omitNode v then 1 else
    cptAt graph hAcyclic cpt v (parentFunOf graph (Function.update store v b) v) b

/-- The factor of a finished configuration. Omitted nodes contribute `1`. -/
noncomputable def piece (cpt : (network (β := β) graph hAcyclic).DiscreteCPT)
    (omitNode : V → Bool) (f : V → β) (v : V) : ℝ≥0∞ :=
  if omitNode v then 1 else cptAt graph hAcyclic cpt v (parentFunOf graph f v) (f v)

/-- Product of the factors at or after position `k` in `order`. -/
noncomputable def suffixProd (cpt : (network (β := β) graph hAcyclic).DiscreteCPT)
    (omitNode : V → Bool) (order : List V) (k : ℕ) (f : V → β) : ℝ≥0∞ :=
  ∏ v, if k ≤ order.idxOf v then piece graph hAcyclic cpt omitNode f v else 1

/-- Sum the conditional table of every node from index `k` on.

A node clamped to `some b` contributes only that value. An omitted node
contributes the constant `1` instead of its conditional table. The recursion
follows `order`; it is the g-formula sum, not a probability parameter.
-/
noncomputable def elim (cpt : (network (β := β) graph hAcyclic).DiscreteCPT)
    (order : List V) (clamp : V → Option β) (omitNode : V → Bool)
    (k : ℕ) (store : V → β) : ℝ≥0∞ :=
  if hk : k < order.length then
    match clamp (order[k]) with
    | some b =>
        stepFactor graph hAcyclic cpt omitNode store (order[k]) b *
          elim cpt order clamp omitNode (k + 1) (Function.update store (order[k]) b)
    | none =>
        ∑ b : β,
          stepFactor graph hAcyclic cpt omitNode store (order[k]) b *
            elim cpt order clamp omitNode (k + 1) (Function.update store (order[k]) b)
  else
    1
termination_by order.length - k

include hAcyclic in
omit [Fintype β] [DecidableEq β] [MeasurableSpace β] in
lemma parentFunOf_update_self (store : V → β) (v : V) (b : β) :
    parentFunOf graph (Function.update store v b) v = parentFunOf graph store v := by
  funext p
  have hne : ↑p ≠ v :=
    parent_ne_treatment graph hAcyclic v p.val ((mem_parentsFinset_iff graph p.val v).1 p.property)
  simp only [parentFunOf, Function.update_of_ne hne]

omit [DecidableEq β] in
lemma elim_of_ge (cpt : (network (β := β) graph hAcyclic).DiscreteCPT)
    (order : List V) (clamp : V → Option β) (omitNode : V → Bool)
    {k : ℕ} (hk : order.length ≤ k) (store : V → β) :
    elim graph hAcyclic cpt order clamp omitNode k store = 1 := by
  conv_lhs => unfold elim
  simp [show ¬ k < order.length by omega]

omit [DecidableEq β] in
lemma elim_some (cpt : (network (β := β) graph hAcyclic).DiscreteCPT)
    (order : List V) (clamp : V → Option β) (omitNode : V → Bool)
    {k : ℕ} (hk : k < order.length) {b : β}
    (hclamp : clamp (order[k]) = some b) (store : V → β) :
    elim graph hAcyclic cpt order clamp omitNode k store =
      stepFactor graph hAcyclic cpt omitNode store (order[k]) b *
        elim graph hAcyclic cpt order clamp omitNode (k + 1)
          (Function.update store (order[k]) b) := by
  conv_lhs => unfold elim
  rw [dif_pos hk]
  simp only [hclamp]

omit [DecidableEq β] in
lemma elim_none (cpt : (network (β := β) graph hAcyclic).DiscreteCPT)
    (order : List V) (clamp : V → Option β) (omitNode : V → Bool)
    {k : ℕ} (hk : k < order.length)
    (hclamp : clamp (order[k]) = none) (store : V → β) :
    elim graph hAcyclic cpt order clamp omitNode k store =
      ∑ b : β,
        stepFactor graph hAcyclic cpt omitNode store (order[k]) b *
          elim graph hAcyclic cpt order clamp omitNode (k + 1)
            (Function.update store (order[k]) b) := by
  conv_lhs => unfold elim
  rw [dif_pos hk]
  simp only [hclamp]

omit [Fintype β] [DecidableEq β] in
lemma stepFactor_of_kept (cpt : (network (β := β) graph hAcyclic).DiscreteCPT)
    (omitNode : V → Bool) (store : V → β) (v : V) (b : β)
    (hkeep : omitNode v = false) :
    stepFactor graph hAcyclic cpt omitNode store v b =
      cptAt graph hAcyclic cpt v (parentFunOf graph store v) b := by
  simp [stepFactor, hkeep, parentFunOf_update_self graph hAcyclic store v b]

omit [DecidableEq β] in
/-- A suffix in which every node is summed and none is omitted totals `1`. -/
lemma elim_open (cpt : (network (β := β) graph hAcyclic).DiscreteCPT)
    (order : List V) (clamp : V → Option β) (omitNode : V → Bool) (k : ℕ)
    (hopen : ∀ i, k ≤ i → (hi : i < order.length) →
      clamp (order[i]'hi) = none ∧ omitNode (order[i]'hi) = false)
    (store : V → β) :
    elim graph hAcyclic cpt order clamp omitNode k store = 1 := by
  suffices ∀ n k store, order.length - k = n →
      (∀ i, k ≤ i → (hi : i < order.length) →
        clamp (order[i]'hi) = none ∧ omitNode (order[i]'hi) = false) →
      elim graph hAcyclic cpt order clamp omitNode k store = 1 from
    this (order.length - k) k store rfl hopen
  intro n
  induction n with
  | zero =>
      intro k store hn _
      exact elim_of_ge graph hAcyclic cpt order clamp omitNode (by omega) store
  | succ n ih =>
      intro k store hn hopen
      have hk : k < order.length := by omega
      have hhere := hopen k le_rfl hk
      rw [elim_none graph hAcyclic cpt order clamp omitNode hk hhere.1 store]
      have htail : ∀ b, elim graph hAcyclic cpt order clamp omitNode (k + 1)
          (Function.update store (order[k]) b) = 1 :=
        fun _ => ih (k + 1) _ (by omega) fun i hi hlen => hopen i (by omega) hlen
      simp_rw [htail, mul_one, stepFactor_of_kept graph hAcyclic cpt omitNode store _ _ hhere.2]
      exact BayesianNetwork.DiscreteCPT.pmf_sum_eq_one _

/-- The store agrees with every clamp on the strict prefix of `order`. -/
def PrefixMatches (clamp : V → Option β) (order : List V) (k : ℕ) (store : V → β) : Prop :=
  ∀ i, i < k → ∀ hi : i < order.length,
    ∀ b, clamp (order[i]'hi) = some b → store (order[i]'hi) = b

/-- `f` agrees with `store` on the strict prefix. -/
def prefixAgreeBool (order : List V) (k : ℕ) (store f : V → β) : Bool :=
  (List.range k).all fun i =>
    if h : i < order.length then decide (f (order[i]'h) = store (order[i]'h)) else true

/-- `f` agrees with every clamped coordinate. -/
def clampAgreeBool (clamp : V → Option β) (f : V → β) : Bool :=
  decide (∀ v b, clamp v = some b → f v = b)

omit [Fintype V] [Fintype β] [DecidableEq β] [MeasurableSpace β] [DecidableRel graph.edges] in
lemma list_all_true_iff {α : Type} (l : List α) (p : α → Bool) :
    l.all p = true ↔ ∀ a ∈ l, p a = true :=
  List.all_eq_true

omit [Fintype V] [DecidableEq V] [Fintype β] [MeasurableSpace β] in
lemma prefixAgreeBool_iff (order : List V) (k : ℕ) (store f : V → β) :
    prefixAgreeBool order k store f = true ↔
      ∀ i, i < k → ∀ hi : i < order.length, f (order[i]'hi) = store (order[i]'hi) := by
  unfold prefixAgreeBool
  rw [List.all_eq_true]
  constructor
  · intro h i hi hlen
    have hbit := h i (List.mem_range.mpr hi)
    rw [dif_pos hlen] at hbit
    exact of_decide_eq_true hbit
  · intro h i hi
    rw [List.mem_range] at hi
    split_ifs with hlen
    · exact decide_eq_true (h i hi hlen)
    · rfl

omit [DecidableEq V] [MeasurableSpace β] in
lemma clampAgreeBool_iff (clamp : V → Option β) (f : V → β) :
    clampAgreeBool clamp f = true ↔ ∀ v b, clamp v = some b → f v = b := by
  simp [clampAgreeBool]

omit [Fintype V] [Fintype β] [MeasurableSpace β] in
lemma idx_get (order : List V) (hnodup : order.Nodup) {k : ℕ} (hk : k < order.length) :
    order.idxOf (order[k]'hk) = k := by
  simpa using List.get_idxOf (l := order) hnodup ⟨k, hk⟩

omit [Fintype V] [DecidableEq V] [Fintype β] [MeasurableSpace β] in
lemma prefix_ne_current (order : List V) (hnodup : order.Nodup)
    {k : ℕ} (hk : k < order.length) {i : ℕ} (hi : i < k) (hlen : i < order.length) :
    order[i]'hlen ≠ order[k]'hk := by
  intro heq
  have := (List.nodup_iff_injective_get.1 hnodup)
    (show order.get ⟨i, hlen⟩ = order.get ⟨k, hk⟩ by simpa using heq)
  exact ne_of_lt hi (Fin.ext_iff.mp this)

omit [Fintype V] [Fintype β] [MeasurableSpace β] in
lemma prefixAgreeBool_succ_update (order : List V) (hnodup : order.Nodup)
    {k : ℕ} (hk : k < order.length) (store f : V → β) (b : β) :
    prefixAgreeBool order (k + 1) (Function.update store (order[k]) b) f = true ↔
      prefixAgreeBool order k store f = true ∧ f (order[k]) = b := by
  rw [prefixAgreeBool_iff, prefixAgreeBool_iff]
  constructor
  · intro h
    refine ⟨fun i hi hlen => ?_, ?_⟩
    · have hne := prefix_ne_current order hnodup hk hi hlen
      simpa [Function.update_of_ne hne] using h i (Nat.lt_succ_of_lt hi) hlen
    · simpa [Function.update_self] using h k (Nat.lt_succ_self k) hk
  · rintro ⟨h1, h2⟩ i hi hlen
    by_cases hik : i < k
    · have hne := prefix_ne_current order hnodup hk hik hlen
      simpa [Function.update_of_ne hne] using h1 i hik hlen
    · obtain rfl : i = k := by omega
      simpa [Function.update_self] using h2

omit [Fintype V] [Fintype β] [DecidableEq β] [MeasurableSpace β] in
private lemma prefixMatches_succ_update (clamp : V → Option β) (order : List V)
    (hnodup : order.Nodup) {k : ℕ} (hk : k < order.length) (store : V → β) (b : β)
    (hpre : PrefixMatches clamp order k store)
    (hAt : ∀ c, clamp (order[k]'hk) = some c → b = c) :
    PrefixMatches clamp order (k + 1) (Function.update store (order[k]'hk) b) := by
  intro i hi hlen c hc
  by_cases hik : i < k
  · rw [Function.update_of_ne (prefix_ne_current order hnodup hk hik hlen)]
    exact hpre i hik hlen c hc
  · obtain rfl : i = k := by omega
    rw [Function.update_self]
    exact hAt c hc

omit [MeasurableSpace β] in
private lemma gate_succ_iff (clamp : V → Option β) (order : List V) (hnodup : order.Nodup)
    {k : ℕ} (hk : k < order.length) (store f : V → β) (b : β) :
    (prefixAgreeBool order (k + 1) (Function.update store (order[k]'hk) b) f &&
        clampAgreeBool clamp f) = true ↔
      (prefixAgreeBool order k store f && clampAgreeBool clamp f) = true ∧
        f (order[k]'hk) = b := by
  simp only [Bool.and_eq_true, prefixAgreeBool_succ_update order hnodup hk store f b]
  tauto

omit [Fintype β] [DecidableEq β] in
lemma suffixProd_of_ge (cpt : (network (β := β) graph hAcyclic).DiscreteCPT)
    (omitNode : V → Bool) (order : List V)
    (hmem : ∀ v, v ∈ order) {k : ℕ} (hk : order.length ≤ k) (f : V → β) :
    suffixProd graph hAcyclic cpt omitNode order k f = 1 := by
  refine Finset.prod_eq_one fun v _ => ?_
  have hlt : order.idxOf v < order.length := List.idxOf_lt_length_iff.mpr (hmem v)
  simp [show ¬ k ≤ order.idxOf v by omega]

omit [Fintype β] [DecidableEq β] in
lemma suffixProd_succ (cpt : (network (β := β) graph hAcyclic).DiscreteCPT)
    (omitNode : V → Bool) (order : List V) (hnodup : order.Nodup)
    (hmem : ∀ v, v ∈ order) {k : ℕ} (hk : k < order.length) (f : V → β) :
    suffixProd graph hAcyclic cpt omitNode order k f =
      piece graph hAcyclic cpt omitNode f (order[k]) *
        suffixProd graph hAcyclic cpt omitNode order (k + 1) f := by
  unfold suffixProd
  set v0 : V := order[k]
  have hidx : order.idxOf v0 = k := idx_get order hnodup hk
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ v0)]
  simp only [hidx, le_refl, ite_true]
  congr 1
  rw [← Finset.prod_erase Finset.univ (a := v0) (by simp [hidx])]
  refine Finset.prod_congr rfl fun v hv => ?_
  have hne : order.idxOf v ≠ k := fun heq =>
    (Finset.mem_erase.mp hv).1 <| by
      have hlt : order.idxOf v < order.length := List.idxOf_lt_length_iff.mpr (hmem v)
      simpa [v0, heq, hk] using (List.getElem_idxOf hlt).symm
  have hiff : k ≤ order.idxOf v ↔ k + 1 ≤ order.idxOf v := by omega
  simp [hiff]

omit [Fintype β] in
lemma parentFunOf_of_prefix (order : List V)
    (horder : (network (β := β) graph hAcyclic).IsTopologicalOrder order)
    {v : V} {k : ℕ} (hk : order.idxOf v = k) (store f : V → β)
    (hpref : prefixAgreeBool order k store f = true) :
    parentFunOf graph f v = parentFunOf graph store v := by
  funext p
  have hlt : order.idxOf p.val < k := by
    simpa [hk] using idxOf_parent_lt graph hAcyclic order horder p
  have hlen : order.idxOf p.val < order.length :=
    List.idxOf_lt_length_iff.mpr (horder.2.1 p.val)
  have hagree := (prefixAgreeBool_iff order k store f).1 hpref (order.idxOf p.val) hlt hlen
  simpa [parentFunOf, List.getElem_idxOf hlen] using hagree

omit [Fintype β] in
lemma piece_eq_stepFactor_of_prefix (cpt : (network (β := β) graph hAcyclic).DiscreteCPT)
    (omitNode : V → Bool) (order : List V)
    (horder : (network (β := β) graph hAcyclic).IsTopologicalOrder order)
    {v : V} {k : ℕ} (hk : order.idxOf v = k) (store f : V → β)
    (hpref : prefixAgreeBool order k store f = true) :
    piece graph hAcyclic cpt omitNode f v =
      stepFactor graph hAcyclic cpt omitNode store v (f v) := by
  unfold piece stepFactor
  by_cases homit : omitNode v
  · simp [homit]
  · simp only [homit]
    rw [parentFunOf_update_self graph hAcyclic store v (f v),
      parentFunOf_of_prefix graph hAcyclic order horder hk store f hpref]

/-- The g-formula sum is the topological elimination. -/
theorem elim_eq_sum (cpt : (network (β := β) graph hAcyclic).DiscreteCPT)
    (order : List V)
    (horder : (network (β := β) graph hAcyclic).IsTopologicalOrder order)
    (clamp : V → Option β) (omitNode : V → Bool) (k : ℕ) (store : V → β)
    (hpre : PrefixMatches clamp order k store) :
    elim graph hAcyclic cpt order clamp omitNode k store =
      ∑ f : V → β,
        if prefixAgreeBool order k store f && clampAgreeBool clamp f then
          suffixProd graph hAcyclic cpt omitNode order k f else 0 := by
  have hnodup : order.Nodup := horder.1
  have hmem : ∀ v, v ∈ order := horder.2.1
  suffices ∀ n k store, order.length - k = n → PrefixMatches clamp order k store →
      elim graph hAcyclic cpt order clamp omitNode k store =
        ∑ f, if prefixAgreeBool order k store f && clampAgreeBool clamp f then
          suffixProd graph hAcyclic cpt omitNode order k f else 0 from
    this (order.length - k) k store rfl hpre
  intro n
  induction n with
  | zero =>
      intro k store hn hpre
      have hk : order.length ≤ k := by omega
      rw [elim_of_ge graph hAcyclic cpt order clamp omitNode hk store]
      have hstoreClamp : clampAgreeBool clamp store = true := by
        rw [clampAgreeBool_iff]
        intro v b hb
        have hlen : order.idxOf v < order.length := List.idxOf_lt_length_iff.mpr (hmem v)
        have hmatch := hpre (order.idxOf v) (by omega) hlen b (by simpa [List.getElem_idxOf hlen] using hb)
        simpa [List.getElem_idxOf hlen] using hmatch
      have honly : ∀ f,
          (prefixAgreeBool order k store f && clampAgreeBool clamp f) = true ↔ f = store := by
        intro f
        constructor
        · intro h
          rw [Bool.and_eq_true] at h
          funext v
          have hlen : order.idxOf v < order.length := List.idxOf_lt_length_iff.mpr (hmem v)
          simpa [List.getElem_idxOf hlen] using
            (prefixAgreeBool_iff order k store f).1 h.1 (order.idxOf v) (by omega) hlen
        · rintro rfl
          have hpref : prefixAgreeBool order k f f = true :=
            (prefixAgreeBool_iff order k f f).2 fun _ _ _ => rfl
          simp [hpref, hstoreClamp]
      rw [show (1 : ℝ≥0∞) = ∑ f : V → β, if f = store then (1 : ℝ≥0∞) else 0 by simp]
      refine Finset.sum_congr rfl fun f _ => ?_
      by_cases hf : f = store
      · subst hf
        simp [(honly f).2 rfl, suffixProd_of_ge graph hAcyclic cpt omitNode order hmem hk f]
      · simp [hf, mt (honly f).1 hf]
  | succ n ih =>
      intro k store hn hpre
      have hk : k < order.length := by omega
      have hidx : order.idxOf (order[k]'hk) = k := idx_get order hnodup hk
      cases hclamp : clamp (order[k]'hk) with
      | some b =>
          rw [elim_some graph hAcyclic cpt order clamp omitNode hk hclamp store]
          have hpre' := prefixMatches_succ_update clamp order hnodup hk store b hpre
            (fun _ hc => Option.some.inj (hclamp.symm.trans hc))
          rw [ih (k + 1) _ (by omega) hpre', Finset.mul_sum]
          refine Finset.sum_congr rfl fun f _ => ?_
          have hgate := gate_succ_iff clamp order hnodup hk store f b
          by_cases hind : prefixAgreeBool order k store f && clampAgreeBool clamp f
          · have hboth : prefixAgreeBool order k store f = true ∧ clampAgreeBool clamp f = true :=
              Bool.and_eq_true _ _ ▸ hind
            have hvb : f (order[k]'hk) = b := (clampAgreeBool_iff clamp f).1 hboth.2 _ b hclamp
            simp only [hind, hgate.2 ⟨hind, hvb⟩, ite_true]
            rw [suffixProd_succ graph hAcyclic cpt omitNode order hnodup hmem hk f,
              piece_eq_stepFactor_of_prefix graph hAcyclic cpt omitNode order horder
                hidx store f hboth.1, hvb]
          · have hind' : ¬ (prefixAgreeBool order (k + 1)
                (Function.update store (order[k]'hk) b) f && clampAgreeBool clamp f) = true :=
              fun h => hind (hgate.1 h).1
            simp [hind, hind']
      | none =>
          rw [elim_none graph hAcyclic cpt order clamp omitNode hk hclamp store]
          have hpreb : ∀ b, PrefixMatches clamp order (k + 1)
              (Function.update store (order[k]'hk) b) :=
            fun b => prefixMatches_succ_update clamp order hnodup hk store b hpre
              (fun _ hc => by simp [hclamp] at hc)
          have hmul : ∀ b,
              stepFactor graph hAcyclic cpt omitNode store (order[k]'hk) b *
                  elim graph hAcyclic cpt order clamp omitNode (k + 1)
                    (Function.update store (order[k]'hk) b) =
                ∑ f,
                  if prefixAgreeBool order (k + 1) (Function.update store (order[k]'hk) b) f &&
                      clampAgreeBool clamp f then
                    stepFactor graph hAcyclic cpt omitNode store (order[k]'hk) b *
                      suffixProd graph hAcyclic cpt omitNode order (k + 1) f else 0 := by
            intro b
            rw [ih (k + 1) _ (by omega) (hpreb b), Finset.mul_sum]
            refine Finset.sum_congr rfl fun f _ => ?_
            split_ifs <;> simp
          simp_rw [hmul]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun f _ => ?_
          by_cases hbase : prefixAgreeBool order k store f && clampAgreeBool clamp f
          · have hsumb :
                (∑ b, if prefixAgreeBool order (k + 1)
                      (Function.update store (order[k]'hk) b) f && clampAgreeBool clamp f then
                    stepFactor graph hAcyclic cpt omitNode store (order[k]'hk) b *
                      suffixProd graph hAcyclic cpt omitNode order (k + 1) f else 0) =
                  stepFactor graph hAcyclic cpt omitNode store (order[k]'hk) (f (order[k]'hk)) *
                    suffixProd graph hAcyclic cpt omitNode order (k + 1) f := by
              have hterm : ∀ b,
                  (if prefixAgreeBool order (k + 1)
                        (Function.update store (order[k]'hk) b) f && clampAgreeBool clamp f then
                      stepFactor graph hAcyclic cpt omitNode store (order[k]'hk) b *
                        suffixProd graph hAcyclic cpt omitNode order (k + 1) f else 0) =
                    if b = f (order[k]'hk) then
                      stepFactor graph hAcyclic cpt omitNode store (order[k]'hk) (f (order[k]'hk)) *
                        suffixProd graph hAcyclic cpt omitNode order (k + 1) f else 0 := by
                intro b
                have hpart := gate_succ_iff clamp order hnodup hk store f b
                by_cases hb : b = f (order[k]'hk)
                · subst hb; simp [hpart.2 ⟨hbase, rfl⟩]
                · have hz : ¬ (prefixAgreeBool order (k + 1)
                      (Function.update store (order[k]'hk) b) f && clampAgreeBool clamp f) = true :=
                    fun h => hb (hpart.1 h).2.symm
                  simp [hb, hz]
              simp_rw [hterm]
              simp
            have hboth : prefixAgreeBool order k store f = true ∧ clampAgreeBool clamp f = true :=
              Bool.and_eq_true _ _ ▸ hbase
            simp only [hsumb, hbase, ite_true]
            rw [suffixProd_succ graph hAcyclic cpt omitNode order hnodup hmem hk f,
              piece_eq_stepFactor_of_prefix graph hAcyclic cpt omitNode order horder
                hidx store f hboth.1]
          · simp only [hbase, Bool.false_eq_true, ite_false]
            refine Finset.sum_eq_zero fun b _ => ?_
            have hz : ¬ (prefixAgreeBool order (k + 1)
                (Function.update store (order[k]'hk) b) f && clampAgreeBool clamp f) = true :=
              fun h => hbase ((gate_succ_iff clamp order hnodup hk store f b).1 h).1
            simp [hz]

omit [DecidableEq β] in
lemma elim_agree_treatment (cpt : (network (β := β) graph hAcyclic).DiscreteCPT)
    (order : List V) (hnodup : order.Nodup) (clamp clamp' : V → Option β)
    (omitNode : V → Bool) (t : V) (x x' : β)
    (hidx : order.idxOf t < order.length) (hget : order[order.idxOf t] = t)
    (hct : clamp t = some x) (hct' : clamp' t = some x')
    (homit : omitNode t = true)
    (hafterO : ∀ i, order.idxOf t < i → (hi : i < order.length) →
      omitNode (order[i]'hi) = false)
    (hafterC : ∀ i, order.idxOf t < i → (hi : i < order.length) →
      clamp (order[i]'hi) = none)
    (hafterC' : ∀ i, order.idxOf t < i → (hi : i < order.length) →
      clamp' (order[i]'hi) = none)
    (hoff : ∀ v, v ≠ t → clamp v = clamp' v) :
    ∀ k, k ≤ order.idxOf t → ∀ store,
      elim graph hAcyclic cpt order clamp omitNode k store =
        elim graph hAcyclic cpt order clamp' omitNode k store := by
  intro k hk
  suffices ∀ n k, order.idxOf t - k = n → k ≤ order.idxOf t → ∀ store,
      elim graph hAcyclic cpt order clamp omitNode k store =
        elim graph hAcyclic cpt order clamp' omitNode k store from
    this (order.idxOf t - k) k rfl hk
  intro n
  induction n with
  | zero =>
      intro k hn hk store
      obtain rfl : k = order.idxOf t := by omega
      have htail := elim_open graph hAcyclic cpt order clamp omitNode (order.idxOf t + 1)
        fun i hi hlen => ⟨hafterC i (by omega) hlen, hafterO i (by omega) hlen⟩
      have htail' := elim_open graph hAcyclic cpt order clamp' omitNode (order.idxOf t + 1)
        fun i hi hlen => ⟨hafterC' i (by omega) hlen, hafterO i (by omega) hlen⟩
      rw [elim_some graph hAcyclic cpt order clamp omitNode hidx (by simpa [hget] using hct),
        elim_some graph hAcyclic cpt order clamp' omitNode hidx (by simpa [hget] using hct')]
      simp [homit, stepFactor, hget, htail, htail']
  | succ n ih =>
      intro k hn hk store
      have hlen : k < order.length := by omega
      have hvne : order[k] ≠ t := fun heq => by
        have := idx_get order hnodup hlen
        rw [heq] at this; omega
      have hsame : clamp (order[k]) = clamp' (order[k]) := hoff _ hvne
      cases hclamp : clamp (order[k]) with
      | some b =>
          rw [elim_some graph hAcyclic cpt order clamp omitNode hlen hclamp,
            elim_some graph hAcyclic cpt order clamp' omitNode hlen (hsame ▸ hclamp)]
          simp_rw [ih (k + 1) (by omega) (by omega)]
      | none =>
          rw [elim_none graph hAcyclic cpt order clamp omitNode hlen hclamp,
            elim_none graph hAcyclic cpt order clamp' omitNode hlen (hsame ▸ hclamp)]
          refine Finset.sum_congr rfl fun _ _ => ?_
          simp_rw [ih (k + 1) (by omega) (by omega)]

/-! ## Parent adjustment -/

/-- Product of every conditional table except the treatment's. -/
noncomputable def exceptWeight (cpt : (network (β := β) graph hAcyclic).DiscreteCPT)
    (treatment : V) (f : V → β) : ℝ≥0∞ :=
  ∏ v, if v = treatment then 1 else
    cptAt graph hAcyclic cpt v (parentFunOf graph f v) (f v)

/-- `f` gives the parents of `treatment` the row `pa`. -/
def parentsMatch (treatment : V) (pa : ParentFun (β := β) graph treatment) (f : V → β) : Bool :=
  decide (∀ u, (hu : u ∈ parentsFinset graph treatment) → f u = pa ⟨u, hu⟩)

omit [Fintype β] [MeasurableSpace β] in
lemma parentsMatch_iff (treatment : V) (pa : ParentFun (β := β) graph treatment) (f : V → β) :
    parentsMatch graph treatment pa f = true ↔ parentFunOf graph f treatment = pa := by
  unfold parentsMatch parentFunOf
  simp only [decide_eq_true_eq]
  exact ⟨fun h => funext fun p => h p.val p.property,
    fun h u hu => congrFun h ⟨u, hu⟩⟩

omit [Fintype β] [MeasurableSpace β] in
lemma parentsMatch_parentFun (treatment : V) (f : V → β) :
    parentsMatch graph treatment (parentFunOf graph f treatment) f = true :=
  (parentsMatch_iff graph treatment (parentFunOf graph f treatment) f).2 rfl

/-- Clamp the treatment and its parents; leave every other node free. -/
def clampParents (treatment : V) (x : β) (pa : ParentFun (β := β) graph treatment)
    (v : V) : Option β :=
  if v = treatment then some x else
    if hv : v ∈ parentsFinset graph treatment then some (pa ⟨v, hv⟩) else none

include hAcyclic in
omit [MeasurableSpace β] in
lemma clampAgree_clampParents_iff (treatment : V) (x : β)
    (pa : ParentFun (β := β) graph treatment) (f : V → β) :
    clampAgreeBool (clampParents graph treatment x pa) f = true ↔
      parentsMatch graph treatment pa f = true ∧ f treatment = x := by
  rw [clampAgreeBool_iff, parentsMatch_iff]
  constructor
  · intro h
    refine ⟨funext fun p => ?_, h treatment x (by simp [clampParents])⟩
    have hne : ↑p ≠ treatment :=
      parent_ne_treatment graph hAcyclic treatment p.val
        ((mem_parentsFinset_iff graph p.val treatment).1 p.property)
    simpa [parentFunOf] using h p.val (pa p) (by simp [clampParents, hne, p.property])
  · rintro ⟨hpa, hx⟩ v b hb
    by_cases hv : v = treatment
    · subst hv; simp only [clampParents, ite_true, Option.some.injEq] at hb; exact hb ▸ hx
    · simp only [clampParents, hv, ite_false] at hb
      split_ifs at hb with hp
      cases hb; simpa [parentFunOf] using congrFun hpa ⟨v, hp⟩

omit [Fintype β] [DecidableEq β] in
lemma exceptWeight_eq_suffixProd (cpt : (network (β := β) graph hAcyclic).DiscreteCPT)
    (order : List V) (_hmem : ∀ v, v ∈ order) (treatment : V) (f : V → β) :
    exceptWeight graph hAcyclic cpt treatment f =
      suffixProd graph hAcyclic cpt (fun v => decide (v = treatment)) order 0 f := by
  unfold exceptWeight suffixProd piece
  refine Finset.prod_congr rfl fun v _ => by simp

omit [Fintype β] [DecidableEq β] in
lemma except_ne_top (cpt : (network (β := β) graph hAcyclic).DiscreteCPT)
    (treatment : V) (f : V → β) :
    exceptWeight graph hAcyclic cpt treatment f ≠ ∞ := by
  refine ENNReal.prod_ne_top fun v _ => ?_
  split_ifs
  · exact ENNReal.one_ne_top
  · exact (cpt.cpt v _).apply_ne_top _

omit [Fintype β] [DecidableEq β] in
lemma jointWeight_eq_except (cpt : (network (β := β) graph hAcyclic).DiscreteCPT)
    (treatment : V) (f : V → β) :
    cpt.jointWeight f =
      cptAt graph hAcyclic cpt treatment (parentFunOf graph f treatment) (f treatment) *
        exceptWeight graph hAcyclic cpt treatment f := by
  have hjoint : cpt.jointWeight f =
      ∏ v, cptAt graph hAcyclic cpt v (parentFunOf graph f v) (f v) :=
    Finset.prod_congr rfl fun v _ => (cptAt_eq_nodeProb graph hAcyclic cpt f v).symm
  rw [hjoint, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ treatment)]
  congr 1
  unfold exceptWeight
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ treatment)]
  simp only [ite_true, one_mul]
  exact Finset.prod_congr rfl fun v hv => by simp [(Finset.mem_erase.mp hv).1]

/-- Sum of the g-formula over configurations with treatment `x` and parent row `pa`. -/
noncomputable def allSlice (cpt : (network (β := β) graph hAcyclic).DiscreteCPT)
    (treatment : V) (x : β) (pa : ParentFun (β := β) graph treatment) : ℝ≥0∞ :=
  ∑ f, if parentsMatch graph treatment pa f && decide (f treatment = x) then
    exceptWeight graph hAcyclic cpt treatment f else 0

/-- The same sum, further restricted to outcome `y`. -/
noncomputable def outcomeSlice (cpt : (network (β := β) graph hAcyclic).DiscreteCPT)
    (treatment outcome : V) (x y : β) (pa : ParentFun (β := β) graph treatment) : ℝ≥0∞ :=
  ∑ f, if parentsMatch graph treatment pa f && decide (f treatment = x) &&
      decide (f outcome = y) then
    exceptWeight graph hAcyclic cpt treatment f else 0

lemma allSlice_ne_top (cpt : (network (β := β) graph hAcyclic).DiscreteCPT)
    (treatment : V) (x : β) (pa : ParentFun (β := β) graph treatment) :
    allSlice graph hAcyclic cpt treatment x pa ≠ ∞ :=
  ENNReal.sum_ne_top.2 fun f _ => by
    split_ifs
    · exact except_ne_top graph hAcyclic cpt treatment f
    · exact ENNReal.zero_ne_top

lemma outcomeSlice_ne_top (cpt : (network (β := β) graph hAcyclic).DiscreteCPT)
    (treatment outcome : V) (x y : β) (pa : ParentFun (β := β) graph treatment) :
    outcomeSlice graph hAcyclic cpt treatment outcome x y pa ≠ ∞ :=
  ENNReal.sum_ne_top.2 fun f _ => by
    split_ifs
    · exact except_ne_top graph hAcyclic cpt treatment f
    · exact ENNReal.zero_ne_top

lemma outcomeSlice_le_allSlice (cpt : (network (β := β) graph hAcyclic).DiscreteCPT)
    (treatment outcome : V) (x y : β) (pa : ParentFun (β := β) graph treatment) :
    outcomeSlice graph hAcyclic cpt treatment outcome x y pa ≤
      allSlice graph hAcyclic cpt treatment x pa := by
  refine Finset.sum_le_sum fun f _ => ?_
  by_cases h : parentsMatch graph treatment pa f && decide (f treatment = x)
  · by_cases hy : decide (f outcome = y) <;> simp [h, hy]
  · simp [h]

/-- **Parent slice of the g-formula, for one supplied topological order.**

Omitting the treatment factor and summing every non-parent does not depend on
the value written at the treatment. Parents occur before the treatment, and
every later conditional table sums to `1`.
-/
theorem allSlice_indep_treatment_of_order
    (cpt : (network (β := β) graph hAcyclic).DiscreteCPT)
    (order : List V)
    (horder : (network (β := β) graph hAcyclic).IsTopologicalOrder order)
    (treatment : V) (x x' : β) (pa : ParentFun (β := β) graph treatment) :
    allSlice graph hAcyclic cpt treatment x pa =
      allSlice graph hAcyclic cpt treatment x' pa := by
  let omitNode : V → Bool := fun v => decide (v = treatment)
  have hmem : ∀ v, v ∈ order := horder.2.1
  have hlen : order.idxOf treatment < order.length :=
    List.idxOf_lt_length_iff.mpr (hmem treatment)
  have hget : order[order.idxOf treatment] = treatment := List.getElem_idxOf hlen
  have hafterNe : ∀ i, order.idxOf treatment < i → (hi : i < order.length) →
      (order[i]'hi) ≠ treatment := fun i hi hi' heq =>
    Nat.ne_of_lt hi (by simpa [heq] using idx_get order horder.1 hi')
  have hafterC : ∀ x0 i, order.idxOf treatment < i → (hi : i < order.length) →
      clampParents graph treatment x0 pa (order[i]'hi) = none := by
    intro x0 i hi hi'
    have hnotParent : (order[i]'hi') ∉ parentsFinset graph treatment := fun hp => by
      have hlt := idxOf_parent_lt graph hAcyclic order horder ⟨order[i]'hi', hp⟩
      rw [idx_get order horder.1 hi'] at hlt
      exact Nat.lt_irrefl i (Nat.lt_trans hlt hi)
    simp [clampParents, hafterNe i hi hi', hnotParent]
  have hgate : ∀ x0 f,
      (prefixAgreeBool order 0 (fun _ => x) f &&
          clampAgreeBool (clampParents graph treatment x0 pa) f) =
        (parentsMatch graph treatment pa f && decide (f treatment = x0)) := by
    intro x0 f
    have hpref : prefixAgreeBool order 0 (fun _ => x) f = true :=
      (prefixAgreeBool_iff order 0 (fun _ => x) f).2 fun _ hi => by omega
    rw [hpref, Bool.true_and, Bool.eq_iff_iff]
    simp [clampAgree_clampParents_iff graph hAcyclic treatment x0 pa f]
  have hempty : ∀ clamp, PrefixMatches clamp order 0 (fun _ => x) := fun _ _ hi => by omega
  have hEx := elim_eq_sum graph hAcyclic cpt order horder
    (clampParents graph treatment x pa) omitNode 0 (fun _ => x) (hempty _)
  have hEx' := elim_eq_sum graph hAcyclic cpt order horder
    (clampParents graph treatment x' pa) omitNode 0 (fun _ => x) (hempty _)
  unfold allSlice
  simp_rw [← hgate x, ← hgate x',
    exceptWeight_eq_suffixProd graph hAcyclic cpt order hmem treatment]
  rw [← hEx, ← hEx']
  exact elim_agree_treatment graph hAcyclic cpt order horder.1
    (clampParents graph treatment x pa) (clampParents graph treatment x' pa)
    omitNode treatment x x' hlen hget (by simp [clampParents]) (by simp [clampParents])
    (by simp [omitNode])
    (fun i hi hi' => by simp [omitNode, hafterNe i hi hi'])
    (hafterC x) (hafterC x') (fun v hv => by simp [clampParents, hv])
    0 (Nat.zero_le _) (fun _ => x)

omit [MeasurableSpace β] in
/-- Mass of `do(treatment = x)` on the configurations with outcome `y`. -/
noncomputable def interventionalMass (cpt : (network (β := β) graph hAcyclic).DiscreteCPT)
    (treatment outcome : V) (x y : β) : ℝ≥0∞ :=
  ∑ f, if decide (f outcome = y) then
    truncatedWeight graph hAcyclic cpt (fun v => if v = treatment then some x else none) f else 0

omit [Fintype β] in
lemma truncatedWeight_do_eq_except (cpt : (network (β := β) graph hAcyclic).DiscreteCPT)
    (treatment : V) (x : β) (f : V → β) :
    truncatedWeight graph hAcyclic cpt (fun v => if v = treatment then some x else none) f =
      if f treatment = x then exceptWeight graph hAcyclic cpt treatment f else 0 := by
  unfold truncatedWeight exceptWeight truncatedFactor
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ treatment)]
  simp only [ite_true]
  by_cases hfx : f treatment = x
  · simp only [hfx, ite_true, one_mul]
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ treatment)]
    simp only [ite_true, one_mul]
    exact Finset.prod_congr rfl fun v hv => by simp [(Finset.mem_erase.mp hv).1]
  · simp [hfx]

lemma interventionalMass_eq_slices (cpt : (network (β := β) graph hAcyclic).DiscreteCPT)
    (treatment outcome : V) (x y : β) :
    interventionalMass graph hAcyclic cpt treatment outcome x y =
      ∑ pa : ParentFun (β := β) graph treatment,
        outcomeSlice graph hAcyclic cpt treatment outcome x y pa := by
  unfold interventionalMass outcomeSlice
  simp_rw [truncatedWeight_do_eq_except graph hAcyclic cpt treatment x]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun f _ => ?_
  classical
  have hpa : ∀ pa,
      (if parentsMatch graph treatment pa f && decide (f treatment = x) &&
          decide (f outcome = y) then exceptWeight graph hAcyclic cpt treatment f else 0) =
        if pa = parentFunOf graph f treatment then
          (if decide (f treatment = x) && decide (f outcome = y) then
            exceptWeight graph hAcyclic cpt treatment f else 0) else 0 := by
    intro pa
    by_cases hrow : pa = parentFunOf graph f treatment
    · subst hrow; simp [parentsMatch_parentFun]
    · have hf : parentsMatch graph treatment pa f = false :=
        Bool.eq_false_iff.mpr fun h => hrow ((parentsMatch_iff graph treatment pa f).1 h).symm
      simp [hrow, hf]
  simp_rw [hpa]
  simp only [Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  by_cases hx : f treatment = x <;> by_cases hy : f outcome = y <;> simp [hx, hy]

private lemma sliceJoint_eq (cpt : (network (β := β) graph hAcyclic).DiscreteCPT)
    (treatment : V) (x : β) (pa : ParentFun (β := β) graph treatment)
    (extra : (V → β) → Bool) :
    (∑ f, if parentsMatch graph treatment pa f && decide (f treatment = x) && extra f then
        cpt.jointWeight f else 0) =
      cptAt graph hAcyclic cpt treatment pa x *
        (∑ f, if parentsMatch graph treatment pa f && decide (f treatment = x) && extra f then
          exceptWeight graph hAcyclic cpt treatment f else 0) := by
  simp_rw [jointWeight_eq_except graph hAcyclic cpt treatment]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun f _ => ?_
  by_cases h : parentsMatch graph treatment pa f && decide (f treatment = x) && extra f
  · simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    have hrow := (parentsMatch_iff graph treatment pa f).1 h.1.1
    simp [h.1.1, h.1.2, h.2, hrow]
  · simp [h]

lemma parentJoint_eq (cpt : (network (β := β) graph hAcyclic).DiscreteCPT)
    (treatment : V) (x : β) (pa : ParentFun (β := β) graph treatment) :
    (∑ f, if parentsMatch graph treatment pa f && decide (f treatment = x) then
        cpt.jointWeight f else 0) =
      cptAt graph hAcyclic cpt treatment pa x * allSlice graph hAcyclic cpt treatment x pa := by
  simpa [allSlice] using sliceJoint_eq graph hAcyclic cpt treatment x pa (fun _ => true)

lemma outcomeJoint_eq (cpt : (network (β := β) graph hAcyclic).DiscreteCPT)
    (treatment outcome : V) (x y : β) (pa : ParentFun (β := β) graph treatment) :
    (∑ f, if parentsMatch graph treatment pa f && decide (f treatment = x) &&
        decide (f outcome = y) then cpt.jointWeight f else 0) =
      cptAt graph hAcyclic cpt treatment pa x *
        outcomeSlice graph hAcyclic cpt treatment outcome x y pa :=
  sliceJoint_eq graph hAcyclic cpt treatment x pa (fun f => decide (f outcome = y))

/-- Observational mass of one parent row. -/
noncomputable def parentMass (cpt : (network (β := β) graph hAcyclic).DiscreteCPT)
    (treatment : V) (pa : ParentFun (β := β) graph treatment) : ℝ≥0∞ :=
  ∑ f, if parentsMatch graph treatment pa f then cpt.jointWeight f else 0

lemma parentMass_eq_allSlice_of_order
    (cpt : (network (β := β) graph hAcyclic).DiscreteCPT)
    (order : List V)
    (horder : (network (β := β) graph hAcyclic).IsTopologicalOrder order)
    (treatment : V) (x : β) (pa : ParentFun (β := β) graph treatment) :
    parentMass graph hAcyclic cpt treatment pa =
      allSlice graph hAcyclic cpt treatment x pa := by
  have hpart : parentMass graph hAcyclic cpt treatment pa =
      ∑ a : β, ∑ f, if parentsMatch graph treatment pa f && decide (f treatment = a) then
        cpt.jointWeight f else 0 := by
    unfold parentMass
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun f _ => ?_
    have hterm : ∀ a : β,
        (if parentsMatch graph treatment pa f && decide (f treatment = a) then
            cpt.jointWeight f else 0) =
          if a = f treatment then
            (if parentsMatch graph treatment pa f then cpt.jointWeight f else 0) else 0 := by
      intro a
      by_cases ha : a = f treatment
      · subst ha; simp
      · simp [ha, Ne.symm ha]
    simp_rw [hterm]
    simp
  rw [hpart]
  have hsummed :
      (∑ a : β, ∑ f, if parentsMatch graph treatment pa f && decide (f treatment = a) then
          cpt.jointWeight f else 0) =
        ∑ a : β, cptAt graph hAcyclic cpt treatment pa a *
          allSlice graph hAcyclic cpt treatment x pa :=
    Finset.sum_congr rfl fun a _ => by
      rw [parentJoint_eq graph hAcyclic cpt treatment a pa,
        allSlice_indep_treatment_of_order graph hAcyclic cpt order horder treatment a x pa]
  have hsum : (∑ a : β, cptAt graph hAcyclic cpt treatment pa a) = 1 :=
    BayesianNetwork.DiscreteCPT.pmf_sum_eq_one _
  rw [hsummed, ← Finset.sum_mul, hsum, one_mul]

/-- **Parent adjustment.**

If `pa ↦ cpt(treatment | pa)(x)` never vanishes, then
`P(outcome = y | do(treatment = x)) = Σ_{pa} P(y | x, pa) P(pa)`.
The conditional is the observational mass ratio, and it is `0` when the
parent row itself has mass `0`. Without the positivity hypothesis the identity
is false: an intervention can select a parent row the observational table
never used.
-/
theorem parentAdjustment (cpt : (network (β := β) graph hAcyclic).DiscreteCPT)
    (treatment outcome : V) (x y : β)
    (hpos : ∀ pa : ParentFun (β := β) graph treatment,
      cptAt graph hAcyclic cpt treatment pa x ≠ 0) :
    interventionalMass graph hAcyclic cpt treatment outcome x y =
      ∑ pa : ParentFun (β := β) graph treatment,
        ((∑ f, if parentsMatch graph treatment pa f && decide (f treatment = x) &&
              decide (f outcome = y) then cpt.jointWeight f else 0) /
          (∑ f, if parentsMatch graph treatment pa f && decide (f treatment = x) then
              cpt.jointWeight f else 0)) *
          parentMass graph hAcyclic cpt treatment pa := by
  obtain ⟨order, horder⟩ := (network (β := β) graph hAcyclic).exists_topological_order
  rw [interventionalMass_eq_slices graph hAcyclic cpt treatment outcome x y]
  refine Finset.sum_congr rfl fun pa _ => ?_
  rw [outcomeJoint_eq graph hAcyclic cpt treatment outcome x y pa,
    parentJoint_eq graph hAcyclic cpt treatment x pa,
    parentMass_eq_allSlice_of_order graph hAcyclic cpt order horder treatment x pa]
  set c : ℝ≥0∞ := cptAt graph hAcyclic cpt treatment pa x
  set A : ℝ≥0∞ := allSlice graph hAcyclic cpt treatment x pa
  set S : ℝ≥0∞ := outcomeSlice graph hAcyclic cpt treatment outcome x y pa
  have hcTop : c ≠ ∞ := (cpt.cpt treatment _).apply_ne_top x
  have hA : A ≠ ∞ := allSlice_ne_top graph hAcyclic cpt treatment x pa
  have hSle : S ≤ A := outcomeSlice_le_allSlice graph hAcyclic cpt treatment outcome x y pa
  by_cases hA0 : A = 0
  · have hS0 : S = 0 := le_antisymm (hSle.trans (le_of_eq hA0)) bot_le
    simp [hS0, hA0]
  · rw [ENNReal.mul_div_mul_left S A (hpos pa) hcTop, ENNReal.div_mul_cancel hA0 hA]

end Mettapedia.GSLT.Causality.DoCalculus
