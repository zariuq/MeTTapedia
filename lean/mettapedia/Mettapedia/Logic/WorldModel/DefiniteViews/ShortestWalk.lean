module

public import Mettapedia.Logic.WorldModel.DefiniteViews.KindsOfLaws
public import Mathlib.InformationTheory.Hamming

/-!
# The price is the length of the shortest walk through everything that is possible

`Opponents` computes the price of the first `m` answers if all ways to give them occur in worlds.  In general
the worlds, or a law that is known from the start, let only some ways occur.  Call a way to answer the first
`m` questions a picture.  A walk is a sequence of pictures, and its length is the number of answers that change
on the way.

A source that reacts makes every agent walk through all pictures that occur, and an agent can follow any such
walk.  So the exact price is the length of the shortest one (`exact_price_of_possible`).

* All pictures occur: `2 ^ m - 1` (`shortestWalk_univ`).
* All answers are equal: `m` (`shortestWalk_unanimous`), one change of all answers at once.
* The number of yes answers is even: `2 ^ m - 2` (`shortestWalk_even`), although any `m - 1` of the questions can
  be answered freely (`exists_even_update`).

The answers may cost different amounts to change (`exact_price_with_costs`).  If everything is possible, it is best to
hold longest to the answers that are dearest to change: in decreasing order of their costs they change `1`, `2`, `4`, …
times (`leastWalk_univ`).

So a bond between answers does not cost by its strength.  What costs is how many joint possibilities stay open
and how far they are apart.  To compute this number is the travelling salesman problem for strings of answers.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Logic.WorldModel.DefiniteViews

open Set Filter
open Mettapedia.Logic.WorldModel.OpenEnded
open Mettapedia.Logic.WorldModel.FiniteEvidence

universe uW uL uA

variable {World : Type uW} {Law : Type uL} {A : ℕ → Type uA} [∀ q, DecidableEq (A q)] {m : ℕ}

/-! ## Walks -/

section Walks

variable {ι : Type*} [Fintype ι] {B : ι → Type*} [∀ i, DecidableEq (B i)]

/-- What it costs to change one picture into another if answer `i` costs `c i` to change. -/
def changeCost (c : ι → ℕ) (p p' : ∀ i, B i) : ℕ := ∑ i, if p i ≠ p' i then c i else 0

theorem changeCost_one (p p' : ∀ i, B i) : changeCost (fun _ => 1) p p' = hammingDist p p' := by
  rw [changeCost, hammingDist, Finset.card_filter]

@[simp] theorem changeCost_self (c : ι → ℕ) (p : ∀ i, B i) : changeCost c p p = 0 := by simp [changeCost]

theorem changeCost_comm (c : ι → ℕ) (p p' : ∀ i, B i) : changeCost c p p' = changeCost c p' p := by
  simp only [changeCost, ne_comm]

theorem changeCost_triangle (c : ι → ℕ) (p p' p'' : ∀ i, B i) :
    changeCost c p p'' ≤ changeCost c p p' + changeCost c p' p'' := by
  rw [changeCost, changeCost, changeCost, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ => ?_
  by_cases one : p i = p' i
  · rw [one]
    exact Nat.le_add_left _ _
  · rw [ite_eq_left one]
    refine le_trans ?_ (Nat.le_add_right _ _)
    split <;> omega

/-- What the first `K` steps of a walk cost. -/
def walkCost (c : ι → ℕ) (e : ℕ → ∀ i, B i) (K : ℕ) : ℕ := ∑ k ∈ Finset.range K, changeCost c (e k) (e (k + 1))

/-- The cost of the cheapest walk through all pictures of a set. -/
noncomputable def leastWalk (c : ι → ℕ) (P : Set (∀ i, B i)) : ℕ :=
  sInf {n | ∃ (e : ℕ → ∀ i, B i) (K : ℕ), (∀ p ∈ P, ∃ k ≤ K, e k = p) ∧ walkCost c e K = n}

theorem leastWalk_le (c : ι → ℕ) {P : Set (∀ i, B i)} {e : ℕ → ∀ i, B i} {K : ℕ}
    (through : ∀ p ∈ P, ∃ k ≤ K, e k = p) : leastWalk c P ≤ walkCost c e K :=
  Nat.sInf_le ⟨e, K, through, rfl⟩

/-- Some walk is a cheapest one. -/
theorem exists_leastWalk [Finite (∀ i, B i)] [Nonempty (∀ i, B i)] (c : ι → ℕ) (P : Set (∀ i, B i)) :
    ∃ (e : ℕ → ∀ i, B i) (K : ℕ), (∀ p ∈ P, ∃ k ≤ K, e k = p) ∧ walkCost c e K = leastWalk c P := by
  classical
  have := Fintype.ofFinite (∀ i, B i)
  let code := Fintype.equivFin (∀ i, B i)
  let e (k : ℕ) : ∀ i, B i :=
    if less : k < Fintype.card (∀ i, B i) then code.symm ⟨k, less⟩ else Classical.arbitrary _
  exact Nat.sInf_mem (s := {n | ∃ (e : ℕ → ∀ i, B i) (K : ℕ), (∀ p ∈ P, ∃ k ≤ K, e k = p) ∧ walkCost c e K = n})
    ⟨_, e, Fintype.card (∀ i, B i), fun p _ => ⟨code p, (code p).isLt.le, by simp [e]⟩, rfl⟩

/-- A step that leaves out some pictures is not dearer than the way through them. -/
theorem changeCost_le_sum (c : ι → ℕ) (e : ℕ → ∀ i, B i) {i j : ℕ} (le : i ≤ j) :
    changeCost c (e i) (e j) ≤ ∑ k ∈ Finset.Ico i j, changeCost c (e k) (e (k + 1)) := by
  induction j, le using Nat.le_induction with
  | base => simp
  | succ j le ih =>
    rw [Finset.sum_Ico_succ_top le]
    exact (changeCost_triangle c _ (e j) _).trans (Nat.add_le_add_right ih _)

/-- Who goes along a walk, perhaps with leaps, but never back, pays no more than the whole walk. -/
theorem walkCost_along_le (c : ι → ℕ) (e : ℕ → ∀ i, B i) {way : ℕ → ℕ} (mono : Monotone way) {K : ℕ}
    (below : ∀ n, way n ≤ K) (N : ℕ) : walkCost c (fun n => e (way n)) N ≤ walkCost c e K := by
  have along (N : ℕ) : walkCost c (fun n => e (way n)) N ≤
      ∑ k ∈ Finset.Ico (way 0) (way N), changeCost c (e k) (e (k + 1)) := by
    induction N with
    | zero => simp [walkCost]
    | succ N ih =>
      rw [walkCost, Finset.sum_range_succ, ← Finset.sum_Ico_consecutive _ (mono N.zero_le) (mono N.le_succ)]
      exact Nat.add_le_add ih (changeCost_le_sum c e (mono N.le_succ))
  refine (along N).trans (Finset.sum_le_sum_of_subset fun k member => ?_)
  rw [Finset.mem_Ico] at member
  exact Finset.mem_range.mpr (member.2.trans_le (below N))

/-- How many answers change on the first `K` steps of a walk. -/
def steps (e : ℕ → ∀ i, B i) (K : ℕ) : ℕ := ∑ k ∈ Finset.range K, hammingDist (e k) (e (k + 1))

theorem walkCost_one (e : ℕ → ∀ i, B i) (K : ℕ) : walkCost (fun _ => 1) e K = steps e K := by
  simp only [walkCost, steps, changeCost_one]

/-- The length of the shortest walk through all pictures of a set. -/
noncomputable def shortestWalk (P : Set (∀ i, B i)) : ℕ :=
  sInf {n | ∃ (e : ℕ → ∀ i, B i) (K : ℕ), (∀ p ∈ P, ∃ k ≤ K, e k = p) ∧ steps e K = n}

theorem leastWalk_one (P : Set (∀ i, B i)) : leastWalk (fun _ => 1) P = shortestWalk P := by
  simp only [leastWalk, shortestWalk, walkCost_one]

theorem shortestWalk_le {P : Set (∀ i, B i)} {e : ℕ → ∀ i, B i} {K : ℕ} (through : ∀ p ∈ P, ∃ k ≤ K, e k = p) :
    shortestWalk P ≤ steps e K :=
  Nat.sInf_le ⟨e, K, through, rfl⟩

/-- Some walk is a shortest one. -/
theorem exists_shortestWalk [Finite (∀ i, B i)] [Nonempty (∀ i, B i)] (P : Set (∀ i, B i)) :
    ∃ (e : ℕ → ∀ i, B i) (K : ℕ), (∀ p ∈ P, ∃ k ≤ K, e k = p) ∧ steps e K = shortestWalk P := by
  simpa only [walkCost_one, leastWalk_one] using exists_leastWalk (fun _ => 1) P

/-- A step that leaves out some pictures is not longer than the way through them. -/
theorem hammingDist_le_sum (e : ℕ → ∀ i, B i) {i j : ℕ} (le : i ≤ j) :
    hammingDist (e i) (e j) ≤ ∑ k ∈ Finset.Ico i j, hammingDist (e k) (e (k + 1)) := by
  simpa only [changeCost_one] using changeCost_le_sum (fun _ => 1) e le

/-- Who goes along a walk, perhaps with leaps, but never back, changes no more answers than the whole walk. -/
theorem steps_along_le (e : ℕ → ∀ i, B i) {way : ℕ → ℕ} (mono : Monotone way) {K : ℕ} (below : ∀ n, way n ≤ K)
    (N : ℕ) : steps (fun n => e (way n)) N ≤ steps e K := by
  simpa only [walkCost_one] using walkCost_along_le (fun _ => 1) e mono below N

/-- If the pictures of a set are at least `d` apart, a walk through all of them has at least the length `d` for
each but one. -/
theorem mul_card_le_steps [DecidableEq (∀ i, B i)] (P : Finset (∀ i, B i)) {d : ℕ}
    (apart : ∀ p ∈ P, ∀ p' ∈ P, p ≠ p' → d ≤ hammingDist p p') {e : ℕ → ∀ i, B i} {K : ℕ}
    (through : ∀ p ∈ P, ∃ k ≤ K, e k = p) : d * P.card ≤ steps e K + d := by
  classical
  let seen (K : ℕ) : Finset (∀ i, B i) := P.filter fun p => ∃ k ≤ K, e k = p
  have grows (K : ℕ) : (seen K).Nonempty →
      ∃ x ∈ seen K, d * (seen K).card + hammingDist x (e K) ≤ steps e K + d := by
    have here {K : ℕ} (inside : e K ∈ P) : e K ∈ seen K := Finset.mem_filter.mpr ⟨inside, K, le_rfl, rfl⟩
    induction K with
    | zero =>
      rintro ⟨x, member⟩
      have only {y : ∀ i, B i} (member : y ∈ seen 0) : y = e 0 := by
        obtain ⟨_, k, le, rfl⟩ := Finset.mem_filter.mp member
        rw [Nat.le_zero.mp le]
      have few : (seen 0).card ≤ 1 := Finset.card_le_one.mpr fun y hy z hz => (only hy).trans (only hz).symm
      refine ⟨x, member, ?_⟩
      rw [only member, hammingDist_self]
      simpa [steps] using Nat.mul_le_mul_left d few
    | succ K ih =>
      intro some
      have step : steps e (K + 1) = steps e K + hammingDist (e K) (e (K + 1)) := Finset.sum_range_succ _ _
      have next {y : ∀ i, B i} : y ∈ seen (K + 1) ↔ y ∈ seen K ∨ (y = e (K + 1) ∧ y ∈ P) := by
        simp only [seen, Finset.mem_filter]
        constructor
        · rintro ⟨inside, k, le, rfl⟩
          rcases Nat.le_succ_iff.mp le with le | rfl
          · exact Or.inl ⟨inside, k, le, rfl⟩
          · exact Or.inr ⟨rfl, inside⟩
        · rintro (⟨inside, k, le, same⟩ | ⟨rfl, inside⟩)
          · exact ⟨inside, k, le.trans K.le_succ, same⟩
          · exact ⟨inside, K + 1, le_rfl, rfl⟩
      by_cases new : e (K + 1) ∈ P ∧ e (K + 1) ∉ seen K
      · have whole : seen (K + 1) = insert (e (K + 1)) (seen K) := by
          ext y
          rw [next, Finset.mem_insert]
          exact ⟨fun h => h.symm.imp And.left id, fun h => h.symm.imp id fun same => ⟨same, same ▸ new.1⟩⟩
        refine ⟨e (K + 1), here new.1, ?_⟩
        rw [whole, Finset.card_insert_of_notMem new.2, hammingDist_self, step]
        rcases (seen K).eq_empty_or_nonempty with none | before
        · simp [none]
        · obtain ⟨x, member, short⟩ := ih before
          have far := apart x (Finset.mem_filter.mp member).1 _ new.1 fun same => new.2 (same ▸ member)
          have := hammingDist_triangle x (e K) (e (K + 1))
          rw [Nat.mul_succ]
          omega
      · have whole : seen (K + 1) = seen K := by
          ext y
          rw [next]
          refine ⟨?_, Or.inl⟩
          rintro (old | ⟨rfl, inside⟩)
          · exact old
          · by_contra fresh
            exact new ⟨inside, fresh⟩
        rw [whole] at some ⊢
        obtain ⟨x, member, short⟩ := ih some
        refine ⟨x, member, ?_⟩
        have := hammingDist_triangle x (e K) (e (K + 1))
        omega
  have all : seen K = P := Finset.filter_true_of_mem fun p member => through p member
  rcases P.eq_empty_or_nonempty with rfl | some
  · simp
  · obtain ⟨x, _, short⟩ := grows K (all.symm ▸ some)
    rw [all] at short
    omega

end Walks

/-! ## The exact price -/

section Price

/-- If the first `m` answers rest some day, their prices, weighted by what a change costs, add up to the cost of the walk
of the agent. -/
theorem exists_sum_costs_eq (c : ℕ → ℕ) (r : ℕ → ∀ q, A q) (m : ℕ) (finite : ∀ q < m, price r q ≠ ⊤) :
    ∃ N, ∀ M ≥ N, ∑ q ∈ Finset.range m, c q * price r q =
      (walkCost (fun i : Fin m => c i) (fun n => beginning m (r n)) M : ℕ) := by
  have rest (q : ℕ) : ∃ N, q < m → ∀ n, r (n + 1) q ≠ r n q → n < N := by
    by_cases small : q < m
    · have bounded : {n | r (n + 1) q ≠ r n q}.Finite := Set.encard_ne_top_iff.mp (finite q small)
      obtain ⟨N, above⟩ := bounded.bddAbove
      exact ⟨N + 1, fun _ n changed => Nat.lt_succ_of_le (above changed)⟩
    · exact ⟨0, fun small' => absurd small' small⟩
  choose N late using rest
  refine ⟨(Finset.range m).sup N, fun M le => ?_⟩
  have single (q : ℕ) (small : q ∈ Finset.range m) :
      c q * price r q = ((∑ n ∈ Finset.range M, if r n q ≠ r (n + 1) q then c q else 0 : ℕ) : ℕ∞) := by
    have same : {n | r (n + 1) q ≠ r n q} = ((Finset.range M).filter fun n => r n q ≠ r (n + 1) q : Finset ℕ) := by
      ext n
      simp only [mem_ofPred_eq, Finset.coe_filter, Finset.mem_range]
      exact ⟨fun changed => ⟨(late q (Finset.mem_range.mp small) n changed).trans_le
        ((Finset.le_sup small).trans le), changed.symm⟩, fun changed => changed.2.symm⟩
    rw [price, same, Set.encard_coe_eq_coe_finsetCard, ← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_comm]
    push_cast
    rfl
  rw [Finset.sum_congr rfl single, ← Nat.cast_sum, Finset.sum_comm]
  congr 1
  refine Finset.sum_congr rfl fun n _ => ?_
  rw [changeCost, Finset.sum_range]
  rfl

/-- If the first `m` answers rest some day, their prices add up to the length of the walk of the agent. -/
theorem exists_sum_prices_eq (r : ℕ → ∀ q, A q) (m : ℕ) (finite : ∀ q < m, price r q ≠ ⊤) :
    ∃ N, ∀ M ≥ N, ∑ q ∈ Finset.range m, price r q = (steps (fun n => beginning m (r n)) M : ℕ) := by
  simpa only [Nat.cast_one, one_mul, walkCost_one] using exists_sum_costs_eq (fun _ => 1) r m finite

variable {Sat : World → Law → Prop} {ask : World → ∀ q, A q}

/-- **An agent can follow any walk through the pictures that occur**, and pays at most what the walk costs. -/
theorem exists_agent_along_walk_with_costs [∀ q, Nonempty (A q)] (N : Numbering A) (complete : LimitsRealized ask)
    (refutable : ∀ law, FinitelyRefutable (questionObservation ask) fun w => Sat w law) (c : ℕ → ℕ)
    {e : ℕ → ∀ i : Fin m, A i} {K : ℕ} (through : ∀ w, ∃ k ≤ K, e k = beginning m (ask w)) :
    ∃ agent : Agent Law A, ∀ L, Satisfiable Sat L → ∃ v, Settles (run agent L) v ∧ Coherent Sat ask L v ∧
      ∑ q ∈ Finset.range m, c q * price (run agent L) q ≤ (walkCost (fun i : Fin m => c i) e K : ℕ) := by
  obtain ⟨agent, good⟩ := exists_agent_persistence (F := fun k w => e k = beginning m (ask w)) N complete refutable
    fun k w differs => ⟨m, fun w' same here => differs (here.trans
      (funext fun i => (questionObservation_eq_iff ask m w' w).mp same i i.isLt))⟩
  refine ⟨agent, fun L ⟨w, all⟩ => ?_⟩
  obtain ⟨k, le, here⟩ := through w
  obtain ⟨⟨v, settles, w', _, all', same⟩, way, mono, below, follows⟩ := good L ⟨w, ⟨k, here⟩, all⟩
  refine ⟨v, settles, ⟨w', all', same⟩, ?_⟩
  obtain ⟨M, equal⟩ := exists_sum_costs_eq c (run agent L) m fun q _ => settles.price_ne_top q
  have path : (fun n => beginning m (run agent L n)) = fun n => e (way n) := by
    funext n
    obtain ⟨x, present, answers⟩ := follows n m
    exact (funext fun i : Fin m => (answers i i.isLt).symm).trans present.symm
  rw [equal M le_rfl, path]
  exact_mod_cast walkCost_along_le _ e mono (fun n => (below k w here all n).trans le) M

/-- **An agent can follow any walk through the pictures that occur**, and changes the first `m` answers
altogether at most as often as the walk. -/
theorem exists_agent_along_walk [∀ q, Nonempty (A q)] (N : Numbering A) (complete : LimitsRealized ask)
    (refutable : ∀ law, FinitelyRefutable (questionObservation ask) fun w => Sat w law)
    {e : ℕ → ∀ i : Fin m, A i} {K : ℕ} (through : ∀ w, ∃ k ≤ K, e k = beginning m (ask w)) :
    ∃ agent : Agent Law A, ∀ L, Satisfiable Sat L → ∃ v, Settles (run agent L) v ∧ Coherent Sat ask L v ∧
      ∑ q ∈ Finset.range m, price (run agent L) q ≤ (steps e K : ℕ) := by
  simpa only [Nat.cast_one, one_mul, walkCost_one] using
    exists_agent_along_walk_with_costs N complete refutable (fun _ => 1) through

/-- **One opponent makes every agent walk through all pictures that occur**, whatever the changes cost. -/
theorem exists_opponent_leastWalk [Finite (∀ i : Fin m, A i)] [Nonempty World]
    (exclude : (∀ i : Fin m, A i) → Law) (excludes : ∀ w p, Sat w (exclude p) ↔ beginning m (ask w) ≠ p)
    (nothing : Law) (idle : ∀ w, Sat w nothing) :
    ∃ opponent : List Law → (∀ q, A q) → Law, ∀ agent : Agent Law A,
      Satisfiable Sat (against opponent agent) ∧
        ∀ v, Settles (run agent (against opponent agent)) v → Coherent Sat ask (against opponent agent) v →
          ∀ c : ℕ → ℕ, (leastWalk (fun i : Fin m => c i) (range fun w => beginning m (ask w)) : ℕ∞) ≤
            ∑ q ∈ Finset.range m, c q * price (run agent (against opponent agent)) q := by
  obtain ⟨opponent, forces⟩ := exists_patient_opponent (Sat := Sat) (ask := ask) exclude excludes nothing idle
  refine ⟨fun laws view => opponent laws fun q => some (view q), fun agent => ?_⟩
  obtain ⟨satisfiable, all⟩ := forces fun laws q => some (agent laws q)
  refine ⟨satisfiable, fun v settles coherent c => ?_⟩
  let L : ℕ → Law := against (fun laws view => opponent laws fun q => some (view q)) agent
  have visited (p : ∀ i : Fin m, A i) : ∃ n, p ∈ range (fun w => beginning m (ask w)) →
      beginning m (run agent L n) = p := by
    by_cases occurs : p ∈ range fun w => beginning m (ask w)
    · obtain ⟨w, rfl⟩ := occurs
      obtain ⟨n, holds⟩ := all v (fun q => (settles q).mono fun n same => congrArg some same) coherent w
      exact ⟨n, fun _ => funext fun i => Option.some.inj (holds i)⟩
    · exact ⟨0, fun occurs' => absurd occurs' occurs⟩
  choose stage visited using visited
  have := Fintype.ofFinite (∀ i : Fin m, A i)
  obtain ⟨N, equal⟩ := exists_sum_costs_eq c (run agent L) m fun q _ => settles.price_ne_top q
  let M := max N (Finset.univ.sup stage)
  change _ ≤ ∑ q ∈ Finset.range m, c q * price (run agent L) q
  rw [equal M (le_max_left _ _)]
  exact_mod_cast leastWalk_le _ (e := fun n => beginning m (run agent L n)) (K := M) fun p occurs =>
    ⟨stage p, (Finset.le_sup (Finset.mem_univ p)).trans (le_max_right _ _), visited p occurs⟩

/-- **One opponent makes every agent walk through all pictures that occur.** -/
theorem exists_opponent_shortestWalk [Finite (∀ i : Fin m, A i)] [Nonempty World]
    (exclude : (∀ i : Fin m, A i) → Law) (excludes : ∀ w p, Sat w (exclude p) ↔ beginning m (ask w) ≠ p)
    (nothing : Law) (idle : ∀ w, Sat w nothing) :
    ∃ opponent : List Law → (∀ q, A q) → Law, ∀ agent : Agent Law A,
      Satisfiable Sat (against opponent agent) ∧
        ∀ v, Settles (run agent (against opponent agent)) v → Coherent Sat ask (against opponent agent) v →
          (shortestWalk (range fun w => beginning m (ask w)) : ℕ∞) ≤
            ∑ q ∈ Finset.range m, price (run agent (against opponent agent)) q := by
  obtain ⟨opponent, forces⟩ := exists_opponent_leastWalk (Sat := Sat) (ask := ask) exclude excludes nothing idle
  refine ⟨opponent, fun agent => ⟨(forces agent).1, fun v settles coherent => ?_⟩⟩
  simpa only [Nat.cast_one, one_mul, leastWalk_one] using (forces agent).2 v settles coherent fun _ => 1

/-- **The exact price if the answers cost different amounts to change.**  Let finitely many answers refute each law, let
the questions leave no gap, and let some law exclude each picture of the first `m` answers.  To change answer `q` costs
`c q`.  Then one agent settles coherently on every satisfiable source and pays for the first `m` answers at most the cost
of the cheapest walk through all pictures that occur in worlds.  And every agent that settles coherently pays that much
on some source. -/
theorem exact_price_with_costs [∀ q, Nonempty (A q)] [Finite (∀ i : Fin m, A i)] [Nonempty World] (N : Numbering A)
    (complete : LimitsRealized ask)
    (refutable : ∀ law, FinitelyRefutable (questionObservation ask) fun w => Sat w law)
    (exclude : (∀ i : Fin m, A i) → Law) (excludes : ∀ w p, Sat w (exclude p) ↔ beginning m (ask w) ≠ p)
    (nothing : Law) (idle : ∀ w, Sat w nothing) (c : ℕ → ℕ) :
    (∃ agent : Agent Law A, ∀ L, Satisfiable Sat L → ∃ v, Settles (run agent L) v ∧ Coherent Sat ask L v ∧
      ∑ q ∈ Finset.range m, c q * price (run agent L) q ≤
        (leastWalk (fun i : Fin m => c i) (range fun w => beginning m (ask w)) : ℕ)) ∧
    ∀ agent : Agent Law A, ∃ L, Satisfiable Sat L ∧ ∀ v, Settles (run agent L) v → Coherent Sat ask L v →
      (leastWalk (fun i : Fin m => c i) (range fun w => beginning m (ask w)) : ℕ∞) ≤
        ∑ q ∈ Finset.range m, c q * price (run agent L) q := by
  constructor
  · obtain ⟨e, K, through, length⟩ := exists_leastWalk (fun i : Fin m => c i) (range fun w => beginning m (ask w))
    rw [← length]
    exact exists_agent_along_walk_with_costs N complete refutable c fun w => through _ ⟨w, rfl⟩
  · obtain ⟨opponent, forces⟩ := exists_opponent_leastWalk (Sat := Sat) (ask := ask) exclude excludes nothing idle
    exact fun agent => ⟨_, (forces agent).1, fun v settles coherent => (forces agent).2 v settles coherent c⟩

/-- **The exact price.**  Let finitely many answers refute each law, let the questions leave no gap, and let some
law exclude each picture of the first `m` answers.  Then one agent settles coherently on every satisfiable source
and changes the first `m` answers altogether at most as often as the shortest walk through all pictures that
occur in worlds.  And every agent that settles coherently pays that much on some source. -/
theorem exact_price_of_possible [∀ q, Nonempty (A q)] [Finite (∀ i : Fin m, A i)] [Nonempty World] (N : Numbering A)
    (complete : LimitsRealized ask)
    (refutable : ∀ law, FinitelyRefutable (questionObservation ask) fun w => Sat w law)
    (exclude : (∀ i : Fin m, A i) → Law) (excludes : ∀ w p, Sat w (exclude p) ↔ beginning m (ask w) ≠ p)
    (nothing : Law) (idle : ∀ w, Sat w nothing) :
    (∃ agent : Agent Law A, ∀ L, Satisfiable Sat L → ∃ v, Settles (run agent L) v ∧ Coherent Sat ask L v ∧
      ∑ q ∈ Finset.range m, price (run agent L) q ≤ (shortestWalk (range fun w => beginning m (ask w)) : ℕ)) ∧
    ∀ agent : Agent Law A, ∃ L, Satisfiable Sat L ∧ ∀ v, Settles (run agent L) v → Coherent Sat ask L v →
      (shortestWalk (range fun w => beginning m (ask w)) : ℕ∞) ≤ ∑ q ∈ Finset.range m, price (run agent L) q := by
  simpa only [Nat.cast_one, one_mul, leastWalk_one] using
    exact_price_with_costs (Sat := Sat) (ask := ask) N complete refutable exclude excludes nothing idle fun _ => 1

end Price

/-! ## Three societies -/

section Examples

/-- **Everything is possible.**  The shortest walk through all pictures of `m` yes/no answers has `2 ^ m - 1`
steps, since one agent reaches this price. -/
theorem shortestWalk_univ (m : ℕ) : shortestWalk (univ : Set (Fin m → Bool)) = 2 ^ m - 1 := by
  have all : range (fun x : ℕ → Bool => beginning (A := fun _ => Bool) m (id x)) = univ :=
    eq_univ_of_forall fun p => ⟨fun q => if less : q < m then p ⟨q, less⟩ else false,
      funext fun i => by simp [beginning]⟩
  refine le_antisymm ?_ ?_
  · obtain ⟨agent, good⟩ := (exact_price_yes_no m).1
    obtain ⟨_, forces⟩ := exists_opponent_shortestWalk (A := fun _ => Bool) (Sat := Exclusion.Holds) (ask := id)
      (m := m) (exclude := fun p => Exclusion.first (A := fun _ => Bool) p) (fun _ _ => Iff.rfl) Exclusion.nothing
      fun _ => trivial
    obtain ⟨satisfiable, forced⟩ := forces agent
    obtain ⟨v, settles, coherent, cheap⟩ := good _ satisfiable
    rw [all] at forced
    exact_mod_cast (forced v settles coherent).trans cheap
  · obtain ⟨e, K, through, length⟩ := exists_shortestWalk (univ : Set (Fin m → Bool))
    have := mul_card_le_steps (Finset.univ : Finset (Fin m → Bool)) (d := 1)
      (fun _ _ _ _ differ => hammingDist_pos.mpr differ) fun p _ => through p (mem_univ p)
    rw [Finset.card_univ, Fintype.card_pi, Finset.prod_const, Fintype.card_bool, Finset.card_univ, Fintype.card_fin,
      one_mul] at this
    omega

/-- If the first `k` terms of one sequence never add up to less than those of another one, this remains true with weights
that do not increase. -/
theorem sum_mul_le_sum_mul_of_antitone {R : Type*} [CommRing R] [LinearOrder R] [IsStrictOrderedRing R]
    {c a b : ℕ → R} (anti : Antitone c) (nonneg : ∀ i, 0 ≤ c i) {m : ℕ}
    (more : ∀ k ≤ m, ∑ i ∈ Finset.range k, b i ≤ ∑ i ∈ Finset.range k, a i) :
    ∑ i ∈ Finset.range m, c i * b i ≤ ∑ i ∈ Finset.range m, c i * a i := by
  have stronger (k : ℕ) (le : k ≤ m) : ∑ i ∈ Finset.range k, c i * b i +
      c k * (∑ i ∈ Finset.range k, a i - ∑ i ∈ Finset.range k, b i) ≤ ∑ i ∈ Finset.range k, c i * a i := by
    induction k with
    | zero => simp
    | succ k ih =>
      have rest := mul_le_mul_of_nonneg_right (anti (Nat.le_succ k)) (sub_nonneg.mpr (more (k + 1) le))
      have before := ih (by omega)
      rw [Finset.sum_range_succ, Finset.sum_range_succ (fun i => c i * a i)]
      rw [Finset.sum_range_succ a, Finset.sum_range_succ b] at rest ⊢
      linarith [mul_add (c k) (∑ i ∈ Finset.range k, a i - ∑ i ∈ Finset.range k, b i) (a k - b k),
        mul_sub (c k) (a k) (b k)]
  have last := stronger m le_rfl
  have := mul_nonneg (nonneg m) (sub_nonneg.mpr (more m le_rfl))
  linarith

/-- **Hold longest to what is dearest to change.**  Let everything be possible, and let the costs not increase from one
answer to the next.  Then the cheapest walk changes the dearest answer once, the next one twice, the next one four
times, and so on. -/
theorem leastWalk_univ (m : ℕ) {c : ℕ → ℕ} (anti : Antitone c) :
    leastWalk (fun i : Fin m => c i) (univ : Set (Fin m → Bool)) = ∑ i ∈ Finset.range m, c i * 2 ^ i := by
  classical
  have all : range (fun x : ℕ → Bool => beginning (A := fun _ => Bool) m (id x)) = univ :=
    eq_univ_of_forall fun p => ⟨fun q => if less : q < m then p ⟨q, less⟩ else false,
      funext fun i => by simp [beginning]⟩
  refine le_antisymm ?_ ?_
  · -- the agent that follows the reflected order
    obtain ⟨agent, good⟩ := exists_agent_yes_no Exclusion.Holds (id : (ℕ → Bool) → ℕ → Bool) limitsRealized_id
      Exclusion.finitelyRefutable
    obtain ⟨_, forces⟩ := exists_opponent_leastWalk (A := fun _ => Bool) (Sat := Exclusion.Holds) (ask := id)
      (m := m) (exclude := fun p => Exclusion.first (A := fun _ => Bool) p) (fun _ _ => Iff.rfl) Exclusion.nothing
      fun _ => trivial
    obtain ⟨satisfiable, forced⟩ := forces agent
    obtain ⟨v, settles, coherent, cheap⟩ := good _ satisfiable.soFar
    have bound := forced v settles coherent c
    rw [all] at bound
    refine Nat.cast_le (α := ℕ∞).mp (bound.trans ?_)
    push_cast
    exact Finset.sum_le_sum fun q _ => mul_le_mul_right (by exact_mod_cast cheap q) _
  · obtain ⟨e, K, through, length⟩ := exists_leastWalk (fun i : Fin m => c i) (univ : Set (Fin m → Bool))
    rw [← length]
    -- how often each answer changes on the walk
    let x (i : ℕ) : ℕ := if less : i < m then
      ∑ k ∈ Finset.range K, if e k ⟨i, less⟩ ≠ e (k + 1) ⟨i, less⟩ then 1 else 0 else 0
    have cost : walkCost (fun i : Fin m => c i) e K = ∑ i ∈ Finset.range m, c i * x i := by
      rw [walkCost, Finset.sum_range (fun i => c i * x i)]
      simp only [changeCost]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp only [x, i.isLt, dite_true, Finset.mul_sum, mul_ite, mul_one, mul_zero]
    -- the first `k` answers take all their values
    have many (k : ℕ) (le : k ≤ m) : ∑ i ∈ Finset.range k, 2 ^ i ≤ ∑ i ∈ Finset.range k, x i := by
      have visits := mul_card_le_steps (Finset.univ : Finset (Fin k → Bool)) (d := 1)
        (fun _ _ _ _ differ => hammingDist_pos.mpr differ) (e := fun n i => e n (Fin.castLE le i)) (K := K)
        fun p _ => by
          obtain ⟨n, before, same⟩ := through (fun i => if less : (i : ℕ) < k then p ⟨i, less⟩ else false) (mem_univ _)
          exact ⟨n, before, funext fun i => by simp [same]⟩
      rw [Finset.card_univ, Fintype.card_pi, Finset.prod_const, Fintype.card_bool, Finset.card_univ, Fintype.card_fin,
        one_mul] at visits
      have count : steps (fun n (i : Fin k) => e n (Fin.castLE le i)) K = ∑ i ∈ Finset.range k, x i := by
        rw [steps, Finset.sum_range (fun i => x i)]
        simp only [hammingDist, Finset.card_filter]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ => ?_
        have less : (i : ℕ) < m := i.isLt.trans_le le
        simp only [x, less, dite_true]
        rfl
      rw [count] at visits
      have := Nat.geomSum_eq (le_refl 2) k
      simp only [Nat.add_one_sub_one, Nat.div_one] at this
      omega
    rw [cost]
    have := sum_mul_le_sum_mul_of_antitone (R := ℤ) (c := fun i => (c i : ℤ)) (a := fun i => (x i : ℤ))
      (b := fun i => ((2 ^ i : ℕ) : ℤ)) (fun i j le => by
        simp only
        exact_mod_cast anti le) (fun i => by positivity) (m := m) fun k le => by exact_mod_cast many k le
    exact_mod_cast this

/-- **All must agree.**  Then only two pictures are possible, and the price of `m` answers is `m`. -/
theorem shortestWalk_unanimous (m : ℕ) :
    shortestWalk {p : Fin m → Bool | ∀ i j, p i = p j} = m := by
  have far : hammingDist (fun _ : Fin m => true) (fun _ => false) = m := by simp [hammingDist]
  refine le_antisymm ?_ ?_
  · let e (k : ℕ) : Fin m → Bool := fun _ => decide (k = 0)
    refine (shortestWalk_le (e := e) (K := 1) fun p same => ?_).trans ?_
    · by_cases yes : ∃ i, p i = true
      · obtain ⟨i, yes⟩ := yes
        exact ⟨0, zero_le_one, funext fun j => by simp [e, same j i, yes]⟩
      · exact ⟨1, le_rfl, funext fun j => by
          have : p j = false := by simpa using fun h => yes ⟨j, h⟩
          simp [e, this]⟩
    · rw [steps, Finset.sum_range_one]
      exact (congrArg₂ hammingDist (funext fun _ => by simp [e]) (funext fun _ => by simp [e])).trans far |>.le
  · obtain ⟨e, K, through, length⟩ := exists_shortestWalk {p : Fin m → Bool | ∀ i j, p i = p j}
    obtain ⟨i, le, yes⟩ := through (fun _ => true) fun _ _ => rfl
    obtain ⟨j, le', no⟩ := through (fun _ => false) fun _ _ => rfl
    have part {i j : ℕ} (order : i ≤ j) (le : j ≤ K) : hammingDist (e i) (e j) ≤ steps e K :=
      (hammingDist_le_sum e order).trans (Finset.sum_le_sum_of_subset fun k member =>
        Finset.mem_range.mpr ((Finset.mem_Ico.mp member).2.trans_le le))
    rw [← length]
    calc m = hammingDist (e i) (e j) := by rw [yes, no, far]
      _ ≤ steps e K := by
        rcases le_total i j with order | order
        · exact part order le'
        · rw [hammingDist_comm]
          exact part order le

/-- The number of yes answers. -/
def yesCount {m : ℕ} (p : Fin m → Bool) : ℕ := (Finset.univ.filter fun i => p i = true).card

/-- Two pictures differ in an even number of answers exactly when their numbers of yes answers have the same
parity. -/
theorem even_hammingDist_iff {m : ℕ} (p p' : Fin m → Bool) :
    Even (hammingDist p p') ↔ (Even (yesCount p) ↔ Even (yesCount p')) := by
  have : yesCount p + yesCount p' =
      hammingDist p p' + 2 * (Finset.univ.filter fun i => p i = true ∧ p' i = true).card := by
    simp only [yesCount, hammingDist, Finset.card_filter, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    cases p i <;> cases p' i <;> simp
  rw [← Nat.even_add, this, Nat.even_add]
  simp

/-- Any answers to all questions but one can be completed to an even number of yes answers. -/
theorem exists_even_update {m : ℕ} (p : Fin m → Bool) (j : Fin m) :
    ∃ b, Even (yesCount (Function.update p j b)) := by
  by_contra none
  push Not at none
  have both := (even_hammingDist_iff (Function.update p j true) (Function.update p j false)).mpr
    (iff_of_false (Nat.not_even_iff_odd.mpr (none true)) (Nat.not_even_iff_odd.mpr (none false)))
  have one : hammingDist (Function.update p j true) (Function.update p j false) = 1 := by
    rw [hammingDist, Finset.card_eq_one]
    refine ⟨j, Finset.ext fun i => ?_⟩
    by_cases same : i = j
    · subst same; simp
    · simp [same]
  rw [one] at both
  exact absurd both (by decide)

theorem yesCount_snoc {n : ℕ} (p : Fin n → Bool) (b : Bool) :
    yesCount (Fin.snoc p b : Fin (n + 1) → Bool) = yesCount p + if b = true then 1 else 0 := by
  unfold yesCount
  rw [Finset.card_filter, Finset.card_filter, Fin.sum_univ_castSucc]
  simp

theorem hammingDist_snoc {n : ℕ} (p p' : Fin n → Bool) (b b' : Bool) :
    hammingDist (Fin.snoc p b : Fin (n + 1) → Bool) (Fin.snoc p' b') =
      hammingDist p p' + if b ≠ b' then 1 else 0 := by
  unfold hammingDist
  rw [Finset.card_filter, Finset.card_filter, Fin.sum_univ_castSucc]
  simp

/-- A picture with one more answer, so that the number of yes answers is even. -/
def evened {n : ℕ} (p : Fin n → Bool) : Fin (n + 1) → Bool := Fin.snoc p (decide (¬ Even (yesCount p)))

theorem even_evened {n : ℕ} (p : Fin n → Bool) : Even (yesCount (evened p)) := by
  rw [evened, yesCount_snoc]
  by_cases even : Even (yesCount p)
  · simp [even]
  · simpa [even] using (Nat.not_even_iff_odd.mp even).add_one

theorem evened_init {n : ℕ} {p : Fin (n + 1) → Bool} (even : Even (yesCount p)) : evened (Fin.init p) = p := by
  have close : hammingDist (evened (Fin.init p)) p ≤ 1 := by
    rw [hammingDist, Finset.card_le_one]
    intro i hi j hj
    have last {i : Fin (n + 1)} (differs : evened (Fin.init p) i ≠ p i) : i = Fin.last n := by
      induction i using Fin.lastCases with
      | last => rfl
      | cast i => exact absurd (by simp [evened, Fin.init]) differs
    exact (last (Finset.mem_filter.mp hi).2).trans (last (Finset.mem_filter.mp hj).2).symm
  have parity := (even_hammingDist_iff _ _).mpr (iff_of_true (even_evened (Fin.init p)) even)
  exact hammingDist_eq_zero.mp (by obtain ⟨k, half⟩ := parity; omega)

/-- **The number of yes answers must be even.**  Any `m` of the `m + 1` questions can be answered freely, and yet the
price is `2 ^ (m + 1) - 2`, nearly as much as if everything were possible. -/
theorem shortestWalk_even (m : ℕ) :
    shortestWalk {p : Fin (m + 1) → Bool | Even (yesCount p)} = 2 ^ (m + 1) - 2 := by
  classical
  refine le_antisymm ?_ ?_
  · obtain ⟨e, K, through, length⟩ := exists_shortestWalk (univ : Set (Fin m → Bool))
    refine (shortestWalk_le (e := fun k => evened (e k)) (K := K) fun p even => ?_).trans ?_
    · obtain ⟨k, le, same⟩ := through (Fin.init p) (mem_univ _)
      exact ⟨k, le, by rw [same, evened_init even]⟩
    · have twice (p p' : Fin m → Bool) : hammingDist (evened p) (evened p') ≤ 2 * hammingDist p p' := by
        rcases eq_or_ne p p' with rfl | differ
        · simp
        · have one := hammingDist_pos.mpr differ
          rw [evened, evened, hammingDist_snoc]
          split_ifs <;> omega
      calc steps (fun k => evened (e k)) K ≤ 2 * steps e K := by
            rw [steps, steps, Finset.mul_sum]
            exact Finset.sum_le_sum fun k _ => twice _ _
        _ = 2 ^ (m + 1) - 2 := by rw [length, shortestWalk_univ, Nat.mul_sub, pow_succ, mul_comm]
  · obtain ⟨e, K, through, length⟩ := exists_shortestWalk {p : Fin (m + 1) → Bool | Even (yesCount p)}
    have count : (Finset.univ.image (evened (n := m))).card = 2 ^ m := by
      rw [Finset.card_image_of_injective _ fun p p' same => funext fun i => by
        simpa [evened] using congrFun same i.castSucc]
      simp
    have := mul_card_le_steps (Finset.univ.image (evened (n := m))) (d := 2) (fun p hp p' hp' differ => by
      obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp hp
      obtain ⟨x', _, rfl⟩ := Finset.mem_image.mp hp'
      have parity := (even_hammingDist_iff _ _).mpr (iff_of_true (even_evened x) (even_evened x'))
      have := hammingDist_pos.mpr differ
      obtain ⟨k, half⟩ := parity
      omega) fun p hp => by
        obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp hp
        exact through _ (even_evened x)
    rw [count] at this
    rw [pow_succ]
    omega

end Examples

end Mettapedia.Logic.WorldModel.DefiniteViews
