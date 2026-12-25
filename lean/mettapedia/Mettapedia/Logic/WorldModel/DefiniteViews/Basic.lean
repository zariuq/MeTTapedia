module

public import Mettapedia.Logic.WorldModel.FiniteEvidence
public import Mettapedia.Logic.WorldModel.Satisfaction
public import Mathlib.Data.Set.Card
public import Mathlib.Order.Filter.AtTopBot.Basic

/-!
# Definite views of what has been told

The world model of a satisfaction relation (`WorldModel.Satisfaction`) keeps everything it has been
told and answers a question by the worlds that remain possible.  Such an answer never has to be taken
back, but it need not be definite.  An *agent* here gives a definite answer to every question after
every finite history: a *view* of the evidence.  This module fixes the notions needed to ask what
such a view costs.

Nothing is assumed about worlds: they form any type, and laws are judged by any relation.  In
particular a world is not its description.  Nothing is assumed about the *source* of the laws either:
it is any sequence, whether computed by a program, produced by nature, or chosen by an opponent who
reacts to the agent.  Being computable is a property that an agent or a source may have.

* `history`, `possible`: what a source has told, and the worlds this leaves possible.
* `Agent`, `run`: a definite answer to every question after every finite history.
* `Settles`, `price`: the answers stop changing; how often each of them changed.
* `Coherent`: the view is the view of one world that satisfies all laws.  `CoherentSoFar`: every finite
  part of the view fits every finite part of the laws.  The second is the closure of the first
  notion (`coherentSoFar_iff_mem_closure`).
* `coherent_of_coherentSoFar`: for laws that finitely many answers can refute, the two agree.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Logic.WorldModel.DefiniteViews

open Set Filter
open Mettapedia.Logic.TheoryModel
open Mettapedia.Logic.WorldModel.OpenEnded
open Mettapedia.Logic.WorldModel.FiniteEvidence
open Mettapedia.Logic.WorldModel.Satisfaction (Possibilities answer world)

universe uW uL uA

variable {World : Type uW} {Law : Type uL} {A : ℕ → Type uA}

/-! ## Sources and what they leave possible -/

/-- The first `n` laws of a source, in the order in which they were told. -/
def history (L : ℕ → Law) (n : ℕ) : List Law := (List.range n).map L

@[simp] theorem history_zero (L : ℕ → Law) : history L 0 = [] := rfl

theorem history_succ (L : ℕ → Law) (n : ℕ) : history L (n + 1) = history L n ++ [L n] := by
  simp [history, List.range_succ]

@[simp] theorem length_history (L : ℕ → Law) (n : ℕ) : (history L n).length = n := by
  simp [history]

theorem mem_history {L : ℕ → Law} {n : ℕ} {law : Law} :
    law ∈ history L n ↔ ∃ i < n, L i = law := by
  simp [history]

/-- Sources that agree on the first `n` laws have the same history then. -/
theorem history_congr {L L' : ℕ → Law} {n : ℕ} (same : ∀ i < n, L i = L' i) :
    history L n = history L' n :=
  List.map_congr_left fun i member => same i (List.mem_range.mp member)

variable (Sat : World → Law → Prop)

/-- The worlds that satisfy every law of a finite history. -/
def possible (laws : List Law) : Set World := models Sat {law | law ∈ laws}

variable {Sat}

theorem mem_possible {laws : List Law} {w : World} :
    w ∈ possible Sat laws ↔ ∀ law ∈ laws, Sat w law := Iff.rfl

theorem mem_possible_history {L : ℕ → Law} {n : ℕ} {w : World} :
    w ∈ possible Sat (history L n) ↔ ∀ i < n, Sat w (L i) := by
  simp only [mem_possible, mem_history]
  exact ⟨fun all i earlier => all _ ⟨i, earlier, rfl⟩, by rintro all _ ⟨i, earlier, rfl⟩; exact all i earlier⟩

/-- More laws leave fewer worlds possible. -/
theorem possible_anti (L : ℕ → Law) : Antitone fun n => possible Sat (history L n) :=
  fun _ _ shorter _ member =>
    mem_possible_history.mpr fun i earlier => mem_possible_history.mp member i (earlier.trans_le shorter)

variable (Sat)

/-- Finite histories as a world model: revision appends, and a law is answered by the worlds that
remain possible. -/
@[instance_reducible]
def histories : MonoidalWorldModel (List Law) Law (Possibilities World) where
  revise := (· ++ ·)
  empty := []
  extract laws := answer Sat {law | law ∈ laws}
  revise_assoc := List.append_assoc
  revise_empty_left := List.nil_append
  revise_empty_right := List.append_nil

/-- Forgetting order and repetition maps histories to the world model of the satisfaction relation. -/
def historiesToBases :
    @RevisionMap (List Law) Law (Possibilities World) (Set Law) Law (Possibilities World)
      (histories Sat).toWorldModel (world Sat).toWorldModel :=
  letI := (histories Sat).toWorldModel
  letI := (world Sat).toWorldModel
  { state := fun laws => {law | law ∈ laws}
    query := id
    value := id
    observe := fun _ _ => rfl
    empty := by ext; simp [WorldModel.empty]
    revise := fun first second => by ext; simp [WorldModel.revise] }

/-! ## Agents and their runs -/

/-- An agent gives a definite answer to every question after every finite history. -/
abbrev Agent (Law : Type uL) (A : ℕ → Type uA) := List Law → ∀ q, A q

/-- The views that an agent holds along a source: one after each law. -/
def run (agent : Agent Law A) (L : ℕ → Law) (n : ℕ) : ∀ q, A q := agent (history L n)

/-- An agent whose questions share one type of answers is a world model on histories. -/
@[instance_reducible]
def Agent.toWorldModel {V : Type uA} (agent : Agent Law fun _ => V) : MonoidalWorldModel (List Law) ℕ V where
  revise := (· ++ ·)
  empty := []
  extract := agent
  revise_assoc := List.append_assoc
  revise_empty_left := List.nil_append
  revise_empty_right := List.append_nil

/-- The answers of a sequence of views stop changing, each from some stage on. -/
def Settles (r : ℕ → ∀ q, A q) (v : ∀ q, A q) : Prop := ∀ q, ∀ᶠ n in atTop, r n q = v q

/-- How often the answer to a question changes. -/
noncomputable def price (r : ℕ → ∀ q, A q) (q : ℕ) : ℕ∞ := {n | r (n + 1) q ≠ r n q}.encard

theorem Settles.unique {r : ℕ → ∀ q, A q} {v v' : ∀ q, A q} (settles : Settles r v)
    (settles' : Settles r v') : v = v' := by
  funext q
  obtain ⟨n, here, there⟩ := ((settles q).and (settles' q)).exists
  exact here.symm.trans there

/-- An answer that changes only finitely often settles. -/
theorem eventually_eq_of_price_ne_top {r : ℕ → ∀ q, A q} {q : ℕ} (finite : price r q ≠ ⊤) :
    ∃ y, ∀ᶠ n in atTop, r n q = y := by
  have bounded : {n | r (n + 1) q ≠ r n q}.Finite := Set.encard_ne_top_iff.mp finite
  obtain ⟨last, isLast⟩ := bounded.bddAbove
  refine ⟨r (last + 1) q, eventually_atTop.mpr ⟨last + 1, fun n later => ?_⟩⟩
  induction n, later using Nat.le_induction with
  | base => rfl
  | succ n later ih =>
    refine Eq.trans ?_ ih
    by_contra changed
    exact absurd (isLast changed) (by omega)

/-- **A finite price for every answer is enough to settle.** -/
theorem exists_settles_of_price_ne_top {r : ℕ → ∀ q, A q} (finite : ∀ q, price r q ≠ ⊤) :
    ∃ v, Settles r v := by
  choose v settles using fun q => eventually_eq_of_price_ne_top (finite q)
  exact ⟨v, settles⟩

/-- An answer that settles changed only finitely often. -/
theorem Settles.price_ne_top {r : ℕ → ∀ q, A q} {v : ∀ q, A q} (settles : Settles r v) (q : ℕ) :
    price r q ≠ ⊤ := by
  obtain ⟨start, constant⟩ := eventually_atTop.mp (settles q)
  refine Set.encard_ne_top_iff.mpr ((Set.finite_Iio start).subset fun n changed => ?_)
  by_contra late
  have later : start ≤ n := by simpa using late
  exact changed ((constant (n + 1) (by omega)).trans (constant n later).symm)

/-- An answer that never changes costs nothing, and conversely. -/
theorem price_eq_zero_iff {r : ℕ → ∀ q, A q} {q : ℕ} : price r q = 0 ↔ ∀ n, r n q = r 0 q := by
  rw [price, Set.encard_eq_zero, Set.eq_empty_iff_forall_notMem]
  constructor
  · intro never n
    induction n with
    | zero => rfl
    | succ n ih => exact (not_not.mp (never n)).trans ih
  · intro constant n changed
    exact changed ((constant (n + 1)).trans (constant n).symm)

/-- **Answers that change only from no to yes** cost at most one change each, and settle on yes exactly
when yes is ever said. -/
theorem settles_of_persistent {r : ℕ → ℕ → Bool} (stays : ∀ n q, r n q = true → r (n + 1) q = true) :
    (∀ q, price r q ≤ 1) ∧ ∃ v, Settles r v ∧ ∀ q, v q = true ↔ ∃ n, r n q = true := by
  have later {n m q : ℕ} (le : n ≤ m) (yes : r n q = true) : r m q = true := by
    induction m, le using Nat.le_induction with
    | base => exact yes
    | succ m _ ih => exact stays m q ih
  have cheap (q : ℕ) : price r q ≤ 1 := by
    refine Set.encard_le_one_iff.mpr fun n m changed changed' => ?_
    have up {n : ℕ} (changed : r (n + 1) q ≠ r n q) : r n q = false ∧ r (n + 1) q = true := by
      cases before : r n q with
      | true => exact absurd ((stays n q before).trans before.symm) changed
      | false =>
        rw [before] at changed
        exact ⟨rfl, by simpa using changed⟩
    rcases lt_trichotomy n m with less | equal | less
    · have := later less (up changed).2
      rw [(up changed').1] at this
      exact absurd this (by decide)
    · exact equal
    · have := later less (up changed').2
      rw [(up changed).1] at this
      exact absurd this (by decide)
  obtain ⟨v, settles⟩ := exists_settles_of_price_ne_top fun q => ne_top_of_le_ne_top (by simp) (cheap q)
  refine ⟨cheap, v, settles, fun q => ⟨fun yes => ?_, fun ⟨n, yes⟩ => ?_⟩⟩
  · obtain ⟨n, same⟩ := (settles q).exists
    exact ⟨n, same.trans yes⟩
  · obtain ⟨m, same, late⟩ := ((settles q).and (eventually_ge_atTop n)).exists
    exact same.symm.trans (later late yes)

/-- A set of stages is no larger than all its finite initial parts. -/
theorem encard_le_of_forall_range {S : Set ℕ} {bound : ℕ} [DecidablePred (· ∈ S)]
    (small : ∀ m, ((Finset.range m).filter (· ∈ S)).card ≤ bound) : S.encard ≤ bound := by
  by_contra large
  obtain ⟨T, sub, size⟩ := Set.exists_subset_encard_eq (s := S) (k := (bound + 1 : ℕ))
    (by rw [not_le] at large; exact_mod_cast Order.add_one_le_of_lt large)
  have finite : T.Finite := Set.finite_of_encard_eq_coe size
  obtain ⟨last, isLast⟩ := finite.bddAbove
  have inside : finite.toFinset ⊆ (Finset.range (last + 1)).filter (· ∈ S) := by
    intro n member
    rw [Set.Finite.mem_toFinset] at member
    exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le (isLast member)), sub member⟩
  have := (Finset.card_le_card inside).trans (small (last + 1))
  rw [finite.encard_eq_coe_toFinset_card] at size
  have : finite.toFinset.card = bound + 1 := by exact_mod_cast size
  omega

/-- A natural number at or below `bound` that decreases at no more than `k` stages changes at most
`(k + 1) * bound` times at the other stages. -/
theorem encard_changes_le_of_drops {f : ℕ → ℕ} {D : Set ℕ} {k bound : ℕ} (few : D.encard ≤ k)
    (mono : ∀ n ∉ D, f n ≤ f (n + 1)) (below : ∀ n, f n ≤ bound) :
    {n | n ∉ D ∧ f (n + 1) ≠ f n}.encard ≤ ((k + 1) * bound : ℕ) := by
  classical
  have account (m : ℕ) :
      ((Finset.range m).filter (· ∈ {n | n ∉ D ∧ f (n + 1) ≠ f n})).card + f 0 ≤
        f m + bound * ((Finset.range m).filter (· ∈ D)).card := by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Finset.range_add_one, Finset.filter_insert, Finset.filter_insert]
      by_cases drop : m ∈ D
      · rw [ite_eq_right (show ¬ m ∈ {n | n ∉ D ∧ f (n + 1) ≠ f n} from fun h => h.1 drop),
          ite_eq_left drop, Finset.card_insert_of_notMem (by simp), mul_add, mul_one]
        have := below m
        omega
      · rw [ite_eq_right drop]
        have step := mono m drop
        by_cases changed : f (m + 1) ≠ f m
        · rw [ite_eq_left (show m ∈ {n | n ∉ D ∧ f (n + 1) ≠ f n} from ⟨drop, changed⟩),
            Finset.card_insert_of_notMem (by simp)]
          omega
        · rw [ite_eq_right (show ¬ m ∈ {n | n ∉ D ∧ f (n + 1) ≠ f n} from fun h => changed h.2)]
          omega
  refine encard_le_of_forall_range fun m => ?_
  have drops : ((Finset.range m).filter (· ∈ D)).card ≤ k := by
    have : (((Finset.range m).filter (· ∈ D) : Finset ℕ) : Set ℕ).encard ≤ k :=
      (Set.encard_le_encard fun n member => (Finset.mem_filter.mp member).2).trans few
    rw [Set.encard_coe_eq_coe_finsetCard] at this
    exact_mod_cast this
  have := account m
  have := below m
  have := Nat.mul_le_mul_left bound drops
  calc ((Finset.range m).filter (· ∈ {n | n ∉ D ∧ f (n + 1) ≠ f n})).card
      ≤ bound + bound * k := by omega
    _ = (k + 1) * bound := by ring

/-- A natural number that never decreases and stays at or below `bound` changes at most `bound`
times. -/
theorem encard_changes_le {f : ℕ → ℕ} (mono : Monotone f) {bound : ℕ} (below : ∀ n, f n ≤ bound) :
    {n | f (n + 1) ≠ f n}.encard ≤ bound := by
  simpa using encard_changes_le_of_drops (D := ∅) (k := 0) (by simp)
    (fun n _ => mono (Nat.le_add_right n 1)) below

/-! ## Coherence -/

section Coherence

variable (ask : World → ∀ q, A q)

/-- **Coherent**: the view is the view of one world that satisfies all laws of the source. -/
def Coherent (L : ℕ → Law) (v : ∀ q, A q) : Prop := ∃ w, (∀ i, Sat w (L i)) ∧ ask w = v

/-- **Coherent so far**, at every stage: every finite part of the view is, for every finite part of the
laws, what some world satisfying these laws answers. -/
def CoherentSoFar (L : ℕ → Law) (v : ∀ q, A q) : Prop :=
  ∀ n k, ∃ w ∈ possible Sat (history L n), ∀ q < k, ask w q = v q

/-- A source is satisfiable when one world satisfies all its laws. -/
def Satisfiable (L : ℕ → Law) : Prop := ∃ w, ∀ i, Sat w (L i)

/-- Every finite part of the source leaves some world possible. -/
def SatisfiableSoFar (L : ℕ → Law) : Prop := ∀ n, (possible Sat (history L n)).Nonempty

/-- The questions leave no gap: a view all of whose finite parts occur in worlds is the view of a
world. -/
def LimitsRealized : Prop := ∀ v : ∀ q, A q, (∀ k, ∃ w, ∀ q < k, ask w q = v q) → ∃ w, ask w = v

variable {Sat ask} {L : ℕ → Law} {v : ∀ q, A q}

theorem Satisfiable.soFar (satisfiable : Satisfiable Sat L) : SatisfiableSoFar Sat L :=
  fun _ => satisfiable.imp fun _ all => mem_possible_history.mpr fun i _ => all i

theorem Coherent.satisfiable (coherent : Coherent Sat ask L v) : Satisfiable Sat L :=
  coherent.imp fun _ => And.left

theorem CoherentSoFar.satisfiableSoFar (coherent : CoherentSoFar Sat ask L v) : SatisfiableSoFar Sat L :=
  fun n => (coherent n 0).imp fun _ => And.left

theorem Coherent.soFar : Coherent Sat ask L v → CoherentSoFar Sat ask L v := by
  rintro ⟨w, all, rfl⟩ n k
  exact ⟨w, mem_possible_history.mpr fun i _ => all i, fun _ _ => rfl⟩

/-- **Coherent so far is the closure**: the view lies in the closure of what remains possible, at every
stage.  Answers carry the discrete topology. -/
theorem coherentSoFar_iff_mem_closure [∀ q, TopologicalSpace (A q)] [∀ q, DiscreteTopology (A q)] :
    CoherentSoFar Sat ask L v ↔ ∀ n, v ∈ closure (ask '' possible Sat (history L n)) := by
  refine forall_congr' fun n => ?_
  rw [(PiNat.isTopologicalBasis_cylinders A).mem_closure_iff]
  constructor
  · rintro near _ ⟨centre, k, rfl⟩ inside
    obtain ⟨w, member, agrees⟩ := near k
    refine ⟨ask w, ?_, w, member, rfl⟩
    rw [← PiNat.mem_cylinder_iff_eq.mp inside]
    exact agrees
  · intro near k
    obtain ⟨_, inside, w, member, rfl⟩ := near _ ⟨v, k, rfl⟩ (PiNat.self_mem_cylinder v k)
    exact ⟨w, member, inside⟩

/-- **For laws that finitely many answers can refute, coherent so far is coherent.** -/
theorem coherent_of_coherentSoFar (complete : LimitsRealized ask)
    (refutable : ∀ i, FinitelyRefutable (questionObservation ask) fun w => Sat w (L i))
    (soFar : CoherentSoFar Sat ask L v) : Coherent Sat ask L v := by
  obtain ⟨w, rfl⟩ := complete v fun k => (soFar 0 k).imp fun _ => And.right
  refine ⟨w, fun i => ?_, rfl⟩
  by_contra violated
  obtain ⟨stage, refutes⟩ := refutable i w violated
  obtain ⟨other, member, agrees⟩ := soFar (i + 1) stage
  exact refutes other ((questionObservation_eq_iff ask stage other w).mpr agrees)
    (mem_possible_history.mp member i (Nat.lt_succ_self i))

/-- Answer sequences themselves leave no gap. -/
theorem limitsRealized_id : LimitsRealized (id : (∀ q, A q) → ∀ q, A q) := fun v _ => ⟨v, rfl⟩

end Coherence

/-! ## In one fixed world -/

/-- **With the right answers built in, nothing has to be paid**: for any one satisfiable source some
agent is coherent from the start and never changes an answer.  Nothing says that it is computable. -/
theorem exists_agent_of_satisfiable (ask : World → ∀ q, A q) {L : ℕ → Law}
    (satisfiable : Satisfiable Sat L) :
    ∃ agent : Agent Law A, ∃ v, Settles (run agent L) v ∧ Coherent Sat ask L v ∧
      ∀ q, price (run agent L) q = 0 := by
  obtain ⟨w, all⟩ := satisfiable
  exact ⟨fun _ => ask w, ask w, fun _ => Eventually.of_forall fun _ => rfl, ⟨w, all, rfl⟩,
    fun _ => price_eq_zero_iff.mpr fun _ => rfl⟩

end Mettapedia.Logic.WorldModel.DefiniteViews
