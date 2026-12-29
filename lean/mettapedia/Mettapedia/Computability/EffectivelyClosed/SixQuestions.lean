module

public import Mettapedia.Computability.EffectivelyClosed.ContraryWorld
public import Mettapedia.Logic.WorldModel.DefiniteViews.KindsOfLaws

/-!
# Six questions about one answer

About the answer to a question in a world one can ask six different things:

1. what it *is* in this world: `ask w q`;
2. whether the laws *determine* it: all lawful worlds agree (`Determined`);
3. whether a program can *compute* it without being told anything;
4. whether it is *shown* at a finite stage: finitely many laws determine it (`Shown`);
5. whether it can be *learned*: one agent settles on it, on all sources of a class (`Learnable`);
6. whether coherent answers can be *maintained*: one agent settles on some coherent view (`Maintainable`).

Some implications hold (`Shown.determined`, `Maintainable.learnable`), and for laws that finitely many
answers can refute, about questions with finitely many possible answers, what is determined is shown
(`determined_iff_shown`).  In general all six differ:

* `exists_not_determined`: lawful worlds that differ on every question, although one program maintains a
  lawful view;
* `shown_not_computable`: every answer is shown at a finite stage, and no program computes them;
* `determined_not_learnable`: the laws determine the answer, and no agent, computable or not, learns it;
* `learnable_not_shown`: an agent learns the answer, and no finite stage shows it.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Computability.EffectivelyClosed

open Set Filter MeasureTheory
open Mettapedia.Logic.WorldModel.OpenEnded Mettapedia.Logic.WorldModel.FiniteEvidence
open Mettapedia.Logic.WorldModel.DefiniteViews
open scoped ENNReal

universe uW uL uA

variable {World : Type uW} {Law : Type uL} {A : ℕ → Type uA}

section Definitions

variable (Sat : World → Law → Prop) (ask : World → ∀ q, A q)

/-- The laws determine the answer: all worlds that satisfy them agree on it. -/
def Determined (L : ℕ → Law) (q : ℕ) : Prop :=
  ∀ w w', (∀ i, Sat w (L i)) → (∀ i, Sat w' (L i)) → ask w q = ask w' q

/-- Finitely many of the laws already determine the answer. -/
def Shown (L : ℕ → Law) (q : ℕ) : Prop :=
  ∃ n, ∀ w ∈ possible Sat (history L n), ∀ w' ∈ possible Sat (history L n), ask w q = ask w' q

/-- One agent settles on the right answer, on every source of a class and whatever lawful world it is told
about. -/
def Learnable (sources : Set (ℕ → Law)) (q : ℕ) : Prop :=
  ∃ agent : Agent Law A, ∀ L ∈ sources, ∀ w, (∀ i, Sat w (L i)) → ∀ᶠ n in atTop, run agent L n q = ask w q

/-- One agent settles on some coherent view, on every source of a class. -/
def Maintainable (sources : Set (ℕ → Law)) : Prop :=
  ∃ agent : Agent Law A, ∀ L ∈ sources, ∃ v, Settles (run agent L) v ∧ Coherent Sat ask L v

end Definitions

variable {Sat : World → Law → Prop} {ask : World → ∀ q, A q} {L : ℕ → Law} {q : ℕ}

theorem Shown.determined (shown : Shown Sat ask L q) : Determined Sat ask L q := by
  obtain ⟨n, agree⟩ := shown
  exact fun w w' lawful lawful' => agree w (mem_possible_history.mpr fun i _ => lawful i) w'
    (mem_possible_history.mpr fun i _ => lawful' i)

/-- Whoever maintains coherent views learns every answer that the laws determine. -/
theorem Maintainable.learnable {sources : Set (ℕ → Law)} (maintainable : Maintainable Sat ask sources)
    (determined : ∀ L ∈ sources, Determined Sat ask L q) : Learnable Sat ask sources q := by
  obtain ⟨agent, good⟩ := maintainable
  refine ⟨agent, fun L member w lawful => ?_⟩
  obtain ⟨_, settles, w', lawful', rfl⟩ := good L member
  rw [determined L member w w' lawful lawful']
  exact settles q

/-- **For "never" laws and finitely many possible answers, what is determined is shown.** -/
theorem determined_iff_shown (N : Numbering A) (complete : LimitsRealized ask)
    (refutable : ∀ i, FinitelyRefutable (questionObservation ask) fun w => Sat w (L i)) :
    Determined Sat ask L q ↔ Shown Sat ask L q := by
  refine ⟨fun determined => ?_, Shown.determined⟩
  by_contra open_
  have : Finite (A q) := Finite.of_injective (fun y => (⟨N.num q y, N.num_lt q y⟩ : Fin (N.size q)))
    fun _ _ same => N.num_injective q (Fin.mk.inj same)
  -- at every stage two different answers are possible, and some pair is possible at all stages
  have differ (n : ℕ) : ∃ y : A q × A q, y.1 ≠ y.2 ∧ (∃ w ∈ possible Sat (history L n), ask w q = y.1) ∧
      ∃ w ∈ possible Sat (history L n), ask w q = y.2 := by
    by_contra none
    refine open_ ⟨n, fun w member w' member' => ?_⟩
    by_contra other
    exact none ⟨(ask w q, ask w' q), other, ⟨w, member, rfl⟩, w', member', rfl⟩
  choose pair different first second using differ
  obtain ⟨y, often⟩ := Finite.exists_infinite_fiber pair
  have always (n : ℕ) : y.1 ≠ y.2 ∧ (∃ w ∈ possible Sat (history L n), ask w q = y.1) ∧
      ∃ w ∈ possible Sat (history L n), ask w q = y.2 := by
    obtain ⟨m, member, late⟩ := (Set.infinite_coe_iff.mp often).exists_gt n
    have same : pair m = y := member
    refine ⟨same ▸ different m, ?_, ?_⟩
    · obtain ⟨w, inside, value⟩ := first m
      exact ⟨w, possible_anti L late.le inside, value.trans (by rw [same])⟩
    · obtain ⟨w, inside, value⟩ := second m
      exact ⟨w, possible_anti L late.le inside, value.trans (by rw [same])⟩
  -- so two lawful worlds differ
  have reach (z : A q) (possible_ : ∀ n, ∃ w ∈ possible Sat (history L n), ask w q = z) :
      ∃ w, (∀ i, Sat w (L i)) ∧ ask w q = z := by
    obtain ⟨w₀, _, value₀⟩ := possible_ 0
    obtain ⟨u, coherent, agrees⟩ := exists_coherentSoFar_extending (Sat := Sat) (ask := ask) (L := L) N
      (group := fun i => i = q) (c := True) (v := ask w₀) fun n _ => by
        obtain ⟨w, member, value⟩ := possible_ n
        exact ⟨w, member, fun i _ here => by
          obtain rfl : i = q := of_eq_true here
          exact value.trans value₀.symm⟩
    obtain ⟨w, lawful, rfl⟩ := coherent_of_coherentSoFar complete refutable coherent
    exact ⟨w, lawful, (agrees q (eq_true rfl)).trans value₀⟩
  obtain ⟨w, lawful, value⟩ := reach y.1 fun n => (always n).2.1
  obtain ⟨w', lawful', value'⟩ := reach y.2 fun n => (always n).2.2
  exact (always 0).1 (value.symm.trans ((determined w w' lawful lawful').trans value'))

/-! ## The six are different -/

/-- **What exists is not determined, and can still be maintained.**  In a computable world no question is
determined by the laws, and one program maintains a lawful view. -/
theorem exists_not_determined :
    ∃ L : ℕ → Pattern, Computable L ∧ (∀ q, ¬ Determined Allows (id : (ℕ → Bool) → ℕ → Bool) L q) ∧
      ∃ v, Settles (run patternAgent L) v ∧ ∀ i, Allows v (L i) := by
  obtain ⟨L, computable, few, _⟩ := exists_contrary_world 2
  have extend (q : ℕ) (b : Bool) : ∃ x, (∀ n, Allows x (L n)) ∧ x q = b := by
    obtain ⟨x, lawful, agrees⟩ := exists_lawful_extending few (questions := {q}) (by simp) fun _ => b
    exact ⟨x, lawful, agrees q (Finset.mem_singleton_self q)⟩
  refine ⟨L, computable, fun q determined => ?_, ?_⟩
  · obtain ⟨x, lawful, yes⟩ := extend q true
    obtain ⟨y, lawful', no⟩ := extend q false
    have := determined x y lawful lawful'
    simp only [id] at this
    rw [yes, no] at this
    exact absurd this (by decide)
  · obtain ⟨x, lawful, _⟩ := extend 0 true
    obtain ⟨v, settles, all, _⟩ := patternAgent_settles (Satisfiable.soFar (Sat := Allows) ⟨x, lawful⟩)
    exact ⟨v, settles, all⟩

/-- **What is shown need not be computable.**  Every answer is shown at a finite stage, and no computable
sequence is lawful. -/
theorem shown_not_computable :
    ∃ L : ℕ → Pattern, Satisfiable Allows L ∧ (∀ q, Shown Allows (id : (ℕ → Bool) → ℕ → Bool) L q) ∧
      ∀ v, (∀ i, Allows v (L i)) → ¬ Computable v := by
  classical
  let x : ℕ → Bool := fun n => decide ((Nat.Partrec.Code.eval (Denumerable.ofNat Nat.Partrec.Code n) 0).Dom)
  refine ⟨revealing x, ⟨x, fun i => allows_revealing.mpr rfl⟩, fun q => ⟨q + 1, fun w member w' member' => ?_⟩,
    fun v lawful computable => ?_⟩
  · have := allows_revealing.mp (mem_possible_history.mp member q (Nat.lt_succ_self q))
    have := allows_revealing.mp (mem_possible_history.mp member' q (Nat.lt_succ_self q))
    simp_all
  · have same : v = x := funext fun n => allows_revealing.mp (lawful n)
    subst same
    refine ComputablePred.halting_problem 0 (ComputablePred.computable_iff.mpr
      ⟨fun c => x (Encodable.encode c), computable.comp Computable.encode, ?_⟩)
    funext c
    simp [x]

/-- The laws of `KindsOfLaws` together with the law "again and again". -/
def Recurrent (x : ℕ → Bool) (law : ℕ × Bool) : Prop := AgainAndAgain x ∧ Told x law

/-- **What is determined need not be learnable.**  On the satisfiable sources of these laws that determine the
answer to question 0, no agent learns it, computable or not. -/
theorem determined_not_learnable :
    ¬ Learnable Recurrent (id : (ℕ → Bool) → ℕ → Bool)
      {L | Satisfiable Recurrent L ∧ Determined Recurrent (id : (ℕ → Bool) → ℕ → Bool) L 0} 0 := by
  rintro ⟨agent, learns⟩
  obtain ⟨L, right, ⟨x, again, lawful⟩, forced, fails⟩ := no_agent_for_recurrence agent
  have value (y : ℕ → Bool) (all : ∀ i, Recurrent y (L i)) : y 0 = right :=
    forced y (all 0).1 fun i => (all i).2
  refine fails ?_
  have := learns L ⟨⟨x, fun i => ⟨again, lawful i⟩⟩, fun y y' all all' => (value y all).trans (value y' all').symm⟩
    x fun i => ⟨again, lawful i⟩
  simpa only [id, forced x again lawful] using this

/-- The laws of `KindsOfLaws` together with the law "some day". -/
def Eventual (x : ℕ → Bool) (law : Option (Bool × ℕ)) : Prop := SomeDay x ∧ Barred x law

/-- **What is learnable need not be shown.**  On the satisfiable sources of these laws that determine the
answer to question 0, one agent learns it; and on one of them no finite stage shows it. -/
theorem learnable_not_shown :
    Learnable Eventual (id : (ℕ → Bool) → ℕ → Bool)
        {L | Satisfiable Eventual L ∧ Determined Eventual (id : (ℕ → Bool) → ℕ → Bool) L 0} 0 ∧
      ∃ L, Satisfiable Eventual L ∧ Determined Eventual (id : (ℕ → Bool) → ℕ → Bool) L 0 ∧
        ¬ Shown Eventual (id : (ℕ → Bool) → ℕ → Bool) L 0 := by
  constructor
  · -- the agent that works with the first day on which the answer can still be yes
    have refutableF (k : ℕ) : FinitelyRefutable (questionObservation (id : (ℕ → Bool) → ℕ → Bool))
        fun x => x (k + 1) = true := by
      intro x no
      exact ⟨k + 2, fun y same yes => no (((questionObservation_eq_iff id (k + 2) y x).mp same (k + 1)
        (Nat.lt_succ_self _)).symm.trans yes)⟩
    obtain ⟨agent, good⟩ := exists_agent_persistence (Sat := Barred) (ask := (id : (ℕ → Bool) → ℕ → Bool))
      (F := fun k x => x (k + 1) = true) Numbering.bool limitsRealized_id barred_finitelyRefutable refutableF
    refine ⟨agent, fun L ⟨⟨x, all⟩, determined⟩ w lawful => ?_⟩
    have day (y : ℕ → Bool) : SomeDay y ↔ ∃ k, y (k + 1) = true :=
      ⟨fun ⟨k, one, yes⟩ => ⟨k - 1, by rwa [Nat.sub_add_cancel one]⟩, fun ⟨k, yes⟩ => ⟨k + 1, by omega, yes⟩⟩
    obtain ⟨⟨_, settles, w', way, barred, rfl⟩, _⟩ := good L ⟨x, (day x).mp (all 0).1, fun i => (all i).2⟩
    have same := determined w w' lawful fun i => ⟨(day w').mpr way, barred i⟩
    simp only [id] at same
    simpa only [id, same] using settles 0
  · -- "if the first answer is yes, the answers up to n + 1 are no", for every n
    refine ⟨fun n => some (true, n + 1), ⟨fun k => decide (k = 1), fun i => ⟨⟨1, le_rfl, by simp⟩,
      fun first => absurd first (by simp)⟩⟩, fun x y all all' => ?_, ?_⟩
    · have no (z : ℕ → Bool) (all : ∀ i, Eventual z (some (true, i + 1))) : z 0 = false := by
        by_contra yes
        rw [Bool.not_eq_false] at yes
        obtain ⟨k, one, here⟩ := (all 0).1
        have := (all k).2 yes k one (Nat.le_succ k)
        rw [here] at this
        exact absurd this (by decide)
      exact (no x all).trans (no y all').symm
    · rintro ⟨n, agree⟩
      have := agree (fun k => decide (k = 0 ∨ k = n + 2))
        (mem_possible_history.mpr fun i less => ⟨⟨n + 2, by omega, by simp⟩, fun _ k one le => by
          simp only [decide_eq_false_iff_not]
          omega⟩)
        (fun k => decide (k = 1))
        (mem_possible_history.mpr fun i _ => ⟨⟨1, le_rfl, by simp⟩, fun first => absurd first (by simp)⟩)
      exact absurd this (by simp)

end Mettapedia.Computability.EffectivelyClosed
