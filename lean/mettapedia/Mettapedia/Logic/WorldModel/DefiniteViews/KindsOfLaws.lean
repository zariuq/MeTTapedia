module

public import Mettapedia.Logic.WorldModel.DefiniteViews.Opponents

/-!
# What patience can reach depends on the kind of law

`ReflectedOrder` treats laws that finitely many answers can refute: "never".  They are the safety
properties.  This module adds a single law of another kind, known from the start, and lets the source
tell only "never" laws besides.

* **"Some day", or "from some day on"** (`exists_agent_persistence`).  If the additional law is a union
  of countably many refutable ones, one agent still settles coherently on every satisfiable source.
  But there is no bound on the changes any more, not even for one question (`no_bound_for_some_day`).
* **"Again and again"** (`no_agent_for_recurrence`).  With one law of this kind no agent settles on all
  satisfiable sources, computable or not.  It fails already on one question whose answer the laws
  determine: the source tells it the opposite of what it says at the moment.
* **Parts, and parts for ever** (`exists_agent_for_parts`, `no_agent_for_parts_for_ever`).  The same
  difference without any law: whether some attempt to split a thing succeeds is settled with one change of
  mind, whether attempts succeed for ever is not.  The first is about the thing itself if the instrument
  is complete (`Splitting.isAtom_iff`).  Then the second asks whether there are smallest parts, and nobody can be
  sure to find out (`no_agent_for_smallest_parts`).
* **Infinitely many possible answers** (`no_agent_for_infinite_answers`).  The same happens with "never"
  laws alone when a question may have infinitely many answers.

These are the safety, guarantee, persistence and recurrence properties of Manna and Pnueli.  The
formula for recurrence along a path, and its games, are in `Logic.ModalMuCalculusBuchi`.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Logic.WorldModel.DefiniteViews

open Set Filter
open Mettapedia.Logic.WorldModel.OpenEnded
open Mettapedia.Logic.WorldModel.FiniteEvidence

universe uW uL uA

variable {World : Type uW} {Law : Type uL} {A : ℕ → Type uA}

/-- What settles after some stages settles. -/
theorem Settles.of_tail {r : ℕ → ∀ q, A q} {v : ∀ q, A q} {start : ℕ}
    (settles : Settles (fun n => r (n + start)) v) : Settles r v := by
  intro q
  obtain ⟨m, constant⟩ := eventually_atTop.mp (settles q)
  refine eventually_atTop.mpr ⟨m + start, fun n late => ?_⟩
  have here : r (n - start + start) q = v q := constant (n - start) (by omega)
  rwa [Nat.sub_add_cancel (by omega)] at here

theorem take_history {L : ℕ → Law} {i n : ℕ} (le : i ≤ n) : (history L n).take i = history L i := by
  rw [history, history, ← List.map_take, List.take_range, Nat.min_eq_left le]

/-! ## One law that says "some day" or "from some day on" -/

section Persistence

variable (Sat : World → Law → Prop) (ask : World → ∀ q, A q) (F : ℕ → World → Prop)

/-- The worlds left possible in which the additional law holds in its `k`-th way. -/
def possibleBy (laws : List Law) (k : ℕ) : Set World := possible Sat laws ∩ {w | F k w}

open Classical in
/-- The agent works with the first way that is still possible. -/
noncomputable def firstWay [∀ q, Nonempty (A q)] (N : Numbering A) : Agent Law A := fun laws =>
  firstView N (fun _ => True) (ask '' possibleBy Sat F laws (sInf {k | (possibleBy Sat F laws k).Nonempty}))

variable {Sat ask F}

/-- **One "from some day on" does no harm.**  Let the additional law hold when one of the properties
`F k` holds, each of which finitely many answers can refute.  Then one agent settles coherently on every
source of refutable laws that is satisfiable together with it.  It goes through the ways `k` in their order
and never back, not beyond the first way that is lawful in the end, and at every stage its answers to finitely
many questions are those of a world of the present way. -/
theorem exists_agent_persistence [∀ q, Nonempty (A q)] (N : Numbering A) (complete : LimitsRealized ask)
    (refutable : ∀ law, FinitelyRefutable (questionObservation ask) fun w => Sat w law)
    (refutableF : ∀ k, FinitelyRefutable (questionObservation ask) (F k)) :
    ∃ agent : Agent Law A, ∀ L : ℕ → Law, (∃ w, (∃ k, F k w) ∧ ∀ i, Sat w (L i)) →
      (∃ v, Settles (run agent L) v ∧ ∃ w, (∃ k, F k w) ∧ (∀ i, Sat w (L i)) ∧ ask w = v) ∧
        ∃ way : ℕ → ℕ, Monotone way ∧ (∀ k w, F k w → (∀ i, Sat w (L i)) → ∀ n, way n ≤ k) ∧
          ∀ n m, ∃ w, F (way n) w ∧ ∀ q < m, ask w q = run agent L n q := by
  classical
  refine ⟨firstWay Sat ask F N, fun L ⟨w₀, ⟨k₀, way₀⟩, all₀⟩ => ?_⟩
  let ways (n : ℕ) : Set ℕ := {k | (possibleBy Sat F (history L n) k).Nonempty}
  let way (n : ℕ) : ℕ := sInf (ways n)
  have shrink {n m : ℕ} (le : n ≤ m) (k : ℕ) :
      possibleBy Sat F (history L m) k ⊆ possibleBy Sat F (history L n) k :=
    fun w member => ⟨possible_anti L le member.1, member.2⟩
  have witness (n : ℕ) : k₀ ∈ ways n := ⟨w₀, mem_possible_history.mpr fun i _ => all₀ i, way₀⟩
  have mono : Monotone way := fun n m le =>
    Nat.sInf_le ((Nat.sInf_mem ⟨k₀, witness m⟩).mono (shrink le _))
  have below (n : ℕ) : way n ≤ k₀ := Nat.sInf_le (witness n)
  refine ⟨?_, way, mono, fun k w here all n =>
    Nat.sInf_le ⟨w, mem_possible_history.mpr fun i _ => all i, here⟩, fun n m => ?_⟩
  swap
  · obtain ⟨_, ⟨w, member, rfl⟩, near⟩ := exists_agrees_firstView (N := N) (B := fun _ => True)
      ((Nat.sInf_mem (s := ways n) ⟨k₀, witness n⟩).image ask) m
    exact ⟨w, member.2, fun q less => near q less trivial⟩
  -- from some stage on the agent works with one way
  obtain ⟨k, eventually⟩ : ∃ k, ∀ᶠ n in atTop, way n = k := by
    have finite : price (A := fun _ => ℕ) (fun n _ => way n) 0 ≠ ⊤ :=
      ne_top_of_le_ne_top (ENat.natCast_ne_top k₀) (encard_changes_le mono below)
    exact eventually_eq_of_price_ne_top finite
  obtain ⟨start, constant⟩ := eventually_atTop.mp eventually
  let K (n : ℕ) : Set (∀ q, A q) := ask '' possibleBy Sat F (history L (n + start)) k
  have shrinking : Antitone K := fun n m le => image_mono (shrink (by omega) k)
  have nonempty (n : ℕ) : (K n).Nonempty := by
    have := Nat.sInf_mem (s := ways (n + start)) ⟨k₀, witness _⟩
    rw [show sInf (ways (n + start)) = k from constant (n + start) (by omega)] at this
    exact this.image ask
  have same (n : ℕ) : run (firstWay Sat ask F N) L (n + start) = firstView N (fun _ => True) (K n) := by
    change firstView N (fun _ => True) (ask '' possibleBy Sat F (history L (n + start)) (way (n + start))) = _
    rw [constant (n + start) (by omega)]
  obtain ⟨v, settles⟩ := exists_settles_of_price_ne_top
    (r := fun n => firstView N (fun _ => True) (K n)) fun q => ne_top_of_le_ne_top (ENat.natCast_ne_top _)
      (price_firstView_le (N := N) (B := fun _ => True) shrinking nonempty (q := q) trivial)
  refine ⟨v, Settles.of_tail (start := start) (by simpa only [same] using settles), ?_⟩
  -- every finite part of the final view fits the laws and this way
  have fits (n m : ℕ) : ∃ w ∈ possibleBy Sat F (history L n) k, ∀ q < m, ask w q = v q := by
    have all : ∀ᶠ i in atTop, ∀ q ∈ Finset.range m, firstView N (fun _ => True) (K i) q = v q :=
      (Filter.eventually_all_finset _).mpr fun q _ => settles q
    obtain ⟨i, later, agrees⟩ := ((eventually_ge_atTop n).and all).exists
    obtain ⟨_, ⟨w, member, rfl⟩, near⟩ :=
      exists_agrees_firstView (N := N) (B := fun _ => True) (nonempty i) m
    exact ⟨w, shrink (by omega) k member,
      fun q less => (near q less trivial).trans (agrees q (Finset.mem_range.mpr less))⟩
  obtain ⟨w, rfl⟩ := complete v fun m => (fits 0 m).imp fun _ => And.right
  refine ⟨w, ⟨k, ?_⟩, fun i => ?_, rfl⟩
  · by_contra violated
    obtain ⟨stage, refutes⟩ := refutableF k w violated
    obtain ⟨other, member, agrees⟩ := fits 0 stage
    exact refutes other ((questionObservation_eq_iff ask stage other w).mpr agrees) member.2
  · by_contra violated
    obtain ⟨stage, refutes⟩ := refutable (L i) w violated
    obtain ⟨other, member, agrees⟩ := fits (i + 1) stage
    exact refutes other ((questionObservation_eq_iff ask stage other w).mpr agrees)
      (mem_possible_history.mp member.1 i (Nat.lt_succ_self i))

end Persistence

/-! ## No bound on the changes -/

section SomeDay

/-- "If the first answer is `b`, then the answers `1, …, n` are all no", or nothing. -/
def Barred (x : ℕ → Bool) : Option (Bool × ℕ) → Prop
  | some (b, n) => x 0 = b → ∀ k, 1 ≤ k → k ≤ n → x k = false
  | none => True

/-- "Some day the answer is yes." -/
def SomeDay (x : ℕ → Bool) : Prop := ∃ k, 1 ≤ k ∧ x k = true

theorem barred_finitelyRefutable (law : Option (Bool × ℕ)) :
    FinitelyRefutable (questionObservation (id : (ℕ → Bool) → ℕ → Bool)) fun x => Barred x law := by
  intro x violated
  match law with
  | none => exact absurd trivial violated
  | some (b, n) =>
    refine ⟨n + 1, fun y same holds => violated fun first k one le => ?_⟩
    have agree := (questionObservation_eq_iff id (n + 1) y x).mp same
    exact (agree k (by omega)).symm.trans (holds ((agree 0 (by omega)).trans first) k one le)

theorem someDay_finitelyConfirmable :
    FinitelyConfirmable (questionObservation (id : (ℕ → Bool) → ℕ → Bool)) SomeDay := by
  rintro x ⟨k, one, yes⟩
  exact ⟨k + 1, fun y same =>
    ⟨k, one, ((questionObservation_eq_iff id (k + 1) y x).mp same k (Nat.lt_succ_self k)).trans yes⟩⟩

/-- How often the first answer has changed so far. -/
def changesSoFar (answer : List (Option (Bool × ℕ)) → Bool) (laws : List (Option (Bool × ℕ))) : ℕ :=
  ((Finset.range laws.length).filter fun i => answer (laws.take (i + 1)) ≠ answer (laws.take i)).card

/-- **One "some day" removes every bound.**  For every agent and every number `m` there is a source of
"never" laws, satisfiable together with "some day the answer is yes", such that the agent, if it
settles on a view that satisfies all of it, has changed its first answer at least `m` times. -/
theorem no_bound_for_some_day (agent : Agent (Option (Bool × ℕ)) fun _ => Bool) (m : ℕ) :
    ∃ L : ℕ → Option (Bool × ℕ), (∃ x, SomeDay x ∧ ∀ i, Barred x (L i)) ∧
      ∀ v, Settles (run agent L) v → SomeDay v → (∀ i, Barred v (L i)) →
        (m : ℕ∞) ≤ price (run agent L) 0 := by
  classical
  let answer (laws : List (Option (Bool × ℕ))) : Bool := agent laws 0
  let L : ℕ → Option (Bool × ℕ) := sourceOf fun laws =>
    if changesSoFar answer laws < m then some (answer laws, laws.length + 1) else none
  have told (n : ℕ) : L n = if changesSoFar answer (history L n) < m
      then some (answer (history L n), n + 1) else none := by
    rw [history_sourceOf]
    change (if _ then some (_, (play _ n).length + 1) else none) = _
    rw [← history_sourceOf, length_history]
  -- the changes counted by the opponent are changes of the run
  have count (n : ℕ) : changesSoFar answer (history L n) =
      ((Finset.range n).filter fun i => run agent L (i + 1) 0 ≠ run agent L i 0).card := by
    rw [changesSoFar, length_history]
    congr 1
    refine Finset.filter_congr fun i member => ?_
    have less := Finset.mem_range.mp member
    rw [take_history (Nat.succ_le_of_lt less), take_history less.le]
    rfl
  by_cases enough : ∃ n, m ≤ changesSoFar answer (history L n)
  · -- the agent has changed often enough, and from then on the source is silent
    obtain ⟨n, many⟩ := enough
    have grows {i j : ℕ} (le : i ≤ j) :
        changesSoFar answer (history L i) ≤ changesSoFar answer (history L j) := by
      rw [count, count]
      exact Finset.card_le_card (Finset.filter_subset_filter _ (Finset.range_mono le))
    refine ⟨L, ⟨fun k => decide (k = n + 1), ⟨n + 1, by omega, by simp⟩, fun i => ?_⟩, fun v _ _ _ => ?_⟩
    · rw [told]
      split
      · next few =>
        have early : i < n := by
          by_contra late
          have := grows (show n ≤ i by omega)
          omega
        intro _ k _ le
        simp only [decide_eq_false_iff_not]
        omega
      · trivial
    · calc (m : ℕ∞) ≤ (changesSoFar answer (history L n) : ℕ∞) := by exact_mod_cast many
        _ = (((Finset.range n).filter fun i => run agent L (i + 1) 0 ≠ run agent L i 0 : Finset ℕ) :
              Set ℕ).encard := by rw [count, Set.encard_coe_eq_coe_finsetCard]
        _ ≤ price (run agent L) 0 := Set.encard_le_encard fun i member =>
              (Finset.mem_filter.mp member).2
  · -- the agent changes too seldom, so its first answer is final, and that answer is barred for ever
    push Not at enough
    have seldom : price (run agent L) 0 ≤ (m : ℕ) := encard_le_of_forall_range fun n => by
      have := (enough n).le
      rw [count] at this
      exact this
    obtain ⟨b, final⟩ := eventually_eq_of_price_ne_top (ne_top_of_le_ne_top (ENat.natCast_ne_top _) seldom)
    obtain ⟨start, constant⟩ := eventually_atTop.mp final
    have always (n : ℕ) : L n = some (run agent L n 0, n + 1) := by
      rw [told, ite_eq_left (enough n)]
      rfl
    refine ⟨L, ⟨fun k => if k = 0 then !b else decide (k = start + 1), ⟨start + 1, by omega, by simp⟩,
      fun i => ?_⟩, fun v settles someDay lawful => ?_⟩
    · rw [always]
      intro first k one le
      simp only [ite_true] at first
      have early : i < start := by
        by_contra late
        rw [constant i (by omega)] at first
        cases b <;> simp at first
      have : k ≠ 0 := by omega
      simp only [this, ite_false, decide_eq_false_iff_not]
      omega
    · exfalso
      obtain ⟨k, one, yes⟩ := someDay
      have first : v 0 = b := by
        obtain ⟨n, here, there⟩ := ((settles 0).and final).exists
        exact here.symm.trans there
      have barred := lawful (max start k)
      rw [always, constant _ (le_max_left _ _)] at barred
      have := barred first k one ((le_max_right start k).trans (Nat.le_succ _))
      rw [yes] at this
      exact absurd this (by decide)

end SomeDay

/-! ## "Again and again" -/

section Recurrence

/-- The additional law: if the first answer is yes, later answers are yes again and again; if it is no,
some later answer is yes. -/
def AgainAndAgain (x : ℕ → Bool) : Prop :=
  ∀ m, ∃ k, 1 ≤ k ∧ x k = true ∧ (x 0 = true → m ≤ k)

/-- It is a countable conjunction of laws that finitely many answers can confirm. -/
theorem againAndAgain_conjunct_finitelyConfirmable (m : ℕ) :
    FinitelyConfirmable (questionObservation (id : (ℕ → Bool) → ℕ → Bool))
      fun x => ∃ k, 1 ≤ k ∧ x k = true ∧ (x 0 = true → m ≤ k) := by
  rintro x ⟨k, one, yes, late⟩
  refine ⟨k + 1, fun y same => ?_⟩
  have agree := (questionObservation_eq_iff id (k + 1) y x).mp same
  exact ⟨k, one, (agree k (by omega)).trans yes, fun first => late ((agree 0 (by omega)).symm.trans first)⟩

/-- What the source tells at stage `n`.  With `true`: if the first answer is no, the answers up to
`n + 1` are no.  With `false`: if the first answer is yes, the answer `n + 1` is no. -/
def Told (x : ℕ → Bool) : ℕ × Bool → Prop
  | (n, true) => x 0 = false → ∀ k, 1 ≤ k → k ≤ n + 1 → x k = false
  | (n, false) => x 0 = true → x (n + 1) = false

theorem told_finitelyRefutable (law : ℕ × Bool) :
    FinitelyRefutable (questionObservation (id : (ℕ → Bool) → ℕ → Bool)) fun x => Told x law := by
  intro x violated
  obtain ⟨n, s⟩ := law
  refine ⟨n + 2, fun y same holds => violated ?_⟩
  have agree := (questionObservation_eq_iff id (n + 2) y x).mp same
  have zero : y 0 = x 0 := agree 0 (by omega)
  cases s with
  | true => exact fun first k one le => (agree k (by omega)).symm.trans (holds (zero.trans first) k one le)
  | false => exact fun first => (agree (n + 1) (by omega)).symm.trans (holds (zero.trans first))

/-- If the source says `true` again and again, the first answer has to be yes. -/
theorem first_of_often {S : ℕ → Bool} (often : ∀ m, ∃ n ≥ m, S n = true) {x : ℕ → Bool}
    (again : AgainAndAgain x) (lawful : ∀ n, Told x (n, S n)) : x 0 = true := by
  by_contra no
  rw [Bool.not_eq_true] at no
  obtain ⟨k, one, yes, _⟩ := again 0
  obtain ⟨n, late, told⟩ := often k
  have := lawful n
  rw [told] at this
  exact absurd ((this no k one (by omega)).symm.trans yes) (by decide)

/-- If the source says `true` only finitely often, the first answer has to be no. -/
theorem first_of_not_often {S : ℕ → Bool} {start : ℕ} (seldom : ∀ n ≥ start, S n = false) {x : ℕ → Bool}
    (again : AgainAndAgain x) (lawful : ∀ n, Told x (n, S n)) : x 0 = false := by
  by_contra yes
  rw [Bool.not_eq_false] at yes
  obtain ⟨k, one, here, late⟩ := again (start + 1)
  have later := late yes
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' one
  have := lawful n
  rw [seldom n (by omega)] at this
  exact absurd ((this yes).symm.trans here) (by decide)

/-- **With one law "again and again" no agent succeeds**, computable or not.  For every agent there is a
source of "never" laws, satisfiable together with that law, on which the agent does not settle on the
right answer to question 0, although the laws determine this answer.  The source tells the agent at
every stage the opposite of what it says. -/
theorem no_agent_for_recurrence (agent : Agent (ℕ × Bool) fun _ => Bool) :
    ∃ L : ℕ → ℕ × Bool, ∃ right : Bool,
      (∃ x, AgainAndAgain x ∧ ∀ i, Told x (L i)) ∧
      (∀ x, AgainAndAgain x → (∀ i, Told x (L i)) → x 0 = right) ∧
      ¬ ∀ᶠ n in atTop, run agent L n 0 = right := by
  let L : ℕ → ℕ × Bool := sourceOf fun laws => (laws.length, !agent laws 0)
  let S (n : ℕ) : Bool := !run agent L n 0
  have told (n : ℕ) : L n = (n, S n) := by
    change ((play _ n).length, !agent (play _ n) 0) = _
    rw [← history_sourceOf, length_history]
    rfl
  by_cases often : ∀ m, ∃ n ≥ m, S n = true
  · refine ⟨L, true, ⟨fun k => if k = 0 then true else S (k - 1), fun m => ?_, fun n => ?_⟩,
      fun x again lawful => first_of_often often again fun n => told n ▸ lawful n, fun settled => ?_⟩
    · obtain ⟨n, late, yes⟩ := often m
      exact ⟨n + 1, by omega, by simpa using yes, fun _ => by omega⟩
    · rw [told]
      cases said : S n with
      | true => exact fun first => absurd first (by simp)
      | false => exact fun _ => by simpa using said
    · obtain ⟨start, constant⟩ := eventually_atTop.mp settled
      obtain ⟨n, late, yes⟩ := often start
      simp [S, constant n late] at yes
  · push Not at often
    obtain ⟨start, seldom⟩ := often
    have quiet : ∀ n ≥ start, S n = false := fun n late => by simpa using seldom n late
    refine ⟨L, false, ⟨fun k => decide (k = start + 1), fun m => ?_, fun n => ?_⟩,
      fun x again lawful => first_of_not_often quiet again fun n => told n ▸ lawful n, fun settled => ?_⟩
    · exact ⟨start + 1, by omega, by simp, fun first => absurd first (by simp)⟩
    · rw [told]
      cases said : S n with
      | true =>
        intro _ k _ le
        have : n < start := by
          by_contra late
          rw [quiet n (by omega)] at said
          exact absurd said (by decide)
        simp only [decide_eq_false_iff_not]
        omega
      | false => exact fun first => absurd first (by simp)
    · obtain ⟨later, constant⟩ := eventually_atTop.mp settled
      have := quiet (max start later) (le_max_left _ _)
      simp [S, constant _ (le_max_right start later)] at this

end Recurrence

/-! ## Has it parts, and parts of parts?

Someone keeps trying to split a thing and is told after every attempt whether a new part was found. -/

section Parts

/-- **Whether a part will be found is settled with one change of mind**, although no finite number of failed
attempts shows that none will be: call the thing an atom until a part is found.  This is right about the thing
itself if whatever has parts is split by some attempt. -/
theorem exists_agent_for_parts : ∃ agent : List Bool → Bool, ∀ found : ℕ → Bool,
    (∀ᶠ n in atTop, (agent (history found n) = true ↔ ∃ k, found k = true)) ∧
      {n | agent (history found (n + 1)) ≠ agent (history found n)}.encard ≤ 1 := by
  refine ⟨fun told => told.any id, fun found => ?_⟩
  have heard (n : ℕ) : (history found n).any id = true ↔ ∃ k < n, found k = true := by
    simp [history, List.any_eq_true]
  refine ⟨?_, encard_le_one_iff.mpr fun a b first second => ?_⟩
  · by_cases some : ∃ k, found k = true
    · obtain ⟨k, yes⟩ := some
      filter_upwards [eventually_gt_atTop k] with n late
      exact iff_of_true ((heard n).mpr ⟨k, late, yes⟩) ⟨k, yes⟩
    · exact Eventually.of_forall fun n => iff_of_false (fun h => some (by
        obtain ⟨k, _, yes⟩ := (heard n).mp h
        exact ⟨k, yes⟩)) some
  · have changes {n : ℕ} (ne : (history found (n + 1)).any id ≠ (history found n).any id) :
        found n = true ∧ ∀ k < n, found k = false := by
      cases before : (history found n).any id with
      | true =>
        obtain ⟨k, less, yes⟩ := (heard n).mp before
        exact absurd ((heard (n + 1)).mpr ⟨k, by omega, yes⟩ |>.trans before.symm) ne
      | false =>
        have none : ∀ k < n, found k = false := fun k less => by
          by_contra yes
          exact absurd ((heard n).mpr ⟨k, less, by simpa using yes⟩) (by simp [before])
        refine ⟨?_, none⟩
        rw [before, ne_eq, Bool.not_eq_false, heard] at ne
        obtain ⟨k, less, yes⟩ := ne
        rcases Nat.lt_succ_iff_lt_or_eq.mp less with less | rfl
        · exact absurd yes (by simp [none k less])
        · exact yes
    obtain ⟨here, before⟩ := changes first
    obtain ⟨there, before'⟩ := changes second
    rcases lt_trichotomy a b with less | same | less
    · exact absurd here (by simp [before' a less])
    · exact same
    · exact absurd there (by simp [before b less])

/-- **Whether new parts are found for ever cannot be settled**, by any agent, computable or not: whenever
the agent says "for ever" the attempts begin to fail, and when it says "no" they succeed again. -/
theorem no_agent_for_parts_for_ever (agent : List Bool → Bool) : ∃ found : ℕ → Bool,
    ¬ ∀ᶠ n in atTop, (agent (history found n) = true ↔ ∀ m, ∃ k ≥ m, found k = true) := by
  let found : ℕ → Bool := sourceOf fun told => !agent told
  have opposite (n : ℕ) : found n = !agent (history found n) := by rw [history_sourceOf]; rfl
  refine ⟨found, fun right => ?_⟩
  obtain ⟨start, right⟩ := eventually_atTop.mp right
  by_cases often : ∀ m, ∃ k ≥ m, found k = true
  · obtain ⟨k, late, yes⟩ := often start
    rw [opposite, (right k late).mpr often] at yes
    exact absurd yes (by decide)
  · have silent (n : ℕ) (late : n ≥ start) : found n = true := by
      rw [opposite, Bool.not_eq_true', ← Bool.not_eq_true]
      exact fun yes => often ((right n late).mp yes)
    exact often fun m => ⟨max m start, le_max_left _ _, silent _ (le_max_right _ _)⟩

/-! ### What the reports say about the thing itself

A report is about an attempt.  It says something about the thing under two conditions: what is reported as a part
is one, and what can be split is split some day. -/

/-- Someone splits a thing again and again.  `part n` is the smallest part known at stage `n`. -/
structure Splitting (W : Type*) [PartialOrder W] [OrderBot W] where
  part : ℕ → W
  nonzero : ∀ n, part n ≠ ⊥
  /-- What is found is a part of what was known. -/
  descends : ∀ n, part (n + 1) ≤ part n

namespace Splitting

variable {W : Type*} [PartialOrder W] [OrderBot W] (s : Splitting W)

open Classical in
/-- The report of stage `n`: a smaller part was found. -/
noncomputable def found (n : ℕ) : Bool := decide (s.part (n + 1) ≠ s.part n)

theorem found_iff {n : ℕ} : s.found n = true ↔ s.part (n + 1) ≠ s.part n := by simp [found]

/-- The instrument is complete: what is no atom is split some day. -/
def Complete : Prop := ∀ n, ¬ IsAtom (s.part n) → ∃ k ≥ n, s.found k = true

theorem part_antitone : Antitone s.part := antitone_nat_of_succ_le s.descends

theorem part_eq_of_isAtom {n k : ℕ} (atom : IsAtom (s.part n)) (le : n ≤ k) : s.part k = s.part n :=
  (atom.le_iff.mp (s.part_antitone le)).resolve_left (s.nonzero k)

variable {s}

/-- **With a complete instrument the thing is an atom exactly when no attempt ever succeeds.** -/
theorem isAtom_iff (complete : s.Complete) : IsAtom (s.part 0) ↔ ¬ ∃ k, s.found k = true := by
  constructor
  · rintro atom ⟨k, success⟩
    exact s.found_iff.mp success
      ((s.part_eq_of_isAtom atom (k + 1).zero_le).trans (s.part_eq_of_isAtom atom k.zero_le).symm)
  · intro never
    by_contra composite
    obtain ⟨k, _, success⟩ := complete 0 composite
    exact never ⟨k, success⟩

/-- **With a complete instrument the splitting ends at an atom exactly when it does not succeed for ever.** -/
theorem reaches_atom_iff (complete : s.Complete) :
    (∃ n, IsAtom (s.part n)) ↔ ¬ ∀ m, ∃ k ≥ m, s.found k = true := by
  constructor
  · rintro ⟨n, atom⟩ again
    obtain ⟨k, late, success⟩ := again n
    exact s.found_iff.mp success
      ((s.part_eq_of_isAtom atom (late.trans k.le_succ)).trans (s.part_eq_of_isAtom atom late).symm)
  · intro ends
    push Not at ends
    obtain ⟨m, quiet⟩ := ends
    refine ⟨m, ?_⟩
    by_contra composite
    obtain ⟨k, late, success⟩ := complete m composite
    exact quiet k late success

/-- Success for ever gives parts within parts without end. -/
theorem exists_strictAnti (again : ∀ m, ∃ k ≥ m, s.found k = true) :
    ∃ chain : ℕ → W, StrictAnti chain ∧ ∀ n, chain n ≠ ⊥ := by
  obtain ⟨stage, increasing, success⟩ := Filter.extraction_of_frequently_atTop
    (Filter.frequently_atTop.mpr again)
  refine ⟨fun n => s.part (stage n), strictAnti_nat_of_succ_lt fun n => ?_, fun n => s.nonzero _⟩
  exact (s.part_antitone (increasing n.lt_succ_self)).trans_lt
    (lt_of_le_of_ne (s.descends _) (s.found_iff.mp (success n)))

end Splitting

/-- Every sequence of reports comes from some thing and a complete instrument. -/
theorem exists_splitting (x : ℕ → Bool) : ∃ (W : Type) (_ : PartialOrder W) (_ : OrderBot W) (s : Splitting W),
    s.Complete ∧ ∀ n, s.found n = x n := by
  classical
  -- a part is named by the number of successes before; more successes, smaller part
  let successes (n : ℕ) : ℕ := Nat.count (fun i => x i = true) n
  let Name : Type := (range successes)ᵒᵈ
  let name (n : ℕ) : WithBot Name := ((OrderDual.toDual ⟨successes n, n, rfl⟩ : Name) : WithBot Name)
  have same {n k : ℕ} : name n = name k ↔ successes n = successes k := by
    simp only [name, WithBot.coe_inj, EmbeddingLike.apply_eq_iff_eq]
    exact Subtype.ext_iff
  have next (n : ℕ) : successes (n + 1) = successes n + if x n = true then 1 else 0 := Nat.count_succ _ n
  let s : Splitting (WithBot Name) :=
    { part := name
      nonzero := fun n => WithBot.coe_ne_bot
      descends := fun n => WithBot.coe_le_coe.mpr (OrderDual.toDual_le_toDual.mpr
        (show successes n ≤ successes (n + 1) by rw [next]; exact Nat.le_add_right _ _)) }
  have reports (n : ℕ) : s.found n = x n := by
    have : name (n + 1) ≠ name n ↔ x n = true := by
      rw [Ne, same, next]
      cases x n <;> simp
    exact Bool.eq_iff_iff.mpr (s.found_iff.trans this)
  refine ⟨WithBot Name, inferInstance, inferInstance, s, fun n composite => ?_, reports⟩
  by_contra none
  push Not at none
  -- if no success follows, nothing lies below this part
  have rest (k : ℕ) (late : n ≤ k) : successes k = successes n := by
    induction k, late using Nat.le_induction with
    | base => rfl
    | succ k late ih =>
      rw [next, ih]
      simpa [reports] using none k late
  refine composite ⟨WithBot.coe_ne_bot, fun y below => ?_⟩
  induction y using WithBot.recBotCoe with
  | bot => rfl
  | coe y =>
    obtain ⟨_, k, rfl⟩ := y
    have lower : (OrderDual.toDual ⟨successes k, k, rfl⟩ : Name) < OrderDual.toDual ⟨successes n, n, rfl⟩ :=
      WithBot.coe_lt_coe.mp below
    have less : successes n < successes k := lower
    rcases le_total n k with le | le
    · exact absurd less (rest k le).not_gt
    · exact absurd less (Nat.count_monotone _ le).not_gt

/-- **Nobody can be sure to find out whether matter has smallest parts**, computable or not, even with a complete
instrument: for every agent there is a thing on which it is not right in the end about whether the splitting
reaches an atom. -/
theorem no_agent_for_smallest_parts (agent : List Bool → Bool) :
    ∃ (W : Type) (_ : PartialOrder W) (_ : OrderBot W) (s : Splitting W), s.Complete ∧
      ¬ ∀ᶠ n in atTop, (agent (history s.found n) = true ↔ ∃ k, IsAtom (s.part k)) := by
  obtain ⟨x, wrong⟩ := no_agent_for_parts_for_ever fun told => !agent told
  obtain ⟨W, _, _, s, complete, reports⟩ := exists_splitting x
  have same : s.found = x := funext reports
  refine ⟨W, inferInstance, inferInstance, s, complete, fun right => wrong ?_⟩
  filter_upwards [right] with n right
  rw [Splitting.reaches_atom_iff complete, same] at right
  rw [Bool.not_eq_true', ← Bool.not_eq_true, right, not_not]

/-- Without a complete instrument not even an atom can be told from a thing with parts: the reports can be the
same for ever. -/
theorem exists_same_reports : ∃ (atom : Splitting (Fin 2)) (composite : Splitting (Fin 3)),
    IsAtom (atom.part 0) ∧ ¬ IsAtom (composite.part 0) ∧ atom.found = composite.found := by
  refine ⟨⟨fun _ => 1, fun _ => by decide, fun _ => le_rfl⟩, ⟨fun _ => 2, fun _ => by decide, fun _ => le_rfl⟩,
    ?_, ?_, ?_⟩
  · exact ⟨by decide, by decide⟩
  · exact fun atom => absurd (atom.2 1 (by decide)) (by decide)
  · funext n
    simp [Splitting.found]

end Parts

/-! ## Infinitely many possible answers -/

section InfiniteAnswers

/-- "Never" laws about natural-number answers.  Read the first answer as "again and again" if it is not
zero; then answer `k + 1` names a stage from `k` on at which the source said `true`.  If the first answer
is zero, answer `1` names a stage after which the source never says `true`. -/
def Named (x : ℕ → ℕ) : ℕ × Bool → Prop
  | (n, true) => (x 0 ≠ 0 → ∀ k, k ≤ x (k + 1)) ∧ (x 0 = 0 → n < x 1)
  | (n, false) => (x 0 ≠ 0 → ∀ k, k ≤ x (k + 1)) ∧ (x 0 ≠ 0 → ∀ k, x (k + 1) ≠ n)

theorem named_finitelyRefutable (law : ℕ × Bool) :
    FinitelyRefutable (questionObservation (id : (ℕ → ℕ) → ℕ → ℕ)) fun x => Named x law := by
  intro x violated
  obtain ⟨n, s⟩ := law
  have order (h : ¬ (x 0 ≠ 0 → ∀ k, k ≤ x (k + 1))) : ∃ stage, ∀ y : ℕ → ℕ,
      (∀ q < stage, y q = x q) → ¬ (y 0 ≠ 0 → ∀ k, k ≤ y (k + 1)) := by
    push Not at h
    obtain ⟨first, k, small⟩ := h
    refine ⟨k + 2, fun y agree holds => ?_⟩
    have := holds (by rw [agree 0 (by omega)]; exact first) k
    rw [agree (k + 1) (by omega)] at this
    omega
  cases s with
  | true =>
    rcases not_and_or.mp violated with h | h
    · obtain ⟨stage, bad⟩ := order h
      exact ⟨stage, fun y same holds => bad y ((questionObservation_eq_iff id stage y x).mp same) holds.1⟩
    · push Not at h
      refine ⟨2, fun y same holds => ?_⟩
      have agree := (questionObservation_eq_iff id 2 y x).mp same
      have zero : y 0 = x 0 := agree 0 (by omega)
      have one : y 1 = x 1 := agree 1 (by omega)
      have := holds.2 (zero.trans h.1)
      rw [one] at this
      omega
  | false =>
    rcases not_and_or.mp violated with h | h
    · obtain ⟨stage, bad⟩ := order h
      exact ⟨stage, fun y same holds => bad y ((questionObservation_eq_iff id stage y x).mp same) holds.1⟩
    · push Not at h
      obtain ⟨first, k, same_stage⟩ := h
      refine ⟨k + 2, fun y same holds => ?_⟩
      have agree := (questionObservation_eq_iff id (k + 2) y x).mp same
      have zero : y 0 = x 0 := agree 0 (by omega)
      have at_k : y (k + 1) = x (k + 1) := agree (k + 1) (by omega)
      exact holds.2 (by rw [zero]; exact first) k (at_k.trans same_stage)

/-- **With infinitely many possible answers no agent succeeds**, although every law can be refuted by
finitely many answers.  So the hypothesis of `exists_agent_coherent` that every question has finitely
many possible answers cannot be dropped. -/
theorem no_agent_for_infinite_answers (agent : Agent (ℕ × Bool) fun _ => ℕ) :
    ∃ L : ℕ → ℕ × Bool, Satisfiable Named L ∧
      ¬ ∃ v, Settles (run agent L) v ∧ Coherent Named id L v := by
  let L : ℕ → ℕ × Bool := sourceOf fun laws => (laws.length, decide (agent laws 0 = 0))
  let S (n : ℕ) : Bool := decide (run agent L n 0 = 0)
  have told (n : ℕ) : L n = (n, S n) := by
    change ((play _ n).length, decide (agent (play _ n) 0 = 0)) = _
    rw [← history_sourceOf, length_history]
    rfl
  refine ⟨L, ?_, ?_⟩
  · by_cases often : ∀ m, ∃ n ≥ m, S n = true
    · choose stage late yes using often
      refine ⟨fun k => if k = 0 then 1 else stage (k - 1), fun n => ?_⟩
      rw [told]
      cases said : S n with
      | true => exact ⟨fun _ k => by simpa using late k, fun first => absurd first (by simp)⟩
      | false =>
        refine ⟨fun _ k => by simpa using late k, fun _ k same => ?_⟩
        simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ite_false, Nat.add_sub_cancel] at same
        have := yes k
        rw [same, said] at this
        exact absurd this (by decide)
    · push Not at often
      obtain ⟨start, seldom⟩ := often
      refine ⟨fun k => if k = 0 then 0 else start, fun n => ?_⟩
      rw [told]
      cases said : S n with
      | true =>
        refine ⟨fun first => absurd rfl first, fun _ => ?_⟩
        by_contra late
        exact seldom n (by simpa using late) said
      | false => exact ⟨fun first => absurd rfl first, fun first => absurd rfl first⟩
  · rintro ⟨v, settles, x, lawful, rfl⟩
    obtain ⟨start, constant⟩ := eventually_atTop.mp (settles 0)
    change ∀ n ≥ start, run agent L n 0 = x 0 at constant
    by_cases zero : x 0 = 0
    · -- the agent says "no more", so the source goes on saying `true`
      have := lawful (max start (x 1))
      rw [told, show S (max start (x 1)) = true by simp [S, constant _ (le_max_left _ _), zero]] at this
      have := this.2 zero
      have := le_max_right start (x 1)
      omega
    · -- the agent says "again and again", so the source has stopped
      have order : start ≤ x (start + 1) := by
        have := lawful 0
        rw [told] at this
        cases said : S 0 <;> rw [said] at this <;> exact this.1 zero start
      have := lawful (x (start + 1))
      rw [told, show S (x (start + 1)) = false by simp [S, constant _ order, zero]] at this
      exact this.2 zero start rfl

end InfiniteAnswers

end Mettapedia.Logic.WorldModel.DefiniteViews
