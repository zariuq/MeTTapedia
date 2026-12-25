module

public import Mettapedia.GSLT.Logic.TaskRelativeMemory
public import Mettapedia.GSLT.Scope.UpdateSquares
public import Mettapedia.PLN.WorldModel.EvidenceContracts
public import Mathlib.Dynamics.PeriodicPts.Lemmas

/-!
# What an abstraction of a ledger must remember to be compatible with revision

A ledger is a finite set of identified observations (a causal history), and
revising merges ledgers.  Which abstractions of a ledger have kernels that are
congruences for revision depends on the class of revisions.

* **Fresh evidence needs only counts.**  On ledgers disjoint from an update,
  the counts after revising factor through the counts before
  (`fresh_revision_factors`): additive revision is exact on distinct
  evidential bases.
* **Revision by every single observation needs the whole ledger.**  An
  abstraction that determines the number of recorded observations and is
  compatible with inserting each identity is injective
  (`injective_of_supports_insert`).  So no abstraction coarser than the ledger
  itself both answers counts and is compatible with every revision.
* **The ledger itself is compatible with every revision**
  (`ledger_supports_union`).
* **With retraction a ledger is reduced to its verdict or kept entirely.**  When
  observations are delivered and retracted by identity and only the verdict "at
  least half of the observations are positive" is asked for, two ledgers are
  interchangeable for the next `k` events exactly when they are equal, or have
  the same verdict and both a margin of at least `k`
  (`mooreEquivalent_atLeastHalf_iff`).
* **Counting grants needs unboundedly many states**: a finite memory in which
  withdrawing undoes granting, and which tells whether anything has been
  granted, refuses some grant (`exists_refused_grant`).
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.PLN.WorldModel.LedgerRevisionMemory

open Mettapedia.GSLT.Scope
open Mettapedia.GSLT.TaskRelativeMemory
open Mettapedia.PLN.WorldModel.EvidenceSpaces
open Mettapedia.PLN.WorldModel.EvidenceContracts

universe u v w

section Fresh

variable {Id : Type u} {W : Type v} [DecidableEq Id] (world : Id → W) (φ : W → Bool)

/-- **Revision by fresh evidence factors through the counts**: on ledgers
disjoint from the update, the evidence after revising is the evidence before
plus the evidence of the update. -/
theorem fresh_revision_factors (update : Finset Id) :
    SquareCloses (fun ledger : {ledger : Finset Id // Disjoint ledger update} =>
        ledgerEvidence world φ ledger.1)
      (ledgerEvidence world φ) (fun ledger => ledger.1 ∪ update) :=
  ⟨fun counts => counts + ledgerEvidence world φ update, fun ledger =>
    (ledgerEvidence_union_of_disjoint world φ ledger.2).symm⟩

end Fresh

section Memory

variable {Id : Type u} [DecidableEq Id]

/-- **The ledger itself is compatible with every revision.** -/
theorem ledger_supports_union (update : Finset Id) :
    Supports (id : Finset Id → Finset Id) (· ∪ update) :=
  ⟨(· ∪ update), fun _ => rfl⟩

/-- **Revision by every single new observation needs the whole ledger**: an abstraction
that determines the number of recorded observations and is compatible with inserting
each identity is injective. -/
theorem injective_of_supports_insert {Y : Type w} (view : Finset Id → Y)
    (counts : ∀ ⦃first second : Finset Id⦄, view first = view second →
      first.card = second.card)
    (supports : ∀ i : Id, Supports view (insert i)) :
    Function.Injective view := by
  intro first second same
  have base := counts same
  ext i
  have cards := counts ((supports i).constant same)
  by_cases hfirst : i ∈ first <;> by_cases hsecond : i ∈ second
  · exact iff_of_true hfirst hsecond
  · rw [Finset.card_insert_of_mem hfirst, Finset.card_insert_of_notMem hsecond] at cards
    exfalso
    omega
  · rw [Finset.card_insert_of_notMem hfirst, Finset.card_insert_of_mem hsecond] at cards
    exfalso
    omega
  · exact iff_of_false hfirst hsecond

end Memory

section Retraction

/-- An event for a ledger: an identified observation is delivered or retracted. -/
inductive LedgerEvent (Id : Type u) where
  | deliver (i : Id)
  | retract (i : Id)

/-- The ledger after an event. -/
def afterEvent {Id : Type u} [DecidableEq Id] (ledger : Finset Id) : LedgerEvent Id → Finset Id
  | .deliver i => insert i ledger
  | .retract i => ledger.erase i

variable {Id : Type u} {W : Type v} (world : Id → W) (φ : W → Bool)

/-- The verdict: at least half of the observations are positive, that is, there is at least as much
positive as negative evidence. -/
def atLeastHalf (_ : Unit) (ledger : Finset Id) : Prop :=
  (ledgerEvidence world φ ledger).neg ≤ (ledgerEvidence world φ ledger).pos

instance (query : Unit) (ledger : Finset Id) : Decidable (atLeastHalf world φ query ledger) :=
  Nat.decLe _ _

/-- The margin of a ledger: the number of events that its verdict absorbs
(`atLeastHalf_constant_iff`). -/
def margin (ledger : Finset Id) : ℕ :=
  if (ledgerEvidence world φ ledger).neg ≤ (ledgerEvidence world φ ledger).pos then
    (ledgerEvidence world φ ledger).pos - (ledgerEvidence world φ ledger).neg
  else (ledgerEvidence world φ ledger).neg - (ledgerEvidence world φ ledger).pos - 1

/-- The difference of positive and negative evidence. -/
def ledgerBalance (ledger : Finset Id) : ℤ :=
  (ledgerEvidence world φ ledger).pos - (ledgerEvidence world φ ledger).neg

variable {world φ}

theorem atLeastHalf_iff_ledgerBalance {ledger : Finset Id} :
    atLeastHalf world φ () ledger ↔ 0 ≤ ledgerBalance world φ ledger := by
  rw [atLeastHalf, ledgerBalance]
  omega

theorem le_margin_iff {ledger : Finset Id} {horizon : ℕ} :
    horizon ≤ margin world φ ledger ↔
      (horizon : ℤ) ≤ ledgerBalance world φ ledger ∨
        ledgerBalance world φ ledger < -(horizon : ℤ) := by
  rw [margin, ledgerBalance]
  split <;> omega

/-- The balance is the sum of the signs of the observations. -/
theorem ledgerBalance_eq_sum (ledger : Finset Id) :
    ledgerBalance world φ ledger = ∑ i ∈ ledger, if φ (world i) then (1 : ℤ) else -1 := by
  classical
  induction ledger using Finset.induction_on with
  | empty => simp [ledgerBalance, ledgerEvidence]
  | insert i ledger fresh ih =>
    rw [Finset.sum_insert fresh, ← ih, ledgerBalance, ledgerBalance, ledgerEvidence, ledgerEvidence,
      Finset.sum_insert fresh, Evidence.add_pos, Evidence.add_neg, sampleEvidence]
    cases φ (world i) <;> simp [Evidence.positive, Evidence.negative] <;> ring

variable [DecidableEq Id]

theorem ledgerBalance_insert {ledger : Finset Id} {i : Id} (fresh : i ∉ ledger) :
    ledgerBalance world φ (insert i ledger) =
      ledgerBalance world φ ledger + if φ (world i) then 1 else -1 := by
  rw [ledgerBalance_eq_sum, Finset.sum_insert fresh, ledgerBalance_eq_sum, add_comm]

theorem ledgerBalance_erase {ledger : Finset Id} {i : Id} (mem : i ∈ ledger) :
    ledgerBalance world φ (ledger.erase i) =
      ledgerBalance world φ ledger - if φ (world i) then 1 else -1 := by
  rw [ledgerBalance_eq_sum, ledgerBalance_eq_sum, Finset.sum_erase_eq_sub mem]

/-- An event changes the balance by at most one. -/
theorem abs_ledgerBalance_afterEvent_sub_le (ledger : Finset Id) (event : LedgerEvent Id) :
    |ledgerBalance world φ (afterEvent ledger event) - ledgerBalance world φ ledger| ≤ 1 := by
  cases event with
  | deliver i =>
    by_cases mem : i ∈ ledger
    · simp [afterEvent, mem]
    · rw [afterEvent, ledgerBalance_insert mem, add_sub_cancel_left]
      split <;> simp
  | retract i =>
    by_cases mem : i ∈ ledger
    · rw [afterEvent, ledgerBalance_erase mem, sub_sub_cancel_left]
      split <;> simp
    · simp [afterEvent, mem]

/-- A word of events changes the balance by at most its length. -/
theorem abs_ledgerBalance_foldl_sub_le (events : List (LedgerEvent Id)) (ledger : Finset Id) :
    |ledgerBalance world φ (events.foldl afterEvent ledger) - ledgerBalance world φ ledger| ≤
      events.length := by
  induction events generalizing ledger with
  | nil => simp
  | cons event events ih =>
    have first := abs_ledgerBalance_afterEvent_sub_le (world := world) (φ := φ) ledger event
    have rest := ih (afterEvent ledger event)
    rw [List.foldl_cons, List.length_cons, Nat.cast_add_one]
    rw [abs_le] at first rest ⊢
    omega

/-- **The verdict alone answers every word of at most `horizon` events** when the margin is at least
`horizon`: no such word changes it. -/
theorem atLeastHalf_foldl_iff {ledger : Finset Id} {horizon : ℕ}
    (absorbs : horizon ≤ margin world φ ledger) {events : List (LedgerEvent Id)}
    (short : events.length ≤ horizon) :
    atLeastHalf world φ () (events.foldl afterEvent ledger) ↔ atLeastHalf world φ () ledger := by
  have change := abs_le.mp
    (abs_ledgerBalance_foldl_sub_le (world := world) (φ := φ) events ledger)
  rw [le_margin_iff] at absorbs
  rw [atLeastHalf_iff_ledgerBalance, atLeastHalf_iff_ledgerBalance]
  omega

/-- For two different ledgers some event changes exactly one of the two balances, in a prescribed
direction: an observation that only one of them contains is delivered or retracted. -/
theorem exists_event_one_sided {first second : Finset Id} (different : first ≠ second) {unit : ℤ}
    (isUnit : unit = 1 ∨ unit = -1) :
    ∃ event, (ledgerBalance world φ (afterEvent first event) =
          ledgerBalance world φ first + unit ∧
        ledgerBalance world φ (afterEvent second event) = ledgerBalance world φ second) ∨
      (ledgerBalance world φ (afterEvent first event) = ledgerBalance world φ first ∧
        ledgerBalance world φ (afterEvent second event) =
          ledgerBalance world φ second + unit) := by
  obtain ⟨i, hi⟩ := not_forall.mp (mt Finset.ext different)
  have sign : (if φ (world i) then (1 : ℤ) else -1) = unit ∨
      (if φ (world i) then (1 : ℤ) else -1) = -unit := by
    rcases isUnit with rfl | rfl <;> split <;> simp
  by_cases hfirst : i ∈ first
  · have hsecond : i ∉ second := fun mem => hi (iff_of_true hfirst mem)
    rcases sign with sign | sign
    · refine ⟨.deliver i, Or.inr ?_⟩
      rw [afterEvent, afterEvent, Finset.insert_eq_of_mem hfirst, ledgerBalance_insert hsecond,
        sign]
      exact ⟨rfl, rfl⟩
    · refine ⟨.retract i, Or.inl ?_⟩
      rw [afterEvent, afterEvent, Finset.erase_eq_of_notMem hsecond, ledgerBalance_erase hfirst,
        sign, sub_neg_eq_add]
      exact ⟨rfl, rfl⟩
  · have hsecond : i ∈ second := not_not.mp fun mem => hi (iff_of_false hfirst mem)
    rcases sign with sign | sign
    · refine ⟨.deliver i, Or.inl ?_⟩
      rw [afterEvent, afterEvent, Finset.insert_eq_of_mem hsecond, ledgerBalance_insert hfirst,
        sign]
      exact ⟨rfl, rfl⟩
    · refine ⟨.retract i, Or.inr ?_⟩
      rw [afterEvent, afterEvent, Finset.erase_eq_of_notMem hfirst, ledgerBalance_erase hsecond,
        sign, sub_neg_eq_add]
      exact ⟨rfl, rfl⟩

/-- Some event lowers a nonnegative balance: a positive observation is retracted, or the ledger is
empty and a negative one is delivered. -/
theorem exists_event_decreasing (negative : ∃ i, φ (world i) = false) {ledger : Finset Id}
    (accepted : 0 ≤ ledgerBalance world φ ledger) :
    ∃ event,
      ledgerBalance world φ (afterEvent ledger event) = ledgerBalance world φ ledger - 1 := by
  by_cases positive : ∃ i ∈ ledger, φ (world i) = true
  · obtain ⟨i, mem, hi⟩ := positive
    exact ⟨.retract i, by rw [afterEvent, ledgerBalance_erase mem, ite_eq_left hi]⟩
  · have all : ∀ i ∈ ledger, (if φ (world i) then (1 : ℤ) else -1) = -1 := fun i mem =>
      ite_eq_right fun hi => positive ⟨i, mem, hi⟩
    rw [ledgerBalance_eq_sum, Finset.sum_congr rfl all, Finset.sum_const] at accepted
    have empty : ledger = ∅ := by
      rw [← Finset.card_eq_zero]
      simpa using accepted
    obtain ⟨i, hi⟩ := negative
    refine ⟨.deliver i, ?_⟩
    rw [empty, afterEvent, ledgerBalance_insert (Finset.notMem_empty i), hi]
    rfl

/-- Some event raises a negative balance: a negative observation is retracted. -/
theorem exists_event_increasing {ledger : Finset Id}
    (rejected : ledgerBalance world φ ledger < 0) :
    ∃ event,
      ledgerBalance world φ (afterEvent ledger event) = ledgerBalance world φ ledger + 1 := by
  by_cases negative : ∃ i ∈ ledger, φ (world i) = false
  · obtain ⟨i, mem, hi⟩ := negative
    refine ⟨.retract i, ?_⟩
    rw [afterEvent, ledgerBalance_erase mem, hi]
    simp
  · have all : ∀ i ∈ ledger, 0 ≤ (if φ (world i) then (1 : ℤ) else -1) := by
      intro i mem
      rw [ite_eq_left (Bool.of_not_eq_false fun hi => negative ⟨i, mem, hi⟩)]
      exact zero_le_one
    rw [ledgerBalance_eq_sum] at rejected
    exact absurd (Finset.sum_nonneg all) (not_le.mpr rejected)

/-- Two different ledgers with the same verdicts after all words of at most `horizon` events have a
margin of at least `horizon`. In each step the balance nearer to the threshold moves towards it,
and the two balances are different afterwards. -/
theorem le_margin_of_mooreEquivalent (negative : ∃ i, φ (world i) = false) {horizon : ℕ}
    {first second : Finset Id} (different : first ≠ second)
    (same : MooreEquivalent afterEvent (atLeastHalf world φ) horizon first second) :
    horizon ≤ margin world φ first ∧ horizon ≤ margin world φ second := by
  induction horizon generalizing first second with
  | zero => exact ⟨Nat.zero_le _, Nat.zero_le _⟩
  | succ horizon ih =>
    obtain ⟨now, later⟩ := (mooreEquivalent_succ _ _).mp same
    have now := iff_of_eq (now ())
    have next : ∀ event,
        ledgerBalance world φ (afterEvent first event) ≠
          ledgerBalance world φ (afterEvent second event) →
        (0 ≤ ledgerBalance world φ (afterEvent first event) ↔
          0 ≤ ledgerBalance world φ (afterEvent second event)) ∧
        horizon ≤ margin world φ (afterEvent first event) ∧
          horizon ≤ margin world φ (afterEvent second event) := by
      intro event apart
      refine ⟨?_, ih (fun equal => apart (congrArg _ equal)) (later event)⟩
      rw [← atLeastHalf_iff_ledgerBalance, ← atLeastHalf_iff_ledgerBalance]
      exact iff_of_eq (later event [] (Nat.zero_le _) ())
    simp only [atLeastHalf_iff_ledgerBalance, le_margin_iff] at now next ⊢
    have bounds := fun event => abs_le.mp
      (abs_ledgerBalance_afterEvent_sub_le (world := world) (φ := φ) first event)
    have bounds' := fun event => abs_le.mp
      (abs_ledgerBalance_afterEvent_sub_le (world := world) (φ := φ) second event)
    push_cast
    by_cases accepted : 0 ≤ ledgerBalance world φ first
    · rcases lt_trichotomy (ledgerBalance world φ first) (ledgerBalance world φ second)
        with lt | equal | lt
      · obtain ⟨event, moved⟩ := exists_event_decreasing negative accepted
        have := bounds' event
        have := next event (by omega)
        omega
      · obtain ⟨event, moved⟩ := exists_event_one_sided (world := world) (φ := φ) different
          (Or.inr rfl)
        have := next event (by omega)
        omega
      · obtain ⟨event, moved⟩ := exists_event_decreasing negative (now.mp accepted)
        have := bounds event
        have := next event (by omega)
        omega
    · have rejected := mt now.mpr accepted
      rcases lt_trichotomy (ledgerBalance world φ first) (ledgerBalance world φ second)
        with lt | equal | lt
      · obtain ⟨event, moved⟩ := exists_event_increasing (not_le.mp rejected)
        have := bounds event
        have := next event (by omega)
        omega
      · obtain ⟨event, moved⟩ := exists_event_one_sided (world := world) (φ := φ) different
          (Or.inl rfl)
        have := next event (by omega)
        omega
      · obtain ⟨event, moved⟩ := exists_event_increasing (not_le.mp accepted)
        have := bounds' event
        have := next event (by omega)
        omega

/-- **A ledger is reduced to its verdict or kept entirely.** Observations are delivered and
retracted by identity, and some identity carries a negative observation. Two ledgers give the same
verdicts after every word of at most `horizon` events exactly when they are equal, or when both
margins are at least `horizon` and the verdicts are the same. A supply of fresh identities is not
needed: the recorded observations can be retracted.

The threshold one half is essential, because every event then changes the balance by at most one;
for one third the statement fails (`Controls.atLeastThird_equivalent_not_constant`). -/
theorem mooreEquivalent_atLeastHalf_iff (negative : ∃ i, φ (world i) = false) {horizon : ℕ}
    {first second : Finset Id} :
    MooreEquivalent afterEvent (atLeastHalf world φ) horizon first second ↔
      first = second ∨ (horizon ≤ margin world φ first ∧ horizon ≤ margin world φ second ∧
        (atLeastHalf world φ () first ↔ atLeastHalf world φ () second)) := by
  constructor
  · intro same
    by_cases equal : first = second
    · exact Or.inl equal
    · obtain ⟨large, large'⟩ := le_margin_of_mooreEquivalent negative equal same
      exact Or.inr ⟨large, large', iff_of_eq (same [] (Nat.zero_le _) ())⟩
  · rintro (rfl | ⟨large, large', same⟩)
    · exact fun _ _ _ => rfl
    · exact (mooreEquivalent_iff_of_constant _ _
        (fun _ short _ => propext (atLeastHalf_foldl_iff large short))
        (fun _ short _ => propext (atLeastHalf_foldl_iff large' short))).mpr fun _ => propext same

/-- **Without a bound on the number of events the whole ledger is needed**: only equal ledgers have
the same verdicts after all words of events. -/
theorem profile_atLeastHalf_eq_iff (negative : ∃ i, φ (world i) = false)
    {first second : Finset Id} :
    profile afterEvent (atLeastHalf world φ) first =
        profile afterEvent (atLeastHalf world φ) second ↔ first = second := by
  rw [← forall_mooreEquivalent_iff]
  refine ⟨fun same => ?_, fun same _ => same ▸ fun _ _ _ => rfl⟩
  have beyond := (mooreEquivalent_atLeastHalf_iff negative).mp (same (margin world φ first + 1))
  exact beyond.resolve_right fun large => Nat.not_succ_le_self _ large.1

/-- **The margin is exact**: no word of at most `horizon` events changes the verdict exactly when
the margin is at least `horizon`. -/
theorem atLeastHalf_constant_iff (negative : ∃ i, φ (world i) = false) {horizon : ℕ}
    {ledger : Finset Id} :
    (∀ events : List (LedgerEvent Id), events.length ≤ horizon →
      (atLeastHalf world φ () (events.foldl afterEvent ledger) ↔
        atLeastHalf world φ () ledger)) ↔
      horizon ≤ margin world φ ledger := by
  refine ⟨fun constant => ?_, fun absorbs events short => atLeastHalf_foldl_iff absorbs short⟩
  induction horizon generalizing ledger with
  | zero => exact Nat.zero_le _
  | succ horizon ih =>
    have next : ∀ event, (atLeastHalf world φ () (afterEvent ledger event) ↔
        atLeastHalf world φ () ledger) ∧ horizon ≤ margin world φ (afterEvent ledger event) :=
      fun event => ⟨constant [event] (Nat.succ_le_succ (Nat.zero_le _)), ih fun events short =>
        (constant (event :: events) (Nat.succ_le_succ short)).trans
          (constant [event] (Nat.succ_le_succ (Nat.zero_le _))).symm⟩
    simp only [atLeastHalf_iff_ledgerBalance, le_margin_iff] at next ⊢
    push_cast
    by_cases accepted : 0 ≤ ledgerBalance world φ ledger
    · obtain ⟨event, moved⟩ := exists_event_decreasing negative accepted
      have := next event
      omega
    · obtain ⟨event, moved⟩ := exists_event_increasing (not_le.mp accepted)
      have := next event
      omega

/-- A negative identity is needed: when all identities carry positive observations the verdict never
changes, and all ledgers are equivalent for every horizon. -/
theorem mooreEquivalent_atLeastHalf_of_all_positive (positive : ∀ i, φ (world i) = true)
    (horizon : ℕ) (first second : Finset Id) :
    MooreEquivalent afterEvent (atLeastHalf world φ) horizon first second := by
  have accepted : ∀ ledger : Finset Id, atLeastHalf world φ () ledger := by
    intro ledger
    rw [atLeastHalf_iff_ledgerBalance, ledgerBalance_eq_sum]
    exact Finset.sum_nonneg fun i _ => by simp [positive i]
  exact fun _ _ _ => propext (iff_of_true (accepted _) (accepted _))

end Retraction

section Grants

variable {Memory : Type u} [Finite Memory]

/-- **A finite memory in which withdrawing undoes every grant repeats itself**: some positive number
of grants returns every state to itself. -/
theorem exists_iterate_grant_eq_id {grant withdraw : Memory → Memory}
    (undoes : Function.LeftInverse withdraw grant) :
    ∃ count, 0 < count ∧ grant^[count] = id := by
  have := Fintype.ofFinite Memory
  exact ⟨_, Nat.factorial_pos _,
    Function.injective_iff_iterate_factorial_card_eq_id.mp undoes.injective⟩

/-- Such a memory cannot tell whether anything has been granted: what holds after every positive
number of grants holds at the start. -/
theorem granted_start_of_granted_iterate {grant withdraw : Memory → Memory}
    (undoes : Function.LeftInverse withdraw grant) {granted : Memory → Prop} {start : Memory}
    (holds : ∀ count, 0 < count → granted (grant^[count] start)) : granted start := by
  obtain ⟨count, positive, same⟩ := exists_iterate_grant_eq_id undoes
  simpa [same] using holds count positive

/-- **A finite memory counts fewer grants than it has states.** When withdrawing undoes every
accepted grant, and what fails at the start holds after every accepted grant, then one of the first
`Nat.card Memory` grants from the start is refused. -/
theorem exists_refused_grant {grant withdraw : Memory → Option Memory}
    (undoes : ∀ before after, grant before = some after → withdraw after = some before)
    {granted : Memory → Prop} {start : Memory} (initially : ¬ granted start)
    (holds : ∀ before after, grant before = some after → granted after) :
    ∃ count ≤ Nat.card Memory, (fun memory => memory.bind grant)^[count] (some start) = none := by
  by_contra accepted
  push Not at accepted
  let state : ℕ → Option Memory := fun count =>
    (fun memory => memory.bind grant)^[count] (some start)
  have last : ∀ count, count + 1 ≤ Nat.card Memory → ∃ before after,
      state count = some before ∧ grant before = some after ∧ state (count + 1) = some after := by
    intro count le
    obtain ⟨after, hafter⟩ := Option.ne_none_iff_exists'.mp (accepted (count + 1) le)
    have step := hafter
    rw [Function.iterate_succ_apply'] at step
    obtain ⟨before, hbefore, hgrant⟩ := Option.bind_eq_some_iff.mp step
    exact ⟨before, after, hbefore, hgrant, hafter⟩
  have back : ∀ i d, i + d ≤ Nat.card Memory → state (i + d) = state i → state d = state 0 := by
    intro i d
    induction i with
    | zero => exact fun _ same => by rwa [Nat.zero_add] at same
    | succ i ih =>
      intro le same
      obtain ⟨first, next, hfirst, hgrant, hnext⟩ := last i (by omega)
      obtain ⟨first', next', hfirst', hgrant', hnext'⟩ := last (i + d) (by omega)
      rw [Nat.add_right_comm, hnext', hnext, Option.some_inj] at same
      have := undoes _ _ hgrant'
      rw [same, undoes _ _ hgrant] at this
      exact ih (by omega) (hfirst'.trans (this.symm.trans hfirst.symm))
  have := Fintype.ofFinite Memory
  choose value hvalue using fun position : Fin (Nat.card Memory + 1) =>
    Option.ne_none_iff_exists'.mp (accepted position (Nat.le_of_lt_succ position.2))
  obtain ⟨i, j, different, same⟩ := Fintype.exists_ne_map_eq_of_card_lt value
    (by rw [Fintype.card_fin, Nat.card_eq_fintype_card]; exact Nat.lt_succ_self _)
  wlog lt : i < j generalizing i j
  · exact this j i different.symm same.symm (lt_of_le_of_ne (not_lt.mp lt) different.symm)
  obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_lt (Fin.lt_def.mp lt)
  have le := Nat.le_of_lt_succ j.2
  have equal : state (i + (d + 1)) = state i := by
    rw [← Nat.add_assoc, ← hd]
    exact (hvalue j).trans ((congrArg some same.symm).trans (hvalue i).symm)
  obtain ⟨before, after, -, hgrant, hafter⟩ := last d (by omega)
  have := hafter.symm.trans (back i (d + 1) (by omega) equal)
  exact initially (Option.some_inj.mp this ▸ holds _ _ hgrant)

end Grants

namespace Controls

/-- Two sources of observations. -/
inductive Source where
  | alice
  | bob
deriving DecidableEq

/-- **Equal counts are not enough.** An identity names a source and what it reports. The two ledgers
have the same counts and the same verdict, and the retraction of one report separates them. -/
theorem equal_counts_separated_by_retraction :
    ledgerEvidence Prod.snd id {(Source.alice, true), (Source.bob, false)} =
        ledgerEvidence Prod.snd id {(Source.alice, false), (Source.bob, true)} ∧
      atLeastHalf Prod.snd id () {(Source.alice, true), (Source.bob, false)} ∧
      atLeastHalf Prod.snd id () {(Source.alice, false), (Source.bob, true)} ∧
      ¬ atLeastHalf Prod.snd id ()
        (afterEvent {(Source.alice, true), (Source.bob, false)} (.retract (.alice, true))) ∧
      atLeastHalf Prod.snd id ()
        (afterEvent {(Source.alice, false), (Source.bob, true)} (.retract (.alice, true))) := by
  refine ⟨?_, by decide, by decide, by decide, by decide⟩
  ext <;> decide

/-- Five positive reports and one negative report from numbered sources. -/
def fiveToOne : Finset (ℕ × Bool) :=
  {(0, true), (1, true), (2, true), (3, true), (4, true), (5, false)}

/-- **A ledger that can be reduced to its verdict** for four events, and not for five. -/
theorem fiveToOne_constant :
    (∀ events : List (LedgerEvent (ℕ × Bool)), events.length ≤ 4 →
      (atLeastHalf Prod.snd id () (events.foldl afterEvent fiveToOne) ↔
        atLeastHalf Prod.snd id () fiveToOne)) ∧
    ¬ ∀ events : List (LedgerEvent (ℕ × Bool)), events.length ≤ 5 →
      (atLeastHalf Prod.snd id () (events.foldl afterEvent fiveToOne) ↔
        atLeastHalf Prod.snd id () fiveToOne) := by
  rw [atLeastHalf_constant_iff ⟨(0, false), rfl⟩, atLeastHalf_constant_iff ⟨(0, false), rfl⟩]
  decide

/-- The verdict that at least a third of the observations are positive, for three identities of
which only `0` carries a positive observation. -/
def atLeastThird (_ : Unit) (ledger : Finset (Fin 3)) : Prop :=
  ledger.card ≤ 3 * (ledgerEvidence (fun i : Fin 3 => decide (i = 0)) id ledger).pos

instance (query : Unit) (ledger : Finset (Fin 3)) : Decidable (atLeastThird query ledger) :=
  Nat.decLe _ _

/-- **For the threshold one third the alternative fails**: two different ledgers have the same
verdicts now and after every single event, although one event changes the verdict on them. -/
theorem atLeastThird_equivalent_not_constant :
    MooreEquivalent afterEvent atLeastThird 1 {0, 1} {0, 2} ∧ ({0, 1} : Finset (Fin 3)) ≠ {0, 2} ∧
      ¬ (atLeastThird () (afterEvent {0, 1} (.retract 0)) ↔ atLeastThird () {0, 1}) := by
  refine ⟨(mooreEquivalent_succ _ _).mpr ⟨fun () => propext (by decide), fun event =>
    (mooreEquivalent_zero _ _).mpr fun () => propext ?_⟩, by decide, by decide⟩
  rcases event with i | i <;> revert i <;> decide

/-- Counting up to a limit: a grant raises a count below the limit, and is refused at the limit. -/
def grantUpTo (limit : ℕ) (count : Fin (limit + 1)) : Option (Fin (limit + 1)) :=
  if below : count.val < limit then some ⟨count + 1, Nat.succ_lt_succ below⟩ else none

/-- Counting up to a limit: a withdrawal lowers a positive count. -/
def withdrawUpTo (limit : ℕ) (count : Fin (limit + 1)) : Option (Fin (limit + 1)) :=
  if 0 < count.val then some ⟨count - 1, by omega⟩ else none

/-- **The bound of `exists_refused_grant` is reached**: with `limit + 1` states the first `limit`
grants are accepted. -/
theorem grantUpTo_accepts (limit : ℕ) :
    (∀ before after, grantUpTo limit before = some after →
        withdrawUpTo limit after = some before) ∧
      (∀ before after, grantUpTo limit before = some after → after ≠ 0) ∧
      ∀ count ≤ limit, (fun memory => memory.bind (grantUpTo limit))^[count] (some 0) ≠ none := by
  have accepted : ∀ before after, grantUpTo limit before = some after →
      after.val = before.val + 1 := by
    intro before after granted
    rw [grantUpTo] at granted
    split at granted
    · exact (Fin.ext_iff.mp (Option.some_inj.mp granted)).symm
    · exact absurd granted (by simp)
  refine ⟨fun before after granted => ?_, fun before after granted zero => ?_, fun count le => ?_⟩
  · have := accepted before after granted
    rw [withdrawUpTo, ite_eq_left (by omega)]
    exact congrArg some (Fin.ext (by simp [this]))
  · have := accepted before after granted
    rw [zero, Fin.val_zero] at this
    omega
  · have : ∀ count (le : count ≤ limit),
        (fun memory => memory.bind (grantUpTo limit))^[count] (some 0) =
          some ⟨count, Nat.lt_succ_of_le le⟩ := by
      intro count
      induction count with
      | zero => exact fun _ => rfl
      | succ count ih =>
        intro le
        rw [Function.iterate_succ_apply', ih (by omega), Option.bind_some, grantUpTo,
          dite_eq_left (show count < limit by omega)]
    rw [this count le]
    exact Option.some_ne_none _

/-- Finiteness is needed: the natural numbers count every grant. -/
theorem counting_without_limit :
    Function.LeftInverse Nat.pred Nat.succ ∧ (∀ count, 0 < count → 0 < Nat.succ^[count] 0) ∧
      ¬ 0 < (0 : ℕ) := by
  refine ⟨Nat.pred_succ, fun count positive => ?_, Nat.lt_irrefl 0⟩
  rwa [Nat.succ_iterate, Nat.zero_add]

end Controls

end Mettapedia.PLN.WorldModel.LedgerRevisionMemory
