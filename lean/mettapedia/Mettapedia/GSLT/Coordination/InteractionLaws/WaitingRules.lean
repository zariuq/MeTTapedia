module

public import Mettapedia.GSLT.Coordination.InteractionLaws.Absence
public import Mettapedia.Languages.ProcessCalculi.MeTTaCalculus.OccurrenceCommits.Equivalence.AgentLaws
public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.GroundAtomEffects

/-!
# `await`, `whenever`, `choose` and `transform` keep the laws of interaction

Two step relations, and what each of them meets.

**Waiting rules in a store** (`Equivalence.Agents.Fires`). An `await`, a `whenever` or a `choose` is in the store beside
the atoms, and a firing takes it or keeps it. The steps are those of a set of rules on a bag, so all conditions hold
(`waiting_exact`, `waiting_open`), and the laws read:

* as many atoms meet as many waiting rules (`waiting_meetings`): one atom and two `await`s, exactly one gets it
  (`one_atom`); two atoms and one `await`, it gets one and the other stays (`one_await`);
* either `await` can be the one, never both (`either_waiting`);
* a rule that only reads its atom leaves it for whoever takes it (`reader_leaves`);
* a rule that wants several atoms has them all or takes none, and holds nothing in the meantime (`waits_for_all`,
  `overtaken_by_a_taker`);
* a `whenever` is never taken, so it serves every atom once (`whenever_serves_all`);
* of a `choose` only the alternative whose atoms are there goes on (`choose_the_one_there`);
* somebody who takes the waiting rule itself cancels it. A rule that is there once is answered or cancelled, and never
  both (`answered_or_cancelled`), and either can be the one (`either_answer_or_cancel`);
* two rules that make a mark in the firing and exclude the mark of the other never both fire (`never_both_marks`);
* a choice that is asked once and has something for the case that it can't go now is decided at once (`else_at_once`),
  and what was said for that case comes only if no alternative can go (`else_only_if_none`).

`WaitingRulesControls` has small programs for them. Which of two atoms or rules comes first when both stand in a line is
in `WaitingInLine`, and what a `whenever` with an absence remembers in `FiringAgain`.

**One firing of a `transform`** on ground atoms (`ConstraintMultisetRewriting.Step`). It takes and reads occurrences,
and two reads may be met by the same one. So it finds what it takes and reads (`transform_finds`), and two takes, or a
take and a read, are never met by one atom (`transform_uses_once`); but two reads are (`transform_reads_may_share`),
where Constraint Handling Rules want two constraints. It is a condition that it doesn't meet, `FindsEach`, and no fault.
An absence is asked of the store as it is before anything is taken (`transform_asksNow`), so a rule that takes an atom
and wants it absent never fires (`transform_absence_sees_the_taken`).

These are laws of the models. That an engine keeps them is a question about its code.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Coordination.InteractionLaws.WaitingRules

open Interaction
open Mettapedia.Languages.ProcessCalculi.MeTTaCalculus.OccurrenceCommits (labels Enabled)
open Mettapedia.Languages.ProcessCalculi.MeTTaCalculus.OccurrenceCommits.Equivalence (Rule Avoids Reduces)
open Mettapedia.Languages.ProcessCalculi.MeTTaCalculus.OccurrenceCommits.Equivalence.Agents

universe u v

/-! ## Waiting rules in a store -/

section Store

variable {D : Type v} {T : Type u} [DecidableEq D] [DecidableEq T] (rows : T → Rule (Lbl D T) → Prop)

/-- The stores of atoms and waiting rules. -/
abbrev stores : Interaction (Multiset (Lbl D T)) (Lbl D T) := ofRules (Fires rows)

/-- Its steps are the reductions that the waiting rules generate. -/
theorem stores_step_iff {M N : Multiset (Lbl D T)} : Reduces (Fires rows) M N ↔ ∃ ρ, (stores rows).Step M ρ N :=
  ofRules_step_iff _

theorem waiting_exact : (stores rows).Exact := ofRules_exact _

theorem waiting_open : (stores rows).Open (Fires rows) := ofRules_open _

/-- The label is an atom that satisfies `P`. -/
def Atom (P : D → Prop) : Lbl D T → Prop
  | .data d => P d
  | .agent _ => False

/-- The label is a waiting rule that satisfies `Q`. -/
def Waiting (Q : Agent T → Prop) : Lbl D T → Prop
  | .data _ => False
  | .agent a => Q a

instance (P : D → Prop) [DecidablePred P] : DecidablePred (Atom (T := T) P)
  | .data d => inferInstanceAs (Decidable (P d))
  | .agent _ => inferInstanceAs (Decidable False)

instance (Q : Agent T → Prop) [DecidablePred Q] : DecidablePred (Waiting (D := D) Q)
  | .data _ => inferInstanceAs (Decidable False)
  | .agent a => inferInstanceAs (Decidable (Q a))

variable {rows} {P : D → Prop} [DecidablePred P] {Q : Agent T → Prop} [DecidablePred Q]

omit [DecidableEq D] [DecidableEq T] in
theorem no_agent_in_row (data : DataRows rows) {t : T} {r : Rule (Lbl D T)} (row : rows t r) :
    r.take.countP (Waiting (D := D) Q) = 0 :=
  Multiset.countP_eq_zero.mpr fun x member waits => by
    cases x with
    | data d => exact waits
    | agent a => exact agent_not_mem_row data row a (Multiset.mem_of_le (Rule.take_le_redex r) member)

omit [DecidableEq D] [DecidableEq T] in
theorem agents_of_linearRule (data : DataRows rows) {a : Agent T} {r : Rule (Lbl D T)} (row : LinRows rows a r) :
    (linearRule a r).take.countP (Waiting Q) = if Q a then 1 else 0 := by
  have none : r.take.countP (Waiting (D := D) Q) = 0 := by
    cases a with
    | await t => exact no_agent_in_row data row
    | whenever t => exact row.elim
    | choose ts =>
        obtain ⟨t, _, row⟩ := row
        exact no_agent_in_row data row
  change Multiset.countP _ (_ ::ₘ r.take) = _
  rw [Multiset.countP_cons, none, Nat.zero_add]
  rfl

omit [DecidableEq D] [DecidableEq T] in
theorem atoms_of_linearRule (a : Agent T) (r : Rule (Lbl D T)) :
    (linearRule a r).take.countP (Atom P) = r.take.countP (Atom P) := by
  change Multiset.countP _ (_ ::ₘ r.take) = _
  exact Multiset.countP_cons_of_neg _ (fun atom : Atom P (.agent a) => atom)

omit [DecidableEq D] [DecidableEq T] in
/-- Each firing is that of an `await` or a `choose`, which takes it, or that of a `whenever`, which keeps it. -/
theorem fires_cases {ρ : Rule (Lbl D T)} (fires : Fires rows ρ) :
    (∃ a r, LinRows rows a r ∧ ρ = linearRule a r) ∨ ∃ t r, rows t r ∧ ρ = wheneverRule t r := by
  cases fires with
  | @await t r row => exact Or.inl ⟨.await t, r, row, rfl⟩
  | @whenever t r row => exact Or.inr ⟨t, r, row, rfl⟩
  | @choose ts t r member row => exact Or.inl ⟨.choose ts, r, ⟨t, member, row⟩, rfl⟩

/-- **As many atoms meet as many waiting rules.** `P` are the atoms and `Q` the `await`s and `choose`s in question. In
the run each firing of one of them takes one such atom, no other firing takes any, and at the end nothing is possible
any more, though beside such an atom each of them could fire. Then the meetings are as many as the smaller number. -/
theorem waiting_meetings (data : DataRows rows) {M N : Multiset (Lbl D T)} {steps : List (Rule (Lbl D T))}
    (run : (stores rows).Run M steps N) (rest : ∀ ρ L, ¬ (stores rows).Step N ρ L)
    (single : ∀ a r, LinRows rows a r → linearRule a r ∈ steps → r.take.countP (Atom P) = if Q a then 1 else 0)
    (noServer : ∀ t r, rows t r → wheneverRule t r ∈ steps → r.take.countP (Atom P) = 0)
    (serves : ∀ a d, Q a → P d → .agent a ∈ N → .data d ∈ N → ∃ r, LinRows rows a r ∧ (linearRule a r).Enabled N) :
    (∀ ρ ∈ steps, ρ.take.countP (Atom P) = ρ.take.countP (Waiting Q)) ∧
      (N.countP (Atom P) = 0 ∨ N.countP (Waiting Q) = 0) ∧
      taken (Atom P) steps =
        min (M.countP (Atom P) + made (Atom P) steps) (M.countP (Waiting Q) + made (Waiting Q) steps) := by
  have pairs : ∀ ρ ∈ steps, ρ.take.countP (Atom P) = ρ.take.countP (Waiting Q) := by
    intro ρ member
    rcases fires_cases ((ofRules_follows _).run run ρ member) with ⟨a, r, row, rfl⟩ | ⟨t, r, row, rfl⟩
    · rw [atoms_of_linearRule, agents_of_linearRule data row, single a r row member]
    · exact (noServer t r row member).trans (no_agent_in_row data row).symm
  have ends : N.countP (Atom P) = 0 ∨ N.countP (Waiting Q) = 0 := by
    refine (waiting_open rows).answers.at_rest (t := N) (fun ρ L _ => rest ρ L) fun m there message w there' waits => ?_
    cases m with
    | agent _ => exact message.elim
    | data d =>
        cases w with
        | data _ => exact waits.elim
        | agent a =>
            obtain ⟨r, row, ready⟩ := serves a d waits message there' there
            exact ⟨_, fires_linearRule row, ready⟩
  have exact := waiting_exact rows
  exact ⟨pairs, ends, meetings (exact.spends _) (exact.leaves _) (exact.spends _) (exact.leaves _) run pairs ends⟩

/-- **One atom, and somebody who waits for it: exactly one gets it.** -/
theorem one_atom (data : DataRows rows) {M N : Multiset (Lbl D T)} {steps : List (Rule (Lbl D T))}
    (run : (stores rows).Run M steps N) (rest : ∀ ρ L, ¬ (stores rows).Step N ρ L)
    (single : ∀ a r, LinRows rows a r → linearRule a r ∈ steps → r.take.countP (Atom P) = if Q a then 1 else 0)
    (noServer : ∀ t r, rows t r → wheneverRule t r ∈ steps → r.take.countP (Atom P) = 0)
    (serves : ∀ a d, Q a → P d → .agent a ∈ N → .data d ∈ N → ∃ r, LinRows rows a r ∧ (linearRule a r).Enabled N)
    (one : M.countP (Atom P) + made (Atom P) steps = 1) (somebody : 1 ≤ M.countP (Waiting Q)) :
    taken (Atom P) steps = 1 ∧ taken (Waiting Q) steps = 1 := by
  have exact := waiting_exact rows
  obtain ⟨pairs, ends, _⟩ := waiting_meetings data run rest single noServer serves
  exact exactly_one (exact.spends _) (exact.leaves _) (exact.spends _) (exact.leaves _) run pairs ends one
    (somebody.trans (Nat.le_add_right _ _))

/-- **One `await`, and something for it: it gets exactly one atom, and the others stay.** -/
theorem one_await (data : DataRows rows) {M N : Multiset (Lbl D T)} {steps : List (Rule (Lbl D T))}
    (run : (stores rows).Run M steps N) (rest : ∀ ρ L, ¬ (stores rows).Step N ρ L)
    (single : ∀ a r, LinRows rows a r → linearRule a r ∈ steps → r.take.countP (Atom P) = if Q a then 1 else 0)
    (noServer : ∀ t r, rows t r → wheneverRule t r ∈ steps → r.take.countP (Atom P) = 0)
    (serves : ∀ a d, Q a → P d → .agent a ∈ N → .data d ∈ N → ∃ r, LinRows rows a r ∧ (linearRule a r).Enabled N)
    (one : M.countP (Waiting Q) + made (Waiting Q) steps = 1) (something : 1 ≤ M.countP (Atom P)) :
    taken (Waiting Q) steps = 1 ∧ N.countP (Atom P) + 1 = M.countP (Atom P) + made (Atom P) steps := by
  have exact := waiting_exact rows
  obtain ⟨pairs, ends, _⟩ := waiting_meetings data run rest single noServer serves
  exact one_receiver (exact.spends _) (exact.leaves _) (exact.spends _) (exact.leaves _) run pairs ends one
    (something.trans (Nat.le_add_right _ _))

omit [DecidablePred P] [DecidablePred Q] in
/-- **Two rules that wait for one atom: either can get it, and never both.** -/
theorem either_waiting (data : DataRows rows) {a a' : Agent T} {r r' : Rule (Lbl D T)} (row : LinRows rows a r)
    (row' : LinRows rows a' r') (differ : a ≠ a') {d : D} (takes : .data d ∈ r.take) (takes' : .data d ∈ r'.take)
    {M : Multiset (Lbl D T)} (ready : (linearRule a r).Enabled M) (ready' : (linearRule a' r').Enabled M)
    (one : M.count (.data d) ≤ 1) :
    (∃ N, (stores rows).Step M (linearRule a r) N) ∧ (∃ N, (stores rows).Step M (linearRule a' r') N) ∧
      ∀ steps N, (stores rows).Run M steps N → (∀ σ ∈ steps, .data d ∉ σ.make) →
        ¬ (linearRule a r ∈ steps ∧ linearRule a' r' ∈ steps) := by
  refine (waiting_open rows).either_never_both ((waiting_exact rows).spends _) (fires_linearRule row)
    (fires_linearRule row') ready ready' (fun same => ?_) (Multiset.mem_cons_of_mem takes)
    (Multiset.mem_cons_of_mem takes') one
  have own : Lbl.agent a ∈ (linearRule a' r').redex := by
    rw [← same, linearRule_redex]
    exact Multiset.mem_cons_self _ _
  rw [linearRule_redex] at own
  rcases Multiset.mem_cons.mp own with h | h
  · exact differ (by cases h; rfl)
  · cases a' with
    | await t => exact agent_not_mem_row data row' a h
    | whenever t => exact row'.elim
    | choose ts =>
        obtain ⟨t, _, row'⟩ := row'
        exact agent_not_mem_row data row' a h

omit [DecidablePred Q] in
/-- **A `whenever` serves each atom once**: no firing takes it, so it is still there at the end, and as many of its
atoms were taken as were there and came. -/
theorem whenever_serves_all (data : DataRows rows) {t : T} {M N : Multiset (Lbl D T)} {steps : List (Rule (Lbl D T))}
    (run : (stores rows).Run M steps N) (there : .agent (.whenever t) ∈ M) (rest : ∀ ρ L, ¬ (stores rows).Step N ρ L)
    (serves : ∀ d, P d → .agent (.whenever t) ∈ N → .data d ∈ N → ∃ r, rows t r ∧ (wheneverRule t r).Enabled N) :
    .agent (.whenever t) ∈ N ∧ taken (Atom P) steps = M.countP (Atom P) + made (Atom P) steps := by
  have exact := waiting_exact rows
  refine server_serves_all (exact.spends _) (exact.leaves _) (exact.leaves _) run there
    (fun ρ member => whenever_not_taken data ((ofRules_follows _).run run ρ member) t) fun still => ?_
  by_contra some
  obtain ⟨m, there', message⟩ := Multiset.countP_pos.mp (Nat.pos_of_ne_zero some)
  cases m with
  | agent _ => exact message
  | data d =>
      obtain ⟨r, row, ready⟩ := serves d message still there'
      obtain ⟨L, step⟩ := waiting_open rows (s := N) (Fires.whenever row) ready
      exact rest _ L step

omit [DecidablePred P] [DecidablePred Q] in
/-- **A `choose` goes on with the alternative whose atoms are there.** If one of its rows is enabled, and each other row
lacks something, then it can fire with that one, and with no other. -/
theorem choose_the_one_there (data : DataRows rows) {ts : List T} {t : T} {r : Rule (Lbl D T)} (member : t ∈ ts)
    (row : rows t r) {M : Multiset (Lbl D T)} (ready : (linearRule (.choose ts) r).Enabled M)
    (others : ∀ t' ∈ ts, ∀ r', rows t' r' → r' ≠ r → ∃ x ∈ r'.redex, x ∉ M) :
    (∃ N, (stores rows).Step M (linearRule (.choose ts) r) N) ∧
      ∀ σ N, (stores rows).Step M σ N → .agent (.choose ts) ∈ σ.take → σ = linearRule (.choose ts) r := by
  have only := only_alternative (alternatives := fun σ => Fires rows σ ∧ .agent (.choose ts) ∈ σ.take)
    ((waiting_open rows).of_le fun _ among => among.1).answers (waiting_exact rows).finds
    ⟨fires_linearRule (a := .choose ts) ⟨t, member, row⟩, Multiset.mem_cons_self (Lbl.agent (.choose ts)) r.take⟩ ready
    fun σ ⟨fires, chosen⟩ differ => ?_
  · exact ⟨only.1, fun σ N step chosen => only.2 σ N ⟨step.1, chosen⟩ step⟩
  · obtain ⟨r', ⟨t', member', row'⟩, rfl⟩ := linear_mem_redex data fires (a := .choose ts) trivial
      (Multiset.mem_of_le (Rule.take_le_redex σ) chosen)
    obtain ⟨x, need, missing⟩ := others t' member' r' row' fun same => differ (by rw [same])
    exact ⟨x, by rw [linearRule_redex]; exact Multiset.mem_cons_of_mem need, missing⟩

omit [DecidablePred P] [DecidablePred Q] in
/-- **Who only reads an atom leaves it**, and whoever was ready is ready still, unless it needs the rule that fired. -/
theorem reader_leaves {a : Agent T} {r : Rule (Lbl D T)} (row : LinRows rows a r)
    (reads : r.take = 0) {M N : Multiset (Lbl D T)} (step : (stores rows).Step M (linearRule a r) N) :
    (∀ x ∈ r.keep, x ∈ N) ∧ ∀ ρ, Fires rows ρ → ρ.Positive → ρ.Enabled M → .agent a ∉ ρ.redex →
      ∃ L, (stores rows).Run M [linearRule a r, ρ] L := by
  have exact := waiting_exact rows
  have own : ∀ x ∈ (linearRule a r).take, x = .agent a := fun x member => by
    change x ∈ _ ::ₘ r.take at member
    rw [reads] at member
    exact Multiset.mem_singleton.mp member
  exact ⟨fun x read => read_stays exact.finds (exact.leaves _) step read, fun ρ fires positive ready other =>
    (waiting_open rows).after_reader fires (fires_linearRule row) positive (fun _ _ => exact.leaves _) ready step.2.1
      fun x need taken => other (own x taken ▸ need)⟩

omit [DecidablePred P] [DecidablePred Q] in
/-- **A waiting rule has all its atoms, or it waits**, and then it takes none of them. -/
theorem waits_for_all {a : Agent T} {r : Rule (Lbl D T)} {x : Lbl D T} (needs : x ∈ r.redex) {M : Multiset (Lbl D T)}
    (missing : x ∉ M) : ∀ N, ¬ (stores rows).Step M (linearRule a r) N :=
  (waiting_exact rows).finds.waits (by rw [linearRule_redex]; exact Multiset.mem_cons_of_mem needs) missing

/-- **So a join is in nobody's way**: a waiting rule that asks for no absence was ready, and after the run it is no
longer possible. Then a firing of the run took one of the things that it needs. -/
theorem overtaken_by_a_taker {ρ : Rule (Lbl D T)} (fires : Fires rows ρ) (positive : ρ.Positive)
    {M N : Multiset (Lbl D T)} {steps : List (Rule (Lbl D T))} (run : (stores rows).Run M steps N) (ready : ρ.Enabled M)
    (stuck : ∀ L, ¬ (stores rows).Step N ρ L) : ∃ σ ∈ steps, ∃ x ∈ ρ.redex, x ∈ σ.take :=
  (waiting_open rows).overtaken fires positive (fun _ _ => (waiting_exact rows).leaves _) run ready stuck

/-! ### Taking back what waits

Who waits is in the store itself, so a rule can take it: `(transform (waiting q) (take (await $f)) (cancelled) o)` takes
a waiting rule and says that it did. -/

/-- The cancellation of the waiting rule `a`, which leaves the atom `d` as its answer. -/
def cancels (d : D) (a : Agent T) : Rule (Lbl D T) := ⟨{.agent a}, 0, {.data d}, fun _ => false⟩

variable (rows) in
/-- The program and the cancellations that somebody may make, each with its answer. -/
def OrCancels (may : D → Agent T → Prop) (ρ : Rule (Lbl D T)) : Prop := Fires rows ρ ∨ ∃ d a, may d a ∧ ρ = cancels d a

omit [DecidablePred P] [DecidablePred Q] in
/-- **An answer and a cancellation exclude each other.** The waiting rule is there once and nobody puts it in again.
Then only one step takes it: it is answered once, or cancelled once, and never both. -/
theorem answered_or_cancelled {may : D → Agent T → Prop} {a : Agent T} {M N : Multiset (Lbl D T)}
    {steps : List (Rule (Lbl D T))} (run : (ofRules (OrCancels rows may)).Run M steps N) (one : M.count (.agent a) ≤ 1)
    (notAgain : ∀ ρ ∈ steps, .agent a ∉ ρ.make) :
    steps.Pairwise (fun ρ ρ' => ¬ (.agent a ∈ ρ.take ∧ .agent a ∈ ρ'.take)) ∧
      ∀ d r, linearRule a r ≠ cancels d a → ¬ (linearRule a r ∈ steps ∧ cancels d a ∈ steps) := by
  have spends := (ofRules_exact (OrCancels rows may)).spends (.agent a = ·)
  have never : ∀ ρ ∈ steps, ¬ Makes (.agent a = ·) ρ := fun ρ member makes => notAgain ρ member (makes_eq_iff.mp makes)
  have once := spends.one_taker run one never
  simp only [takes_eq_iff] at once
  exact ⟨once, fun d r differ ⟨answered, cancelled⟩ => spends.never_both run one never answered cancelled differ
    (takes_eq_iff.mpr (Multiset.mem_cons_self (Lbl.agent a) r.take))
    (takes_eq_iff.mpr (Multiset.mem_singleton_self (Lbl.agent a)))⟩

omit [DecidablePred P] [DecidablePred Q] in
/-- **Either can be the one**, if the atoms are there and the cancellation is allowed. -/
theorem either_answer_or_cancel {may : D → Agent T → Prop} {a : Agent T} {r : Rule (Lbl D T)} (row : LinRows rows a r)
    {d : D} (allowed : may d a) {M : Multiset (Lbl D T)} (ready : (linearRule a r).Enabled M) :
    (∃ N, (ofRules (OrCancels rows may)).Step M (linearRule a r) N) ∧
      ∃ N, (ofRules (OrCancels rows may)).Step M (cancels d a) N := by
  have there : .agent a ∈ M := Multiset.mem_of_le ready.1 (by rw [linearRule_redex]; exact Multiset.mem_cons_self _ _)
  have needs : (cancels d a : Rule (Lbl D T)).redex = {.agent a} := by simp [cancels, Rule.redex]
  exact ⟨ofRules_open _ (.inl (fires_linearRule row)) ready,
    ofRules_open _ (.inr ⟨d, a, allowed, rfl⟩) ⟨needs ▸ Multiset.singleton_le.mpr there, fun _ _ => rfl⟩⟩

omit [DecidablePred P] [DecidablePred Q] in
/-- **Too late**: where the waiting rule is no longer there, nothing cancels it, and nothing answers it. -/
theorem too_late {may : D → Agent T → Prop} {a : Agent T} {M : Multiset (Lbl D T)} (gone : .agent a ∉ M) :
    ∀ ρ N, .agent a ∈ ρ.take → ¬ (ofRules (OrCancels rows may)).Step M ρ N := fun _ N takes =>
  (ofRules_exact _).finds.waits (Multiset.mem_of_le (Rule.take_le_redex _) takes) gone N

/-! ### What must not be there -/

omit [DecidableEq D] [DecidableEq T] [DecidablePred P] [DecidablePred Q] in
/-- Whoever fires, an `await`, a `whenever` or a `choose`, excludes the atoms that its row excludes. -/
theorem excludes_atom {ρ r : Rule (Lbl D T)} (fires : (∃ a, ρ = linearRule a r) ∨ ∃ t, ρ = wheneverRule t r) {d : D} :
    Excludes ρ (.data d) ↔ Excludes r (.data d) := by
  rcases fires with ⟨a, rfl⟩ | ⟨t, rfl⟩
  · rw [Excludes, Excludes, linearRule_redex]
    simp [linearRule]
  · rw [Excludes, Excludes, wheneverRule_redex]
    simp [wheneverRule]

omit [DecidableEq D] [DecidableEq T] [DecidablePred Q] in
/-- And it brings the atoms that its row brings. -/
theorem brings_atom {ρ r : Rule (Lbl D T)} (fires : (∃ a, ρ = linearRule a r) ∨ ∃ t, ρ = wheneverRule t r) :
    Brings (Atom P) ρ ↔ Brings (Atom P) r := by
  rcases fires with ⟨a, rfl⟩ | ⟨t, rfl⟩
  · rw [Brings, Brings, atoms_of_linearRule]
    rfl
  · rfl

omit [DecidablePred Q] in
/-- **Two rules that want to be alone.** The row of each makes a mark, in the firing itself, and excludes the marks of
the other. As long as no firing takes more marks than it makes, never both fire. -/
theorem never_both_marks {P' : D → Prop} [DecidablePred P'] {ρ ρ' r r' : Rule (Lbl D T)}
    (fires : (∃ a, ρ = linearRule a r) ∨ ∃ t, ρ = wheneverRule t r)
    (fires' : (∃ a, ρ' = linearRule a r') ∨ ∃ t, ρ' = wheneverRule t r') (brings : Brings (Atom P) r)
    (brings' : Brings (Atom P') r') (excludes : ∀ d, P d → Excludes r' (.data d))
    (excludes' : ∀ d, P' d → Excludes r (.data d)) (differ : ρ ≠ ρ') {M N : Multiset (Lbl D T)}
    {steps : List (Rule (Lbl D T))} (run : (stores rows).Run M steps N)
    (kept : ∀ σ ∈ steps, σ.take.countP (Atom P) ≤ σ.make.countP (Atom P) ∧
      σ.take.countP (Atom P') ≤ σ.make.countP (Atom P')) : ¬ (ρ ∈ steps ∧ ρ' ∈ steps) := by
  have exact := waiting_exact rows
  refine exact.asksNow.never_both (exact.leaves _) (exact.leaves _) run kept ((brings_atom fires).mpr brings)
    ((brings_atom fires').mpr brings') (fun x mark => ?_) (fun x mark => ?_) differ
  · cases x with
    | data d => exact (excludes_atom fires').mpr (excludes d mark)
    | agent _ => exact mark.elim
  · cases x with
    | data d => exact (excludes_atom fires).mpr (excludes' d mark)
    | agent _ => exact mark.elim

/-! ### Now, or else

`(else FIRING BODY)` asks once. The choice `ts` stands for its firing, and is there while it is asked. If it cannot fire
now it is taken back, and `body` is what comes instead. -/

/-- What comes instead, when the choice is taken back. -/
def instead (ts : List T) (body : Multiset (Lbl D T)) : Rule (Lbl D T) :=
    ⟨{.agent (.choose ts)}, 0, body, fun _ => false⟩

variable (rows) in
/-- The stores in which the choice `ts` is asked once, with `body` for the case that it cannot fire. -/
abbrev storesOrElse (ts : List T) (body : Multiset (Lbl D T)) : Interaction (Multiset (Lbl D T)) (Lbl D T) :=
  orElse (Fires rows) (fun ρ => ∃ r, LinRows rows (.choose ts) r ∧ ρ = linearRule (.choose ts) r) (instead ts body)

omit [DecidablePred P] [DecidablePred Q] in
/-- **It is decided at once**: the choice fires, or `body` comes instead. -/
theorem else_at_once {ts : List T} (body : Multiset (Lbl D T)) {M : Multiset (Lbl D T)}
    (asked : .agent (.choose ts) ∈ M) :
    (∃ r N, LinRows rows (.choose ts) r ∧ (storesOrElse rows ts body).Step M (linearRule (.choose ts) r) N) ∨
      ∃ N, (storesOrElse rows ts body).Step M (instead ts body) N := by
  have ready : (instead ts body).Enabled M :=
    ⟨by simpa [instead, Rule.redex] using asked, fun _ _ => rfl⟩
  rcases orElse_decides (Fires rows) (fun ρ => ∃ r, LinRows rows (.choose ts) r ∧ ρ = linearRule (.choose ts) r)
    (instead ts body) (fun ρ ⟨r, row, same⟩ => same ▸ fires_linearRule row) ready with
        ⟨_, N, ⟨r, row, rfl⟩, step⟩ | step
  · exact Or.inl ⟨r, N, row, step⟩
  · exact Or.inr ⟨_, step⟩

omit [DecidablePred P] [DecidablePred Q] in
/-- **And `body` only if there is nothing now**: where it comes, no row of the choice is enabled. (No alternative gives
`body` for nothing; it would be the same step.) -/
theorem else_only_if_none (data : DataRows rows) {ts : List T} {body : Multiset (Lbl D T)}
    (other : ¬ LinRows rows (.choose ts) ⟨0, 0, body, fun _ => false⟩) {M N : Multiset (Lbl D T)}
    (step : (storesOrElse rows ts body).Step M (instead ts body) N) : ∀ t ∈ ts, ∀ r, rows t r → ¬ r.Enabled M := by
  intro t member r row ready
  obtain ⟨asked, _, own | ⟨_, none⟩⟩ := step
  · obtain ⟨⟨take, keep, make, closed⟩, own, same⟩ :=
      linear_mem_redex data own (a := .choose ts) trivial (by simp [instead, Rule.redex])
    simp only [instead, linearRule, Rule.mk.injEq] at same
    obtain ⟨takes, rfl, rfl, rfl⟩ := same
    obtain rfl := (Multiset.cons_inj_right _).mp ((Multiset.cons_zero _).trans takes)
    exact other own
  · refine none _ ⟨r, ⟨t, member, row⟩, rfl⟩ ⟨?_, fun x there => ?_⟩
    · rw [linearRule_redex]
      exact cons_le_of_mem (by simpa [instead, Rule.redex] using asked.1) (agent_not_mem_row data row _) ready.1
    · rw [linearRule_redex] at there
      refine ready.2 x (Multiset.mem_of_le (tsub_le_tsub_left ?_ M) there)
      exact Multiset.le_cons_self _ _

end Store

/-! ## One firing of a `transform` -/

section Transform

open Mettapedia.Languages.ProcessCalculi
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting (Configuration RuleInstance Selection)
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.GroundAtomEffects

variable {T : Type u} {O : Type v} [DecidableEq T] [DecidableEq O] (label : O → T)

/-- The check asks that this atom is absent. -/
def asksAbsent (x : T) : ConstraintMultisetRewriting.Check T → Bool
  | .predicate .none y => decide (y = x)
  | _ => false

theorem asksAbsent_iff {x : T} {check : ConstraintMultisetRewriting.Check T} :
    asksAbsent x check = true ↔ check = .predicate .none x := by
  cases check with
  | predicate quantifier y => cases quantifier <;> simp [asksAbsent]
  | _ => simp [asksAbsent]

/-- What a rule instance says: what it takes and reads, pattern by pattern, what it makes and what must be absent. -/
def said (rule : RuleInstance T) : Rule T :=
  ⟨rule.take, rule.read, rule.produce, fun x => rule.checks.any (asksAbsent x)⟩

/-- The interaction of `transform`s on configurations: the atoms that are there, and the atomic steps of the rules. -/
def transforms : Interaction (Configuration T O) T where
  holds before := labels label before.present
  Step before ρ after := ∃ rule, ρ = said rule ∧ ConstraintMultisetRewriting.Step (action T) label rule before after

/-- **Its steps are the model's own.** -/
theorem transforms_step_iff {before after : Configuration T O} :
    (∃ ρ, (transforms label).Step before ρ after) ↔
      ∃ rule, ConstraintMultisetRewriting.Step (action T) label rule before after :=
  ⟨fun ⟨_, rule, _, step⟩ => ⟨rule, step⟩, fun ⟨rule, step⟩ => ⟨_, rule, rfl, step⟩⟩

variable {label}

theorem transform_balance {before after : Configuration T O} {ρ : Rule T}
    (step : (transforms label).Step before ρ after) :
    (transforms label).holds after + ρ.take = (transforms label).holds before + ρ.make := by
  obtain ⟨rule, rfl, picked, valid, rfl⟩ := step
  have result := output_of_valid valid
  change labels label (picked.result label rule before).present + (rule.take : Multiset T) =
    labels label before.present + (rule.produce : Multiset T)
  rw [result, output, add_right_comm, tsub_add_cancel_of_le (admits_of_valid valid).takes]

theorem transform_spends (p : T → Prop) [DecidablePred p] : (transforms label).Spends p :=
  spends_of_le (fun _ _ _ step => (transform_balance step).le) p

theorem transform_leaves (p : T → Prop) [DecidablePred p] : (transforms label).Leaves p :=
  leaves_of_le (fun _ _ _ step => (transform_balance step).ge) p

/-- **What a `transform` takes is there, and beside it each atom it reads.** So one atom never meets two takes, nor a
take and a read. -/
theorem transform_finds : (transforms label).Finds := by
  rintro before _ after ⟨rule, rfl, picked, valid, _⟩
  exact ⟨(admits_of_valid valid).takes, fun x read => (admits_of_valid valid).reads x (Multiset.mem_coe.mp read)⟩

/-- **One atom, one use**: an atom that is there once is not taken twice by a `transform`, nor taken and read. -/
theorem transform_uses_once {before after : Configuration T O} {rule : RuleInstance T}
    (step : ConstraintMultisetRewriting.Step (action T) label rule before after) {x : T}
    (one : (labels label before.present).count x ≤ 1) : rule.take.count x ≤ 1 ∧ ¬ (x ∈ rule.take ∧ x ∈ rule.read) := by
  have once := transform_finds.not_used_twice (S := transforms label) (ρ := said rule) ⟨rule, rfl, step⟩ one
  exact ⟨by simpa [said] using once.1, fun both => once.2 ⟨Multiset.mem_coe.mpr both.1, Multiset.mem_coe.mpr both.2⟩⟩

/-- **What a `transform` reads is still there afterwards.** -/
theorem transform_read_stays {before after : Configuration T O} {rule : RuleInstance T}
    (step : ConstraintMultisetRewriting.Step (action T) label rule before after) {x : T} (read : x ∈ rule.read) :
    x ∈ labels label after.present :=
  read_stays transform_finds (transform_leaves _) (S := transforms label) (ρ := said rule) ⟨rule, rfl, step⟩
    (Multiset.mem_coe.mpr read)

/-- **A `transform` that lacks an atom doesn't fire**, and takes none of the others. -/
theorem transform_waits {before : Configuration T O} {rule : RuleInstance T} {x : T}
    (needs : x ∈ rule.take ++ rule.read)
    (missing : x ∉ labels label before.present) (after : Configuration T O) :
    ¬ ConstraintMultisetRewriting.Step (action T) label rule before after := fun step =>
  transform_finds.waits (S := transforms label) (ρ := said rule) (x := x)
    (by
      rcases List.mem_append.mp needs with take | read
      · exact Multiset.mem_add.mpr (Or.inl (Multiset.mem_coe.mpr take))
      · exact Multiset.mem_add.mpr (Or.inr (Multiset.mem_coe.mpr read)))
    missing after ⟨rule, rfl, step⟩

/-- **What must be absent is absent when it fires.** -/
theorem transform_asksNow : (transforms label).AsksNow := by
  rintro before _ after ⟨rule, rfl, picked, valid, _⟩ x member
  by_contra closed
  obtain ⟨check, listed, asks⟩ := List.any_eq_true.mp (Bool.eq_true_of_not_eq_false closed)
  have absent : x ∉ labels label before.present :=
    (admits_of_valid valid).checks (.predicate .none x) (asksAbsent_iff.mp asks ▸ listed)
  exact absent (Multiset.mem_of_le (Multiset.sub_le_self _ _) member)

/-- **A rule that takes an atom and wants it absent never fires**: the atom that it takes counts as there. A rule of
which only the rest of the store is asked could fire. -/
theorem transform_absence_sees_the_taken {before after : Configuration T O} {rule : RuleInstance T} {x : T}
    (takes : x ∈ rule.take) (absent : .predicate .none x ∈ rule.checks) :
    ¬ ConstraintMultisetRewriting.Step (action T) label rule before after := by
  rintro ⟨picked, valid, _⟩
  have missing : x ∉ labels label before.present := (admits_of_valid valid).checks _ absent
  exact missing (Multiset.mem_of_le (admits_of_valid valid).takes (Multiset.mem_coe.mpr takes))

/-- **Two reads may be met by one atom.** One atom is there, and a rule that reads it twice fires. -/
theorem transform_reads_may_share : ¬ (transforms (fun _ : ℕ => ())).FindsEach := by
  intro each
  let rule : RuleInstance Unit := ⟨[], [(), ()], [], [], []⟩
  let before : Configuration Unit ℕ := ⟨[], {0}⟩
  have admitted : Admits rule (labels (fun _ : ℕ => ()) before.present) :=
    ⟨Multiset.zero_le _, fun a _ => by simp [labels, before, rule], fun _ member => by simp [rule] at member,
      fun _ member => by simp [rule] at member⟩
  obtain ⟨picked, valid⟩ :=
      valid_of_admits (fun _ : ℕ => ()) before rule ⟨(), fun _ member => by simp [before] at member⟩
    (fun used _ => ⟨_, (Infinite.exists_notMem_finset used).choose_spec, rfl⟩) admitted
  have there := each ⟨rule, rfl, picked, valid, rfl⟩
  exact absurd (Multiset.card_le_card there) (by simp [said, Rule.redex, transforms, labels, before, rule])

end Transform

#print axioms waiting_exact
#print axioms waiting_open
#print axioms waiting_meetings
#print axioms one_atom
#print axioms one_await
#print axioms either_waiting
#print axioms reader_leaves
#print axioms waits_for_all
#print axioms overtaken_by_a_taker
#print axioms whenever_serves_all
#print axioms choose_the_one_there
#print axioms answered_or_cancelled
#print axioms either_answer_or_cancel
#print axioms too_late
#print axioms never_both_marks
#print axioms else_at_once
#print axioms else_only_if_none
#print axioms transform_balance
#print axioms transform_finds
#print axioms transform_uses_once
#print axioms transform_read_stays
#print axioms transform_waits
#print axioms transform_asksNow
#print axioms transform_reads_may_share
#print axioms transform_absence_sees_the_taken

end Mettapedia.GSLT.Coordination.InteractionLaws.WaitingRules
