module

public import Mettapedia.GSLT.Dynamics.RuleChange.WaitingRules
public import Mettapedia.Languages.ProcessCalculi.MeTTaCalculus.OccurrenceCommits.Equivalence.AgentLaws

/-!
# When the program itself lies in the store

`OccurrenceCommits.Equivalence.AgentLaws` describes a store in which everything lies side by side: atoms, rules that wait
to fire once (`await`, `choose`), and the rules of the program, which fire again and again (`whenever`). To change the
program there is to put other `whenever`s in the place of the old ones. An `await` stays where it is, and goes on waiting.

For rules that ask for no absence this is the system of `WaitingRules`. The store with the program `B` and the rest `s`
makes exactly the steps that the program `B` makes at `s`, with whatever waits there (`store_step_iff`,
`store_reach_iff`). So all that is said there about old rules that still wait is said about such a store.

`never_after_in_store` is the answer to the first question, in the words of the store. What must hold of an `await` of
the old program when the `whenever`s are changed? If it was in force before the change and a property of the store was
kept, nothing: only the added `whenever`s have to be checked.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Dynamics.RuleChange.WaitingInStores

open Mettapedia.Languages.ProcessCalculi.MeTTaCalculus.OccurrenceCommits.Equivalence (Rule Avoids Reduces)
open Mettapedia.Languages.ProcessCalculi.MeTTaCalculus.OccurrenceCommits.Equivalence.Agents
open Table (waking withWaiting)

universe u v

variable {D : Type v} {T : Type u}

/-- The rows of a rule in the store: of `await t` and `whenever t` those of `t`, of `choose ts` those of all of them. -/
def rowsOf (rows : T → Rule (Lbl D T) → Prop) : Agent T → Rule (Lbl D T) → Prop
  | .await t => rows t
  | .whenever t => rows t
  | .choose ts => fun r => ∃ t ∈ ts, rows t r

/-- **The rules of the store as a table.** To read an atom is to take it and put it back. -/
def asTable (rows : T → Rule (Lbl D T) → Prop) : Table (Agent T) (Lbl D T) := fun a takes makes =>
  ∃ r, rowsOf rows a r ∧ takes = r.redex ∧ makes = r.make + r.keep

/-- The program `B`, as it lies in the store: a `whenever` for each of its rules. -/
def program (B : Multiset T) : Multiset (Lbl D T) := B.map fun t => .agent (.whenever t)

/-- The same program as a set of rules. -/
def inForce (B : Multiset T) : Set (Agent T) := Agent.whenever '' {t | t ∈ B}

/-- No rule of the program is among the rest. -/
def Apart (s : Multiset (Lbl D T)) : Prop := ∀ t, .agent (.whenever t) ∉ s

theorem mem_program {B : Multiset T} {x : Lbl D T} : x ∈ program B ↔ ∃ t ∈ B, .agent (.whenever t) = x :=
  Multiset.mem_map

variable [DecidableEq D] [DecidableEq T] {rows : T → Rule (Lbl D T) → Prop} {A B : Multiset T}
  {s t N : Multiset (Lbl D T)} {I : Multiset (Lbl D T) → Prop}

omit [DecidableEq D] [DecidableEq T] in
/-- What a rule uses is not the program, so it is in the rest. -/
theorem le_rest [DecidableEq (Lbl D T)] {M P s : Multiset (Lbl D T)} (apart : ∀ x ∈ M, x ∉ P) (le : M ≤ P + s) :
    M ≤ s := by
  refine Multiset.le_iff_count.mpr fun x => ?_
  by_cases among : x ∈ M
  · have := Multiset.le_iff_count.mp le x
    rwa [Multiset.count_add, Multiset.count_eq_zero.mpr (apart x among), Nat.zero_add] at this
  · rw [Multiset.count_eq_zero.mpr among]
    exact Nat.zero_le _

/-- What firing makes of a store that is written with what the rule uses in front. -/
theorem result_eq (ρ : Rule (Lbl D T)) (P rest : Multiset (Lbl D T)) :
    ρ.result (P + (ρ.redex + rest)) = P + (ρ.make + ρ.keep + rest) := by
  have front : P + (ρ.take + ρ.keep + rest) = ρ.take + (P + ρ.keep + rest) := by abel
  rw [Rule.result, Rule.redex, front, add_tsub_cancel_left]
  abel

/-- **The store with the program `B` makes the steps that the program `B` makes at the rest**, with whatever waits there.
The rules ask for no absence, and they take atoms only. -/
theorem store_step_iff (positive : ∀ t r, rows t r → r.Positive) (data : DataRows rows) (apart : Apart s) :
    Reduces (Fires rows) (program B + s) N ↔
      ∃ t, N = program B + t ∧ (waking (asTable rows) Lbl.agent).Step (withWaiting (inForce B)) s t := by
  have noProgram : ∀ {t r}, rows t r → ∀ x ∈ r.redex, x ∉ (program B : Multiset (Lbl D T)) := by
    intro t r row x used inProgram
    obtain ⟨t', -, rfl⟩ := mem_program.mp inProgram
    exact (data t r row).1 _ used
  have linear : ∀ {a t r}, a.Linear → rows t r → rowsOf rows a r →
      (linearRule a r).Enabled (program B + s) → ∃ t, (linearRule a r).result (program B + s) = program B + t ∧
        (waking (asTable rows) Lbl.agent).Step (withWaiting (inForce B)) s t := by
    intro a t r once row own enabled
    have sub : (linearRule a r).redex ≤ s := by
      refine le_rest (P := program B) (fun x used => ?_) enabled.1
      rw [linearRule_redex] at used
      rcases Multiset.mem_cons.mp used with rfl | used
      · intro inProgram
        obtain ⟨t', -, same⟩ := mem_program.mp inProgram
        cases same
        exact once
      · exact noProgram row x used
    obtain ⟨rest, rfl⟩ := Multiset.le_iff_exists_add.mp sub
    exact ⟨_, result_eq _ _ _, .inr a, .inr ⟨a, rfl⟩, _, _, rest, .waiting ⟨r, own, rfl, rfl⟩,
      by rw [linearRule_redex], rfl⟩
  constructor
  · rintro ⟨_, fires, enabled, rfl⟩
    cases fires with
    | @await t r row => exact linear (a := .await t) trivial row row enabled
    | @choose ts t r among row => exact linear (a := .choose ts) trivial row ⟨t, among, row⟩ enabled
    | @whenever t r row =>
        have used : .agent (.whenever t) ::ₘ r.redex ≤ program B + s := wheneverRule_redex t r ▸ enabled.1
        have inB : t ∈ B := by
          rcases Multiset.mem_add.mp (Multiset.mem_of_le used (Multiset.mem_cons_self _ _)) with there | there
          · obtain ⟨t', inB, same⟩ := mem_program.mp there
            cases same
            exact inB
          · exact absurd there (apart t)
        obtain ⟨rest, rfl⟩ := Multiset.le_iff_exists_add.mp
          (le_rest (noProgram row) ((Multiset.le_cons_self _ _).trans used))
        exact ⟨_, result_eq r _ _, .inl (.whenever t), .inl ⟨_, ⟨t, inB, rfl⟩, rfl⟩, _, _, rest,
          .program ⟨r, row, rfl, rfl⟩, rfl, rfl⟩
  · rintro ⟨_, rfl, i, among, _, _, rest, row, rfl, rfl⟩
    have ready : ∀ {ρ : Rule (Lbl D T)} {M}, ρ.Positive → ρ.redex ≤ M → ρ.Enabled M :=
      fun plain le => ⟨le, fun x _ => plain x⟩
    cases row with
    | program row =>
        obtain ⟨r, own, rfl, rfl⟩ := row
        obtain ⟨_, ⟨t, inB, rfl⟩, same⟩ | ⟨_, same⟩ := among
        · cases same
          refine ⟨wheneverRule t r, .whenever own, ready (positive t r own) ?_, (result_eq r _ _).symm⟩
          rw [wheneverRule_redex, ← Multiset.singleton_add]
          exact add_le_add (Multiset.singleton_le.mpr (mem_program.mpr ⟨t, inB, rfl⟩)) (Multiset.le_add_right _ _)
        · cases same
    | @waiting a _ _ row =>
        obtain ⟨r, own, rfl, rfl⟩ := row
        have enough : ∀ {t}, rows t r → (linearRule a r).Enabled (program B + (.agent a ::ₘ r.redex + rest)) := by
          intro t row
          refine ready (positive t r row) ?_
          rw [linearRule_redex]
          exact (Multiset.le_add_right _ _).trans (Multiset.le_add_left _ _)
        have result := (result_eq (linearRule a r) (program B) rest).symm
        rw [linearRule_redex] at result
        cases a with
        | await t => exact ⟨_, .await own, enough own, result⟩
        | whenever t => exact absurd (by simp) (apart t)
        | choose ts =>
            obtain ⟨t, among, row⟩ := own
            exact ⟨_, .choose among row, enough row, result⟩

omit [DecidableEq D] [DecidableEq T] in
/-- No rule puts a rule of the program into the store, and so none ever comes there. -/
theorem apart_stays (data : DataRows rows) (none : ∀ t r, rows t r → Apart r.make) :
    (waking (asTable rows) Lbl.agent).Keeps Set.univ Apart := by
  have made : ∀ a takes makes, asTable rows a takes makes → Apart makes := by
    rintro a _ _ ⟨r, own, rfl, rfl⟩ t' there
    obtain ⟨t, row⟩ : ∃ t, rows t r := by
      cases a with
      | await t => exact ⟨t, own⟩
      | whenever t => exact ⟨t, own⟩
      | choose ts => exact ⟨_, own.choose_spec.2⟩
    rcases Multiset.mem_add.mp there with there | there
    · exact none t r row t' there
    · exact agent_not_mem_row data row _ (Multiset.mem_of_le (Rule.keep_le_redex r) there)
  refine Table.keeps_iff.mpr fun i _ takes makes row rest before t' there => ?_
  rcases Multiset.mem_add.mp there with there | there
  · cases row with
    | program row => exact made _ _ _ row t' there
    | waiting row => exact made _ _ _ row t' there
  · exact before t' (Multiset.mem_add.mpr (.inr there))

/-- **The same for runs**, when no rule puts a rule of the program into the store. -/
theorem store_reach_iff (positive : ∀ t r, rows t r → r.Positive) (data : DataRows rows)
    (none : ∀ t r, rows t r → Apart r.make) (apart : Apart s) :
    Relation.ReflTransGen (Reduces (Fires rows)) (program B + s) N ↔
      ∃ t, N = program B + t ∧ (waking (asTable rows) Lbl.agent).Reach (withWaiting (inForce B)) s t := by
  have there : ∀ {t}, (waking (asTable rows) Lbl.agent).Reach (withWaiting (inForce B)) s t → Apart t := fun run =>
    (apart_stays data none).reach (Book.Reach.mono (Set.subset_univ _) run) apart
  constructor
  · intro run
    induction run with
    | refl => exact ⟨s, rfl, .refl⟩
    | tail _ step ih =>
        obtain ⟨t, rfl, run⟩ := ih
        obtain ⟨t', rfl, step'⟩ := (store_step_iff positive data (there run)).mp step
        exact ⟨t', rfl, run.tail step'⟩
  · rintro ⟨t, rfl, run⟩
    induction run with
    | refl => exact .refl
    | tail run step ih => exact ih.tail ((store_step_iff positive data (there run)).mpr ⟨_, rfl, step⟩)

/-- **What must hold of an old rule that still waits when the program is changed?** The `whenever`s of `A` are taken out
of the store, those of `B` are put in, and the rest stays, with every `await` that lies there. Let the old store have
kept the property `I` of the rest. Then the new one keeps it as soon as the added `whenever`s do. Nothing has to be
checked about the `await`s. -/
theorem never_after_in_store (positive : ∀ t r, rows t r → r.Positive) (data : DataRows rows)
    (none : ∀ t r, rows t r → Apart r.make)
    (old : ∀ s N, Apart s → I s → Reduces (Fires rows) (program A + s) (program A + N) → I N)
    (added : ∀ t ∈ B, t ∉ A → ∀ r, rows t r → ∀ rest, I (r.redex + rest) → I (r.make + r.keep + rest))
    (apart : Apart s) (start : I s)
    (run : Relation.ReflTransGen (Reduces (Fires rows)) (program B + s) (program B + N)) : I N := by
  obtain ⟨t, same, run⟩ := (store_reach_iff positive data none apart).mp run
  obtain rfl : N = t := add_left_cancel same
  have stays := apart_stays data none
  refine not_not.mp (Table.never_after_waiting (I := fun s => I s ∧ Apart s) (P := fun s => ¬ I s)
    (.keepAll (inForce A) (inForce B)) ?_ ?_ ⟨start, apart⟩ (fun _ inside => not_not.mpr inside.1) N run)
  · intro i among x y fired inside
    exact ⟨old x y inside.2 inside.1 ((store_step_iff positive data inside.2).mpr ⟨y, rfl, i, among, fired⟩),
      stays i trivial fired inside.2⟩
  · refine Table.keeps_iff.mpr ?_
    rintro _ ⟨⟨t, inB, rfl⟩, isNew⟩ _ _ ⟨r, row, rfl, rfl⟩ rest ⟨inside, apart⟩
    have notInA : t ∉ A := fun inA => isNew ⟨⟨t, inA, rfl⟩, ⟨t, inB, rfl⟩⟩
    exact ⟨added t inB notInA r row rest inside, Table.keeps_iff.mp stays (.inl (.whenever t)) trivial _ _
      (.program ⟨r, row, rfl, rfl⟩) rest apart⟩

#print axioms store_step_iff
#print axioms store_reach_iff
#print axioms never_after_in_store

end Mettapedia.GSLT.Dynamics.RuleChange.WaitingInStores
