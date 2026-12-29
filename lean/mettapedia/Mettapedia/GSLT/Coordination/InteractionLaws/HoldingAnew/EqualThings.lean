module

public import Mettapedia.GSLT.Coordination.InteractionLaws.HoldingAnew.WhatEndsAChoice

/-!
# Equal things

A store can hold equal things, and a rule that has fired with one of them has yet to fire with the other. So a choice
has to say which one it uses (`Controls.takes_needs_once`). Here equal things have numbers, in the order in which they
come, and the oldest goes first (`Journal.numbered`). Then each thing is another one (`Journal.numbered_fresh`), the
values are those of the store (`Journal.there_values`), and a choice can be made exactly if it can be made with some
numbers (`holds_iff_numbers`). Constraint Handling Rules do the same with identities.

**What somebody has to know who sees only the values:**

* how many of a value have gone. From this and from what is there follows which numbers are there (`Journal.mem_there`).
  It has to be counted as they go, for the store alone doesn't tell whether an equal thing is the same
  (`Controls.uncounted`). A collection that finds an equal thing in the place of another has found something new
  (`Controls.renewed`). Even when the count is unchanged, each departure renews one copy, up to the number
  there (`Journal.renewed_count`);
* whether something has come since the firing that has to be absent (`numbered_ended_iff`). That is all that a memory of
  firings needs (`by_what_came`). So with exclusions or collections it isn't enough to count what goes. Who finds what
  has come only when he looks misses what is gone again by then (`by_looks_anew_iff`, and `Controls.in_between` in
  `OrderOfTurns`);
* for the news since the last look, how many have come of what is used, and whether something has gone that has to be
  absent (`numbered_new_iff`).

**A rule that makes what it excludes** has ended its own choice. When this holds again, because somebody has taken away
what the rule had made, it fires with it once more (`fires_after_own`, and `Controls.own_stop` in `OrderOfTurns`).

Nobody can see which of two equal things goes. That it is the oldest is a convention, and the laws of `WhatEndsAChoice`
hold for every other one.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Coordination.InteractionLaws.HoldingAnew

open Interaction (Excludes)
open Mettapedia.Languages.ProcessCalculi.MeTTaCalculus.OccurrenceCommits.Equivalence (Rule)

universe u v

variable {Thing : Type u} [DecidableEq Thing]

/-! ## Equal things are numbered -/

section Numbers

variable (J : Journal Thing)

/-- How many `x` have gone before the moment `n`. -/
def Journal.gone (n : ℕ) (x : Thing) : ℕ := ∑ k ∈ Finset.range n, (J.step k).take.count x

/-- How many `x` have come before the moment `n`, with those that were there at the beginning. -/
def Journal.come (n : ℕ) (x : Thing) : ℕ := (J.store 0).count x + ∑ k ∈ Finset.range n, (J.step k).make.count x

theorem Journal.gone_succ (n : ℕ) (x : Thing) : J.gone (n + 1) x = J.gone n x + (J.step n).take.count x :=
  Finset.sum_range_succ _ _

theorem Journal.come_succ (n : ℕ) (x : Thing) : J.come (n + 1) x = J.come n x + (J.step n).make.count x := by
  rw [Journal.come, Journal.come, Finset.sum_range_succ, Nat.add_assoc]

/-- What is there is what has come and hasn't gone. -/
theorem Journal.balance (n : ℕ) (x : Thing) : J.gone n x + (J.store n).count x = J.come n x := by
  induction n with
  | zero => simp [Journal.gone, Journal.come]
  | succ n ih =>
    have next := congrArg (Multiset.count x) (J.next n)
    simp only [Multiset.count_add] at next
    rw [J.gone_succ, J.come_succ]
    omega

theorem Journal.gone_le (n : ℕ) (x : Thing) : J.gone (n + 1) x ≤ J.come n x := by
  have := J.balance n x
  have := Multiset.count_le_of_le x (J.finds n)
  rw [J.gone_succ]
  omega

theorem Journal.come_mono {m n : ℕ} (le : m ≤ n) (x : Thing) : J.come m x ≤ J.come n x := by
  induction le with
  | refl => exact le_rfl
  | step _ ih => exact ih.trans (by rw [J.come_succ]; exact Nat.le_add_right _ _)

/-- Each of these things with the numbers from `low` to `high`. -/
def block (things : Finset Thing) (low high : Thing → ℕ) : Multiset (Thing × ℕ) :=
  (things.biUnion fun x => (Finset.Ico (low x) (high x)).image (Prod.mk x)).val

theorem mem_block {things : Finset Thing} {low high : Thing → ℕ} {x : Thing} {i : ℕ} :
    (x, i) ∈ block things low high ↔ x ∈ things ∧ low x ≤ i ∧ i < high x := by
  simp only [block, Finset.mem_val, Finset.mem_biUnion, Finset.mem_image, Finset.mem_Ico, Prod.mk.injEq]
  constructor
  · rintro ⟨y, member, j, range, rfl, rfl⟩
    exact ⟨member, range⟩
  · exact fun ⟨member, range⟩ => ⟨x, member, i, range, rfl, rfl⟩

theorem block_nodup (things : Finset Thing) (low high : Thing → ℕ) : (block things low high).Nodup := Finset.nodup _

/-- What is there, each with its number. The things that are equal are numbered in the order in which they come, and
the oldest goes first. -/
def Journal.there (n : ℕ) : Multiset (Thing × ℕ) := block (J.store n).toFinset (J.gone n) (J.come n)

/-- **To know which numbers are there, it is enough to count what goes.** -/
theorem Journal.mem_there {n : ℕ} {x : Thing} {i : ℕ} :
    (x, i) ∈ J.there n ↔ J.gone n x ≤ i ∧ i < J.gone n x + (J.store n).count x := by
  rw [Journal.there, mem_block, J.balance, Multiset.mem_toFinset, ← Multiset.count_pos]
  have := J.balance n x
  omega

/-- The numbers of the copies of `x` here now that were absent at the earlier look. -/
def Journal.newCopies (m n : ℕ) (x : Thing) : Finset ℕ :=
  (Finset.Ico (J.gone n x) (J.come n x)).filter fun i => (x, i) ∉ J.there m

theorem Journal.mem_newCopies {m n : ℕ} {x : Thing} {i : ℕ} :
    i ∈ J.newCopies m n x ↔ (x, i) ∈ J.there n ∧ (x, i) ∉ J.there m := by
  simp only [Journal.newCopies, Finset.mem_filter, Finset.mem_Ico, J.mem_there, J.balance]

/-- At equal multiplicity, the number of departures determines exactly how many copies are new.
The looks can be many steps apart. Once the last old copy leaves, further turnover adds no more
to the count seen at the second look. -/
theorem Journal.renewed_count {m n : ℕ} (le : m ≤ n) (x : Thing)
    (same : (J.store n).count x = (J.store m).count x) :
    (J.newCopies m n x).card = min ((J.store n).count x) (J.gone n x - J.gone m x) := by
  have := J.come_mono le x
  have := J.balance m x
  have := J.balance n x
  have interval : J.newCopies m n x = Finset.Ico (max (J.gone n x) (J.come m x)) (J.come n x) := by
    ext i
    rw [J.mem_newCopies, J.mem_there, J.mem_there, Finset.mem_Ico]
    omega
  rw [interval, Nat.card_Ico]
  omega

/-- In a single step with unchanged multiplicity, exactly the taken copies are renewed. -/
theorem Journal.renewed_step (n : ℕ) (x : Thing)
    (same : (J.store (n + 1)).count x = (J.store n).count x) :
    (J.newCopies n (n + 1) x).card = (J.step n).take.count x := by
  rw [J.renewed_count (Nat.le_succ n) x same, J.gone_succ, Nat.add_sub_cancel_left, same]
  have := Multiset.count_le_of_le x (J.finds n)
  omega

theorem mem_taken {n : ℕ} {x : Thing} {i : ℕ} : (x, i) ∈ block (J.step n).take.toFinset (J.gone n) (J.gone (n + 1)) ↔
    J.gone n x ≤ i ∧ i < J.gone (n + 1) x := by
  rw [mem_block, Multiset.mem_toFinset, ← Multiset.count_pos, J.gone_succ]
  omega

theorem mem_made {n : ℕ} {x : Thing} {i : ℕ} : (x, i) ∈ block (J.step n).make.toFinset (J.come n) (J.come (n + 1)) ↔
    J.come n x ≤ i ∧ i < J.come (n + 1) x := by
  rw [mem_block, Multiset.mem_toFinset, ← Multiset.count_pos, J.come_succ]
  omega

/-- **The same journal, with numbers.** -/
def Journal.numbered : Journal (Thing × ℕ) where
  store := J.there
  step n := ⟨block (J.step n).take.toFinset (J.gone n) (J.gone (n + 1)), 0,
    block (J.step n).make.toFinset (J.come n) (J.come (n + 1)), fun _ => false⟩
  finds n := (Multiset.le_iff_subset (block_nodup _ _ _)).mpr fun ⟨x, i⟩ taken => by
    have := (mem_taken J).mp taken
    have := J.gone_le n x
    have := J.balance n x
    exact J.mem_there.mpr (by omega)
  next n := by
    ext ⟨x, i⟩
    have nodup : ∀ n, (J.there n).Nodup := fun _ => block_nodup _ _ _
    simp only [Multiset.count_add]
    rw [Multiset.count_eq_of_nodup (nodup _), Multiset.count_eq_of_nodup (nodup _),
      Multiset.count_eq_of_nodup (block_nodup _ _ _), Multiset.count_eq_of_nodup (block_nodup _ _ _)]
    simp only [J.mem_there, mem_taken, mem_made]
    have := J.gone_le n x
    have := J.balance n x
    have := J.balance (n + 1) x
    have := J.gone_succ n x
    have := J.come_succ n x
    split_ifs <;> omega

/-- **With numbers each thing is another one**, whatever the journal. -/
theorem Journal.numbered_fresh : J.numbered.Fresh where
  once n := block_nodup _ _ _
  new := by
    rintro m n ⟨x, i⟩ le made there
    have := (mem_made J).mp made
    have := J.mem_there.mp there
    have := J.balance m x
    have := J.come_mono le x
    omega

theorem Journal.there_values (n : ℕ) : (J.there n).map Prod.fst = J.store n := by
  ext x
  rw [Multiset.count_map]
  have same : ((J.there n).filter fun p => x = p.1) = (Finset.Ico (J.gone n x) (J.come n x)).val.map (Prod.mk x) := by
    refine Multiset.Nodup.ext ((block_nodup _ _ _).filter _)
      ((Finset.nodup _).map fun _ _ eq => (Prod.mk.inj eq).2) |>.mpr fun ⟨y, i⟩ => ?_
    have range : (y, i) ∈ J.there n ↔ J.gone n y ≤ i ∧ i < J.come n y := by rw [J.mem_there, J.balance]
    rw [Multiset.mem_filter, Multiset.mem_map]
    constructor
    · rintro ⟨there, rfl⟩
      exact ⟨i, Finset.mem_val.mpr (Finset.mem_Ico.mpr (range.mp there)), rfl⟩
    · rintro ⟨j, inside, eq⟩
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj eq
      exact ⟨range.mpr (Finset.mem_Ico.mp (Finset.mem_val.mp inside)), rfl⟩
  have := J.balance n x
  rw [same, Multiset.card_map, Finset.card_val, Nat.card_Ico]
  omega

/-- The choice `c` is the choice `ρ` with numbers: it says which of the equal things are used. -/
structure Numbers (ρ : Rule Thing) (c : Rule (Thing × ℕ)) : Prop where
  take : c.take.map Prod.fst = ρ.take
  keep : c.keep.map Prod.fst = ρ.keep
  closed : ∀ p, c.closed p = ρ.closed p.1

omit [DecidableEq Thing] in
theorem exists_le_of_le_map {β : Type v} {f : β → Thing} {wanted : Multiset Thing} {all : Multiset β}
    (le : wanted ≤ all.map f) : ∃ some_ ≤ all, some_.map f = wanted := by
  classical
  induction wanted using Multiset.induction_on generalizing all with
  | empty => exact ⟨0, Multiset.zero_le _, rfl⟩
  | cons x wanted ih =>
    obtain ⟨y, member, rfl⟩ := Multiset.mem_map.mp (Multiset.mem_of_le le (Multiset.mem_cons_self x wanted))
    obtain ⟨rest, rfl⟩ := Multiset.exists_cons_of_mem member
    rw [Multiset.map_cons, Multiset.cons_le_cons_iff] at le
    obtain ⟨some_, le', same⟩ := ih le
    exact ⟨y ::ₘ some_, Multiset.cons_le_cons y le', by rw [Multiset.map_cons, same]⟩

/-- **A choice can be made exactly if it can be made with some numbers.** -/
theorem holds_iff_numbers {n : ℕ} {ρ : Rule Thing} : J.holds n ρ ↔ ∃ c, Numbers ρ c ∧ J.numbered.holds n c := by
  constructor
  · rintro ⟨there, avoids⟩
    rw [← J.there_values n] at there
    obtain ⟨takes, le, same⟩ := exists_le_of_le_map ((ρ.take_le_redex).trans there)
    have rest : ρ.keep ≤ (J.there n - takes).map Prod.fst := by
      have := Multiset.map_add Prod.fst takes (J.there n - takes)
      rw [add_tsub_cancel_of_le le, same] at this
      exact le_of_add_le_add_left (this ▸ there)
    obtain ⟨keeps, le', same'⟩ := exists_le_of_le_map rest
    have used : takes + keeps ≤ J.there n := by
      have := add_le_add (le_refl takes) le'
      rwa [add_tsub_cancel_of_le le] at this
    refine ⟨⟨takes, keeps, 0, fun p => ρ.closed p.1⟩, ⟨same, same', fun _ => rfl⟩, ?_, fun p beside => ?_⟩
    · exact used
    · refine avoids p.1 ?_
      have values : J.store n - ρ.redex = (J.there n - (takes + keeps)).map Prod.fst := by
        have := Multiset.map_add Prod.fst (takes + keeps) (J.there n - (takes + keeps))
        rw [add_tsub_cancel_of_le used, J.there_values, Multiset.map_add, same, same'] at this
        rw [this]
        exact add_tsub_cancel_left _ _
      rw [values]
      exact Multiset.mem_map_of_mem _ beside
  · rintro ⟨c, numbers, used, avoids⟩
    have values : c.redex.map Prod.fst = ρ.redex := by
      rw [Rule.redex, Rule.redex, Multiset.map_add, numbers.take, numbers.keep]
    have rest : J.store n - ρ.redex = (J.there n - c.redex).map Prod.fst := by
      have := Multiset.map_add Prod.fst c.redex (J.there n - c.redex)
      rw [add_tsub_cancel_of_le (show c.redex ≤ J.there n from used), J.there_values, values] at this
      rw [this]
      exact add_tsub_cancel_left _ _
    refine ⟨values ▸ J.there_values n ▸ Multiset.map_le_map used, fun x beside => ?_⟩
    rw [rest] at beside
    obtain ⟨p, member, rfl⟩ := Multiset.mem_map.mp beside
    exact (numbers.closed p).symm.trans (avoids p member)

end Numbers

/-! ## What has to be known of the values -/

section Values

variable (J : Journal Thing) {ρ : Rule Thing} {c : Rule (Thing × ℕ)} (numbers : Numbers ρ c) {l m n : ℕ}

include numbers

/-- **What a memory of firings has to know of the values.** The rule has fired with some of the equal things, and these
hold again as a choice. They have ended exactly if something has come since then that has to be absent. -/
theorem numbered_ended_iff (here : J.numbered.holds m c) (now : J.numbered.holds n c) :
    EndedSince J.numbered.holds m n c ↔ ∃ k, m ≤ k ∧ k < n ∧ ∃ x ∈ (J.step k).make, ρ.closed x = true := by
  rw [J.numbered_fresh.ended_iff_came here now]
  refine exists_congr fun k => and_congr_right fun _ => and_congr_right fun _ => ?_
  constructor
  · rintro ⟨⟨x, i⟩, made, closed⟩
    exact ⟨x, Multiset.mem_toFinset.mp (mem_block.mp made).1, (numbers.closed (x, i)).symm.trans closed⟩
  · rintro ⟨x, made, closed⟩
    exact ⟨(x, J.come k x), (mem_made J).mpr
      ⟨le_rfl, by rw [J.come_succ]; exact Nat.lt_add_of_pos_right (Multiset.count_pos.mpr made)⟩,
      (numbers.closed _).trans closed⟩

/-- **A rule that decides by what came** fires once each time that the choice holds and is looked at. Of a firing it has
to keep only whether something has come since then that has to be absent, and nobody has to look in between. -/
theorem by_what_came {fired looks : ℕ → Rule (Thing × ℕ) → Prop} :
    (∀ n, fired n c ↔ looks n c ∧ J.numbered.holds n c ∧
      ∀ m < n, fired m c → ∃ k, m ≤ k ∧ k < n ∧ ∃ x ∈ (J.step k).make, ρ.closed x = true) ↔
      ∀ n, fired n c ↔ firings J.numbered.holds looks n c :=
  decides_rightly fun _ _ _ here now => (numbered_ended_iff J numbers here now).symm

/-- **What the firing makes has happened since.** For of a firing the moment is kept that was before its own step. So a
rule that makes what it excludes has ended its own choice, and when this holds again and the rule looks, it has fired
with it once more. The step at the moment `m` can be its own or that of another. -/
theorem fires_after_own {fired looks : ℕ → Rule (Thing × ℕ) → Prop} (rule : Anew J.numbered.holds fired looks)
    {x : Thing} (made : x ∈ (J.step m).make) (closed : ρ.closed x = true) (later : m < n) (look : looks n c)
    (now : J.numbered.holds n c) : ∃ k, m < k ∧ k ≤ n ∧ fired k c := by
  obtain ⟨k, le, fires, still⟩ := rule.done_after look now
  refine ⟨k, by_contra fun early => still ?_, le, fires⟩
  exact (numbered_ended_iff J numbers ((rule k c).mp fires).2.1 now).mpr ⟨m, by omega, later, x, made, closed⟩

/-- **What is new since the moment `l`**: a choice that uses something that has come since then, which its number tells,
or one for which something has gone since then that has to be absent. -/
theorem numbered_new_iff (now : J.numbered.holds n c) (le : l ≤ n) :
    (∃ j, l ≤ j ∧ j ≤ n ∧ ¬ J.numbered.holds j c) ↔
      (∃ p ∈ c.redex, J.come l p.1 ≤ p.2) ∨ ∃ k, l ≤ k ∧ k < n ∧ ∃ x ∈ (J.step k).take, ρ.closed x = true := by
  have fresh := J.numbered_fresh
  rw [fresh.new_iff now]
  constructor
  · rintro ⟨k, from_, before, ⟨⟨x, i⟩, made, need⟩ | ⟨⟨x, i⟩, taken, closed, _⟩⟩
    · have := (mem_made J).mp made
      have := J.come_mono from_ x
      exact .inl ⟨(x, i), need, by simp only; omega⟩
    · exact .inr ⟨k, from_, before, x, Multiset.mem_toFinset.mp (mem_block.mp taken).1,
        (numbers.closed (x, i)).symm.trans closed⟩
  · rintro (⟨⟨x, i⟩, need, young⟩ | ⟨k, from_, before, x, taken, closed⟩)
    · have there := J.mem_there.mp (Multiset.mem_of_le now.1 need)
      rw [J.balance] at there
      have reached : ∀ j, l ≤ j → i < J.come j x → ∃ k, l ≤ k ∧ k < j ∧ (x, i) ∈ (J.numbered.step k).make := by
        intro j le'
        induction j, le' using Nat.le_induction with
        | base => intro small; simp only at young; omega
        | succ j le' ih =>
          intro small
          by_cases already : i < J.come j x
          · obtain ⟨k, from_, before, made⟩ := ih already
            exact ⟨k, from_, by omega, made⟩
          · exact ⟨j, le', Nat.lt_succ_self j, (mem_made J).mpr ⟨by omega, small⟩⟩
      obtain ⟨k, from_, before, made⟩ := reached n le there.2
      exact ⟨k, from_, before, .inl ⟨(x, i), made, need⟩⟩
    · have taken' : (x, J.gone k x) ∈ (J.numbered.step k).take := (mem_taken J).mpr
        ⟨le_rfl, by rw [J.gone_succ]; exact Nat.lt_add_of_pos_right (Multiset.count_pos.mpr taken)⟩
      exact ⟨k, from_, before,
        .inr ⟨_, taken', (fresh.went_iff now before taken').mpr ((numbers.closed _).trans closed)⟩⟩

end Values

/-! ## What happens otherwise -/

namespace Controls

/-- Another `0` comes before the first one goes. -/
def relay : Journal ℕ where
  store n := if n = 1 then {0, 0} else {0}
  step n := if n = 0 then ⟨0, 0, {0}, fun _ => false⟩ else if n = 1 then ⟨{0}, 0, 0, fun _ => false⟩ else idle
  finds n := by
    rcases n with _ | _ | n
    · decide
    · decide
    · exact Multiset.zero_le _
  next n := by
    rcases n with _ | _ | n
    · decide
    · decide
    · rfl

/-- **Who doesn't count what goes** can't tell the second of two equal things from the first. The store is the same at
both looks, and with numbers it isn't: what is there at the end is another one. -/
theorem uncounted : relay.store 0 = relay.store 2 ∧ (0, 0) ∈ relay.there 0 ∧ (0, 0) ∉ relay.there 2 ∧
    (0, 1) ∈ relay.there 2 := by
  refine ⟨rfl, ?_, ?_, ?_⟩ <;> rw [Journal.mem_there] <;> decide

/-- One step takes a `1` and makes a `1`. -/
def renews : Journal ℕ where
  store _ := {1}
  step n := if n = 0 then ⟨{1}, 0, {1}, fun _ => false⟩ else idle
  finds n := by
    cases n with
    | zero => decide
    | succ n => exact Multiset.zero_le _
  next n := by cases n <;> rfl

/-- These things are all that there are. -/
def all (found : Multiset (ℕ × ℕ)) : Rule (ℕ × ℕ) := collection (fun _ => true) found

/-- **A collection that finds an equal thing in the place of another** has found something new, though the store is the
same and nobody ever saw another one. -/
theorem renewed : renews.store 0 = renews.store 1 ∧ renews.numbered.holds 0 (all {(1, 0)}) ∧
    ¬ renews.numbered.holds 1 (all {(1, 0)}) ∧ renews.numbered.holds 1 (all {(1, 1)}) := by decide

end Controls

#print axioms Journal.mem_there
#print axioms Journal.mem_newCopies
#print axioms Journal.renewed_count
#print axioms Journal.renewed_step
#print axioms Journal.numbered_fresh
#print axioms Journal.there_values
#print axioms holds_iff_numbers
#print axioms numbered_ended_iff
#print axioms by_what_came
#print axioms fires_after_own
#print axioms numbered_new_iff
#print axioms Controls.uncounted
#print axioms Controls.renewed

end Mettapedia.GSLT.Coordination.InteractionLaws.HoldingAnew
