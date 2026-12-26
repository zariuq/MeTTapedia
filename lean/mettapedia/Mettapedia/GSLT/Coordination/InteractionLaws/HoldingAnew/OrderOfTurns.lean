module

public import Mettapedia.GSLT.Coordination.InteractionLaws.HoldingAnew.EqualThings

/-!
# The order of the turns doesn't matter

Other rules have their turns between those of a rule that only reads, and in another order the journal is another one.
For a choice only that part of it counts which takes or makes something that the choice uses or excludes
(`Journal.news`). If this part is the same in two courses, the choice has begun to hold equally often (`same_times`),
and the rule fires equally often with it, if each time that it holds has a look (`same_firings_in_every_order`).

**A time without a look isn't lost from the journal.** What came and went between two looks tells how often the choice
has begun to hold in between (`times_from_news`). The rule could fire for each of these times. That it doesn't is its
meaning: it fires for what holds now, once for each time that holds and is looked at.

`Controls` has small programs whose rules go round, in every order. How often a rule fires that goes by its looks alone
depends on the order, and for one that goes by the journal it doesn't: with an exclusion (`in_between`), with a
collection (`in_between_of_all`), and for a rule that makes itself what it excludes (`own_stop`). That each course goes
by the one or by the other is a part of what is proved. The order in which things come and go does matter
(`other_order`).
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Coordination.InteractionLaws.HoldingAnew

open Interaction (Excludes)
open Mettapedia.Languages.ProcessCalculi.MeTTaCalculus.OccurrenceCommits.Equivalence (Rule)

universe u v

/-! ## How often something begins to hold -/

section Begun

variable {State : Type u} {Event : Type v} (good : State → Prop) (change : State → Event → State)

open Classical in
/-- How often `good` begins to hold when these things happen one after the other. -/
noncomputable def begun : State → List Event → ℕ
  | _, [] => 0
  | s, e :: rest => (if good (change s e) ∧ ¬ good s then 1 else 0) + begun (change s e) rest

variable {good change}

theorem times_from {state : ℕ → State} {event : ℕ → Event} (next : ∀ k, state (k + 1) = change (state k) (event k))
    (l d : ℕ) : times (fun k (_ : Unit) => good (state k)) (l + d) () =
      times (fun k _ => good (state k)) l () + begun good change (state l) ((List.range' l d).map event) := by
  induction d generalizing l with
  | zero => rfl
  | succ d ih =>
    rw [show l + (d + 1) = l + 1 + d by omega, ih, List.range'_succ, List.map_cons, begun, ← next, times, Nat.add_assoc]

/-- What changes nothing can be left out. -/
theorem begun_filter (nothing : Event → Bool) (still : ∀ s e, nothing e = true → change s e = s) (s : State)
    (events : List Event) :
    begun good change s (events.filter fun e => !nothing e) = begun good change s events := by
  induction events generalizing s with
  | nil => rfl
  | cons e rest ih =>
    by_cases none : nothing e = true
    · have : (e :: rest).filter (fun e => !nothing e) = rest.filter fun e => !nothing e := by simp [none]
      rw [this, ih, begun, still s e none]
      simp
    · have : (e :: rest).filter (fun e => !nothing e) = e :: rest.filter fun e => !nothing e := by simp [none]
      rw [this, begun, begun, ih]

end Begun

/-! ## What the journal tells of a choice -/

section News

variable {Thing : Type u} [DecidableEq Thing]

/-- The choice uses `x` or excludes it. -/
def Sees (ρ : Rule Thing) (x : Thing) : Prop := x ∈ ρ.redex ∨ ρ.closed x = true

instance (ρ : Rule Thing) : DecidablePred (Sees ρ) := fun x => inferInstanceAs (Decidable (x ∈ ρ.redex ∨ _))

/-- **What goes and what comes for the choice** from the moment `l` to the moment `n`, step by step. The steps in which
nothing does are left out. -/
def Journal.news (J : Journal Thing) (ρ : Rule Thing) (l n : ℕ) : List (Multiset Thing × Multiset Thing) :=
  ((List.range' l (n - l)).map fun k => ((J.step k).take.filter (Sees ρ), (J.step k).make.filter (Sees ρ))).filter
    fun e => !decide (e = (0, 0))

/-- How many have gone, and how many have come, of each thing that the choice uses or excludes. -/
def Journal.counts (J : Journal Thing) (ρ : Rule Thing) (n : ℕ) : (Thing → ℕ) × (Thing → ℕ) :=
  (fun x => if Sees ρ x then J.gone n x else 0, fun x => if Sees ρ x then J.come n x else 0)

/-- These go and come. -/
def counting (s : (Thing → ℕ) × (Thing → ℕ)) (e : Multiset Thing × Multiset Thing) : (Thing → ℕ) × (Thing → ℕ) :=
  (fun x => s.1 x + e.1.count x, fun x => s.2 x + e.2.count x)

theorem Journal.counts_succ (J : Journal Thing) (ρ : Rule Thing) (k : ℕ) : J.counts ρ (k + 1) =
    counting (J.counts ρ k) ((J.step k).take.filter (Sees ρ), (J.step k).make.filter (Sees ρ)) := by
  refine Prod.ext (funext fun x => ?_) (funext fun x => ?_)
  · by_cases sees : Sees ρ x <;> simp [Journal.counts, counting, sees, J.gone_succ]
  · by_cases sees : Sees ρ x <;> simp [Journal.counts, counting, sees, J.come_succ]

/-- Whether a choice of numbered things can be made, as the counts tell. -/
def Possible (c : Rule (Thing × ℕ)) (s : (Thing → ℕ) × (Thing → ℕ)) : Prop :=
  c.redex.Nodup ∧ (∀ p ∈ c.redex, s.1 p.1 ≤ p.2 ∧ p.2 < s.2 p.1) ∧
    ∀ x i, s.1 x ≤ i → i < s.2 x → ¬ Excludes c (x, i)

variable {ρ : Rule Thing} {c : Rule (Thing × ℕ)} (numbers : Numbers ρ c) {l n n' : ℕ}

include numbers

theorem holds_iff_counts (J : Journal Thing) : J.numbered.holds n c ↔ Possible c (J.counts ρ n) := by
  have range : ∀ {x i}, (x, i) ∈ J.numbered.store n ↔ J.gone n x ≤ i ∧ i < J.come n x := by
    intro x i
    rw [← J.balance]
    exact J.mem_there
  have used : ∀ p ∈ c.redex, Sees ρ p.1 := fun p need => .inl (by
    have : ρ.redex = c.redex.map Prod.fst := by
      rw [Rule.redex, Rule.redex, Multiset.map_add, numbers.take, numbers.keep]
    exact this ▸ Multiset.mem_map_of_mem _ need)
  rw [Journal.holds, enabled_iff (J.numbered_fresh.once n), Possible]
  refine and_congr_right fun _ =>
    and_congr (forall₂_congr fun p need => ?_) ⟨fun none x i => ?_, fun none p there => ?_⟩
  · rw [show p = (p.1, p.2) from rfl, range]
    simp [Journal.counts, used p need]
  · by_cases sees : Sees ρ x
    · simpa [Journal.counts, sees] using fun low high => none (x, i) (range.mpr ⟨low, high⟩)
    · simp [Journal.counts, sees]
  · obtain ⟨x, i⟩ := p
    intro excluded
    have sees : Sees ρ x := .inr ((numbers.closed (x, i)).symm.trans excluded.1)
    exact none x i (by simpa [Journal.counts, sees] using (range.mp there).1)
      (by simpa [Journal.counts, sees] using (range.mp there).2) excluded

/-- **What came and went between two looks tells how often the choice has begun to hold in between.** So nothing is lost
if nobody looks: who wants to know it can read it from the journal. -/
theorem times_from_news (J : Journal Thing) (le : l ≤ n) : times J.numbered.holds n c =
    times J.numbered.holds l c + begun (Possible c) counting (J.counts ρ l) (J.news ρ l n) := by
  have asState : ∀ n, times J.numbered.holds n c = times (fun k (_ : Unit) => Possible c (J.counts ρ k)) n () :=
    fun n => times_congr fun k _ => holds_iff_counts numbers J
  have quiet : ∀ (s : (Thing → ℕ) × (Thing → ℕ)) (e : Multiset Thing × Multiset Thing),
      decide (e = (0, 0)) = true → counting s e = s := by
    rintro s e none
    obtain rfl : e = (0, 0) := of_decide_eq_true none
    simp [counting]
  have := times_from (good := Possible c) (change := counting) (J.counts_succ ρ) l (n - l)
  rw [Nat.add_sub_cancel' le, ← begun_filter _ quiet] at this
  rw [asState, asState, this]
  rfl

/-- **Only what the choice uses or excludes counts.** In two journals that begin alike for it, and in which the same
goes and comes for it in the same order, it has begun to hold equally often. -/
theorem same_times {J J' : Journal Thing}
    (start : (J.store 0).filter (Sees ρ) = (J'.store 0).filter (Sees ρ)) (same : J.news ρ 0 n = J'.news ρ 0 n') :
    times J.numbered.holds n c = times J'.numbered.holds n' c := by
  have counts : J.counts ρ 0 = J'.counts ρ 0 := by
    refine Prod.ext (funext fun x => ?_) (funext fun x => ?_)
    · simp [Journal.counts, Journal.gone]
    · by_cases sees : Sees ρ x
      · have := congrArg (Multiset.count x) start
        rw [Multiset.count_filter_of_pos sees, Multiset.count_filter_of_pos sees] at this
        simp [Journal.counts, Journal.come, sees, this]
      · simp [Journal.counts, sees]
  have first : times J.numbered.holds 0 c = times J'.numbered.holds 0 c := times_congr fun k le => by
    obtain rfl : k = 0 := Nat.le_zero.mp le
    rw [holds_iff_counts numbers, holds_iff_counts numbers, counts]
  rw [times_from_news numbers J (Nat.zero_le n), times_from_news numbers J' (Nat.zero_le n'), first, counts, same]

open Classical in
/-- **The order of the turns doesn't matter.** Two courses begin alike for a choice, and the same goes and comes for it
in the same order. Whatever else is done in between, and whenever the rule has its turns: if it has one in each time
that the choice holds, it fires equally often with it. -/
theorem same_firings_in_every_order {J J' : Journal Thing} {fired fired' looks looks' : ℕ → Rule (Thing × ℕ) → Prop}
    (rule : Anew J.numbered.holds fired looks) (rule' : Anew J'.numbered.holds fired' looks')
    (start : (J.store 0).filter (Sees ρ) = (J'.store 0).filter (Sees ρ)) (same : J.news ρ 0 n = J'.news ρ 0 n')
    (looked : EachLookedAt J.numbered.holds looks n c) (looked' : EachLookedAt J'.numbered.holds looks' n' c) :
    Nat.count (fired · c) (n + 1) = Nat.count (fired' · c) (n' + 1) :=
  same_firings rule rule' looked looked' (same_times numbers start same)

end News

/-! ## In every order -/

namespace Controls

/-- How far some rules have got that have their turns one after the other: what was there at the beginning and what is
there now, the steps that were made, and of the rule that only reads the moments at which it has looked, those at which
it has fired, and the one that it keeps of its last firing. -/
structure Course where
  begins : Multiset ℕ
  there : Multiset ℕ
  steps : List (Rule ℕ)
  looks : List ℕ
  fires : List ℕ
  kept : Option ℕ

/-- **One turn.** A rule that takes something fires if it can. One that only reads does so too, unless it remembers that
it has fired. It forgets that when it looks and its choice doesn't hold, and if it goes by the journal then also when
something has come since that has to be absent. -/
def turn (byTheJournal : Bool) (c : Course) (ρ : Rule ℕ) : Course :=
  let now := c.steps.length
  if ρ.take ≠ 0 then
    if ρ.Enabled c.there then {c with there := ρ.result c.there, steps := c.steps ++ [ρ]} else c
  else if ¬ ρ.Enabled c.there then {c with looks := now :: c.looks, kept := none}
  else if c.kept.all fun m => byTheJournal && (c.steps.drop m).any fun σ => σ.make.countP (ρ.closed · = true) ≠ 0 then
    ⟨c.begins, ρ.result c.there, c.steps ++ [ρ], now :: c.looks, now :: c.fires, some now⟩
  else {c with looks := now :: c.looks}

/-- They have these turns. -/
def course (byTheJournal : Bool) (begins : Multiset ℕ) (turns : List (Rule ℕ)) : Course :=
  turns.foldl (turn byTheJournal) ⟨begins, begins, [], [], [], none⟩

/-- Whether the choice of `ρ` holds at the moment `k`. -/
def Course.holds (c : Course) (ρ : Rule ℕ) (k : ℕ) (_ : Unit) : Prop :=
  ρ.Enabled ((c.steps.take k).foldl (fun M σ => σ.result M) c.begins)

instance (c : Course) (ρ : Rule ℕ) (k : ℕ) (u : Unit) : Decidable (c.holds ρ k u) :=
  inferInstanceAs (Decidable (ρ.Enabled _))

/-- **It has fired as the law wants it**: once in each time that the choice holds and is looked at. -/
def Course.ByTheJournal (c : Course) (ρ : Rule ℕ) : Prop :=
  Anew (c.holds ρ) (fun n _ => n ∈ c.fires) fun n _ => n ∈ c.looks

/-- **It has fired as its looks tell it**: again only if one has found in between that the choice doesn't hold. -/
def Course.ByItsLooks (c : Course) (ρ : Rule ℕ) : Prop :=
  ByNotice (c.holds ρ) (fun j u => j ∈ c.looks ∧ ¬ c.holds ρ j u) (fun n _ => n ∈ c.fires) fun n _ => n ∈ c.looks

instance {holds noticed : ℕ → Unit → Prop} [∀ n u, Decidable (holds n u)] [∀ n u, Decidable (noticed n u)]
    (fires looks : List ℕ) : Decidable (ByNotice holds noticed (fun n _ => n ∈ fires) fun n _ => n ∈ looks) :=
  decidable_of_iff (∀ n ∈ fires ++ looks, n ∈ fires ↔ n ∈ looks ∧ holds n () ∧
    ∀ m < n, m ∈ fires → ∃ j ∈ Finset.Ioc m n, noticed j ()) (by
      simp only [ByNotice, Finset.mem_Ioc, and_assoc]
      refine ⟨fun right n _ => ?_, fun right n _ => right n ()⟩
      by_cases some_ : n ∈ fires ++ looks
      · exact right n some_
      · have := fun fires' => some_ (List.mem_append.mpr (.inl fires'))
        have := fun look => some_ (List.mem_append.mpr (.inr look))
        tauto)

instance (c : Course) (ρ : Rule ℕ) : Decidable (c.ByTheJournal ρ) :=
  inferInstanceAs (Decidable (ByNotice (c.holds ρ) (fun j u => ¬ c.holds ρ j u) (fun n _ => n ∈ c.fires) _))

instance (c : Course) (ρ : Rule ℕ) : Decidable (c.ByItsLooks ρ) :=
  inferInstanceAs (Decidable (ByNotice _ _ _ _))

/-- The rules go round, some times. -/
def rounds (times : ℕ) (order : List (Rule ℕ)) : List (Rule ℕ) := (List.replicate times order).flatten

/-- `0` stays there all the time, `1` is a stop. This rule reads `0` and tells that there is no stop. -/
def tells : Rule ℕ := ⟨0, {0}, {4}, fun x => decide (x = 1)⟩

/-- This one makes a `b` out of an `a`, so a stop out of a `2`. -/
def becomes (a b : ℕ) : Rule ℕ := ⟨{a}, 0, {b}, fun _ => false⟩

/-- And this one takes an `a` away, and a `3` with it, so that it can't go on for ever. -/
def clears (a : ℕ) : Rule ℕ := ⟨{a, 3}, 0, 0, fun _ => false⟩

/-- **Three rules go round, in each of the six orders.** The first one tells that there is no stop, then a stop comes
and goes. By its looks alone it tells it twice in three of the orders, in which it has its turn while the stop is there,
and once in the three others. By the journal it tells it twice in each. -/
theorem in_between :
    let orders := [tells, becomes 2 1, clears 1].permutations'
    let looking := orders.map fun order => course false {0, 2, 3} (tells :: rounds 3 order)
    let reading := orders.map fun order => course true {0, 2, 3} (tells :: rounds 3 order)
    (∀ c ∈ looking, c.ByItsLooks tells) ∧ looking.map (·.fires.length) = [1, 2, 1, 2, 1, 2] ∧
      (∀ c ∈ reading, c.ByTheJournal tells) ∧ reading.map (·.fires.length) = [2, 2, 2, 2, 2, 2] := by decide

/-- It has found that a `5` is all that there is from `5` on. -/
def counts : Rule ℕ := ⟨0, {0, 5}, {4}, fun x => decide (5 ≤ x)⟩

/-- **With a collection it is the same**: a `6` comes and goes, and what the rule had found is all again. -/
theorem in_between_of_all :
    let orders := [counts, becomes 2 6, clears 6].permutations'
    let looking := orders.map fun order => course false {0, 2, 3, 5} (counts :: rounds 3 order)
    let reading := orders.map fun order => course true {0, 2, 3, 5} (counts :: rounds 3 order)
    (∀ c ∈ looking, c.ByItsLooks counts) ∧ looking.map (·.fires.length) = [1, 2, 1, 2, 1, 2] ∧
      (∀ c ∈ reading, c.ByTheJournal counts) ∧ reading.map (·.fires.length) = [2, 2, 2, 2, 2, 2] := by decide

/-- It tells that there is no stop, and makes one. -/
def tellsAndStops : Rule ℕ := ⟨0, {0}, {1, 4}, fun x => decide (x = 1)⟩

/-- **A rule that makes what it excludes, and another that takes this away**, three times (`fires_after_own`). By its
looks alone the first one fires twice if it has another turn before the stop is taken away, and once if it hasn't. By
the journal it fires four times in both orders. -/
theorem own_stop :
    let orders := [[tellsAndStops, clears 1], [clears 1, tellsAndStops]]
    let looking := orders.map fun order => course false {0, 3, 3, 3} (tellsAndStops :: rounds 4 order)
    let reading := orders.map fun order => course true {0, 3, 3, 3} (tellsAndStops :: rounds 4 order)
    (∀ c ∈ looking, c.ByItsLooks tellsAndStops) ∧ looking.map (·.fires.length) = [2, 1] ∧
      (∀ c ∈ reading, c.ByTheJournal tellsAndStops) ∧ reading.map (·.fires.length) = [4, 4] := by decide

/-- It wants neither a `1` nor a `6`. -/
def wantsNeither : Rule ℕ := ⟨0, {0}, {4}, fun x => decide (x = 1 ∨ x = 6)⟩

/-- The rule has a turn at the beginning and after each of the others. -/
def lookingOn (ρ : Rule ℕ) (others : List (Rule ℕ)) : List (Rule ℕ) := ρ :: others.flatMap fun σ => [σ, ρ]

/-- **In which order things come and go does matter.** The rule has a turn after each step, and the same steps are made.
If the `1` has gone before the `6` comes, the choice holds three times, and if not, twice. -/
theorem other_order :
    let orders := [[becomes 2 1, clears 1, becomes 5 6, clears 6], [becomes 2 1, becomes 5 6, clears 1, clears 6]]
    let reading := orders.map fun others => course true {0, 2, 3, 3, 5} (lookingOn wantsNeither others)
    (∀ c ∈ reading, c.ByTheJournal wantsNeither) ∧ reading.map (·.fires.length) = [3, 2] := by decide

end Controls

#print axioms times_from_news
#print axioms same_times
#print axioms same_firings_in_every_order
#print axioms Controls.in_between
#print axioms Controls.in_between_of_all
#print axioms Controls.own_stop
#print axioms Controls.other_order

end Mettapedia.GSLT.Coordination.InteractionLaws.HoldingAnew
