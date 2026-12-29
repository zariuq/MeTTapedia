module

public import Mettapedia.GSLT.Dynamics.RuleChange.Histories
public import Mettapedia.GSLT.Dynamics.RuleChange.Bags

/-!
# A change that comes while something is open

The state is a bag of facts, and rules use them up. When the rules change, the facts that the old ones have made are
still there: a question that was sent, a tool that still runs. What becomes of them?

## Facts that are left lying

A rule **uses up** a fact if it takes it and doesn't put it back. Exactly the facts that no rule uses up lie there for
ever (`never_used_up_iff`). A fact that some rule of the old theory uses up, and none of the new one, is an **orphan** of
the change (`Orphan`).

* Under the new rules alone the system gets rid of its orphans exactly if it has none (`clean_iff`). So the change may
  come at any moment exactly if the old theory never leaves one (`any_moment_iff`, `clean_whenever_iff`). As a rule
  it does: it left them for the rule that is now gone.
* A fact can also be left lying although some new rule would use it up. That rule may wait for something else that is not
  there, and that nobody makes any more (`waits_in_vain`). If all rules wait for such things the system is stuck
  (`deadlock`).

## Two ways out

**Wait** for a moment at which no orphan lies there. Then it is enough that the new rules make none
(`stays_clean`). But a busy system may never have such a moment (`Controls.never_quiet`).

**Hand over** (`HandOver`): let some rules go on, or add some, that bring the open facts to an end. Each fact has a
weight, how much is still open with it, for most of them nothing. Each firing of a hand-over rule leaves less open than
there was, and no firing of another rule more. Then:

* the hand-over rules fire at most as often as there was something open when the change came, whatever else fires in
  between (`HandOver.firings_le`);
* when nothing is open any more, it stays so, and the hand-over rules can be taken out: every modal statement is the same
  with them and without them (`HandOver.done_stays`, `HandOver.can_go`);
* that moment comes, if the other rules rest and the hand-over rules can go on as long as something is open
  (`HandOver.ends_alone`), or if the others come to an end by themselves (`HandOver.ends_beside`).

If the hand-over rules are old ones that stay for a while, then for an old invariant there is nothing to check: they are
shared rules. The one who makes the open facts goes first, and the one who uses them up goes last.

What can go wrong, each time with everything else as it should be (`Controls`): somebody opens something new again and
again (`opened_for_ever`), or the others never leave the hand-over a turn (`starved`).

## Literature

* To change a part of a system only while it is quiet: J. Kramer and J. Magee, *The evolving philosophers problem: dynamic
  change management*, IEEE Transactions on Software Engineering 16(11), 1990.
* A set of facts of which nothing comes without something being there is called a siphon in the theory of Petri nets, and
  a deadlock if every rule takes one of them: D. Angeli, P. De Leenheer and E. D. Sontag, *A Petri net approach to the
  study of persistence in chemical reaction networks*, arXiv:q-bio/0608019, 2006.
-/

@[expose] public section

set_option autoImplicit false

open CategoryTheory

namespace Mettapedia.GSLT.Dynamics.RuleChange

universe u v

/-! ## How often some of the rules can fire -/

/-- **How often the rules in `H` can fire.** Each of their firings lowers `μ`, and no firing of a rule in `B` raises it.
Then in a run they fire at most as often as `μ` falls, whatever else fires in between. -/
theorem Book.firings_le {Rule : Type u} {State : Type v} {fires : Book Rule State} {B H : Set Rule} {μ : State → ℕ}
    [DecidablePred (· ∈ H)] (lowers : ∀ r ∈ H, ∀ ⦃s t⦄, fires r s t → μ t < μ s)
    (others : ∀ r ∈ B, ∀ ⦃s t⦄, fires r s t → μ t ≤ μ s) {s t : State} {v w : FreeMonoid Rule}
    (run : fires.recorded.Reach (B ∪ H) (s, v) (t, v * w)) : w.toList.countP (· ∈ H) + μ t ≤ μ s := by
  obtain ⟨w', same, all, along⟩ := Book.recorded_reach_iff.mp run
  obtain rfl : w = w' := mul_left_cancel same
  have count : ∀ (l : List Rule) (s : State), (∀ r ∈ l, r ∈ B ∪ H) → fires.Along l s t →
      l.countP (· ∈ H) + μ t ≤ μ s := by
    intro l
    induction l with
    | nil => rintro s - (rfl : s = t); simp
    | cons r l ih =>
        rintro s all ⟨m, fired, rest⟩
        have later := ih m (fun r' inL => all r' (List.mem_cons_of_mem _ inL)) rest
        by_cases inH : r ∈ H
        · have := lowers r inH fired
          rw [List.countP_cons_of_pos (by simpa using inH)]
          omega
        · have := others r ((all r List.mem_cons_self).resolve_right inH) fired
          rw [List.countP_cons_of_neg (by simpa using inH)]
          omega
  exact count w.toList s all along

namespace Table

variable {Rule : Type u} {Fact : Type v} {table : Table Rule Fact} {A B H : Set Rule} {s t m : Multiset Fact}

/-! ## Facts that are left lying -/

variable (table) in
/-- **The rule `r` uses up the fact `f`**: in one of its ways to fire it takes `f` and doesn't put it back. -/
def UsesUp (r : Rule) (f : Fact) : Prop := ∃ takes makes, table r takes makes ∧ f ∈ takes ∧ f ∉ makes

/-- **Exactly the facts that no rule uses up lie there for ever.** -/
theorem never_used_up_iff {f : Fact} : table.book.Keeps B (f ∈ ·) ↔ ∀ r ∈ B, ¬ table.UsesUp r f := by
  refine Table.keeps_iff.trans ⟨?_, ?_⟩
  · rintro keeps r inB ⟨takes, makes, row, taken, gone⟩
    exact gone (by simpa using keeps r inB takes makes row 0 (by simpa using taken))
  · intro none r inB takes makes row rest there
    rcases Multiset.mem_add.mp there with taken | beside
    · by_contra gone
      exact none r inB ⟨takes, makes, row, taken, fun made => gone (Multiset.mem_add.mpr (.inl made))⟩
    · exact Multiset.mem_add.mpr (.inr beside)

variable (table) in
/-- **An orphan of the change**: a rule of the old theory uses the fact up, and no rule of the new one does. -/
def Orphan (_ : Change A B) (f : Fact) : Prop := (∃ r ∈ A, table.UsesUp r f) ∧ ∀ r ∈ B, ¬ table.UsesUp r f

/-- Only removed rules used it up. -/
theorem Orphan.removed {c : Change A B} {f : Fact} (orphan : table.Orphan c f) :
    ∃ r ∈ c.removed, table.UsesUp r f := by
  obtain ⟨⟨r, inA, uses⟩, none⟩ := orphan
  exact ⟨r, ⟨inA, fun stays => none r (c.new stays) uses⟩, uses⟩

/-- **An orphan lies there for ever.** -/
theorem Orphan.lies_for_ever {c : Change A B} {f : Fact} (orphan : table.Orphan c f) (there : f ∈ s)
    (run : table.book.Reach B s t) : f ∈ t :=
  (never_used_up_iff.mpr orphan.2).reach run there

variable (table) in
/-- No orphan of the change lies in the bag. -/
def Clean (c : Change A B) (s : Multiset Fact) : Prop := ∀ f ∈ s, ¬ table.Orphan c f

/-- **Under the new rules alone the system gets rid of its orphans exactly if it has none.** -/
theorem clean_iff (c : Change A B) : table.book.Can B (table.Clean c) m ↔ table.Clean c m :=
  ⟨fun ⟨_, run, clean⟩ f there orphan => clean f (orphan.lies_for_ever there run) orphan, fun clean => ⟨m, .refl, clean⟩⟩

/-- **The change may come at any moment** and leave nothing lying, exactly if the old theory never leaves an orphan. -/
theorem any_moment_iff (c : Change A B) : (∀ m, table.book.Reach A s m → table.book.Can B (table.Clean c) m) ↔
    table.book.Never A (fun m => ¬ table.Clean c m) s :=
  forall_congr' fun _ => imp_congr_right fun _ => (clean_iff c).trans not_not.symm

/-- **After a quiet moment it stays clean**, exactly if the new rules make no orphans from other facts. -/
theorem stays_clean (c : Change A B) : table.book.Keeps B (table.Clean c) ↔
    ∀ r ∈ B, ∀ takes makes, table r takes makes → table.Clean c takes → table.Clean c makes := by
  refine Table.keeps_iff.trans ⟨fun keeps r inB takes makes row clean => ?_, ?_⟩
  · simpa using keeps r inB takes makes row 0 (by simpa using clean)
  · intro made r inB takes makes row rest clean f there
    rcases Multiset.mem_add.mp there with new | beside
    · exact made r inB takes makes row (fun g taken => clean g (Multiset.mem_add.mpr (.inl taken))) f new
    · exact clean f (Multiset.mem_add.mpr (.inr beside))

/-- **From the change on no orphan ever lies there, whenever the change comes**, exactly if the old rules never leave
one. The new ones make none. -/
theorem clean_whenever_iff (c : Change A B) (new : table.book.Keeps B (table.Clean c)) :
    (∀ m, table.book.Reach A s m → table.book.Never B (fun t => ¬ table.Clean c t) m) ↔
      table.book.Never A (fun m => ¬ table.Clean c m) s :=
  Book.kept_whenever_iff new

/-! ## Rules that wait for something that never comes -/

variable (table) in
/-- **Nothing of `G` comes from elsewhere**: each rule that makes one of these facts takes one of them. In the theory of
Petri nets such a set is called a siphon. -/
def Siphon (B : Set Rule) (G : Set Fact) : Prop :=
  ∀ r ∈ B, ∀ takes makes, table r takes makes → (∃ g ∈ makes, g ∈ G) → ∃ g ∈ takes, g ∈ G

/-- **What is not there and does not come from elsewhere never comes**, and nothing less is enough. -/
theorem never_comes_iff {G : Set Fact} : table.book.Keeps B (fun s => ∀ g ∈ s, g ∉ G) ↔ table.Siphon B G := by
  refine Table.keeps_iff.trans ⟨?_, ?_⟩
  · rintro keeps r inB takes makes row ⟨g, made, inG⟩
    by_contra none
    refine keeps r inB takes makes row 0 (fun g' taken inG' => none ⟨g', by simpa using taken, inG'⟩) g ?_ inG
    simpa using made
  · intro siphon r inB takes makes row rest empty g there inG
    rcases Multiset.mem_add.mp there with made | beside
    · obtain ⟨g', taken, inG'⟩ := siphon r inB takes makes row ⟨g, made, inG⟩
      exact empty g' (Multiset.mem_add.mpr (.inl taken)) inG'
    · exact empty g (Multiset.mem_add.mpr (.inr beside)) inG

/-- **A fact that waits in vain.** Each new rule that would use it up also needs one of the facts in `G`. None of these
is there, and they don't come from elsewhere. Then the fact lies there for ever. -/
theorem waits_in_vain {G : Set Fact} {f : Fact} (siphon : table.Siphon B G)
    (needs : ∀ r ∈ B, ∀ takes makes, table r takes makes → f ∈ takes → f ∉ makes → ∃ g ∈ takes, g ∈ G)
    (there : f ∈ s) (empty : ∀ g ∈ s, g ∉ G) (run : table.book.Reach B s t) : f ∈ t := by
  have keeps : table.book.Keeps B fun s => f ∈ s ∧ ∀ g ∈ s, g ∉ G := by
    rintro r inB a b fired ⟨there, empty⟩
    refine ⟨?_, never_comes_iff.mpr siphon r inB fired empty⟩
    obtain ⟨takes, makes, rest, row, rfl, rfl⟩ := fired
    rcases Multiset.mem_add.mp there with taken | beside
    · by_contra gone
      obtain ⟨g, needed, inG⟩ := needs r inB takes makes row taken fun made =>
        gone (Multiset.mem_add.mpr (.inl made))
      exact empty g (Multiset.mem_add.mpr (.inl needed)) inG
    · exact Multiset.mem_add.mpr (.inr beside)
  exact (keeps.reach run ⟨there, empty⟩).1

/-- **Deadlock**: each rule needs one of the facts in `G`, and none of them is there. Then no rule can fire. -/
theorem deadlock {G : Set Fact} (needs : ∀ r ∈ B, ∀ takes makes, table r takes makes → ∃ g ∈ takes, g ∈ G)
    (empty : ∀ g ∈ s, g ∉ G) : ∀ t, ¬ table.book.Step B s t := by
  rintro t ⟨r, inB, takes, makes, rest, row, rfl, rfl⟩
  obtain ⟨g, needed, inG⟩ := needs r inB takes makes row
  exact empty g (Multiset.mem_add.mpr (.inl needed)) inG

/-! ## Hand-over -/

variable (table) in
/-- **A hand-over.** `weight` says of each fact how much is still open with it. Each firing of a rule in `H` leaves less
open than there was, and no firing of a rule in `B` leaves more. -/
structure HandOver (B H : Set Rule) (weight : Fact → ℕ) : Prop where
  closes : ∀ r ∈ H, ∀ takes makes, table r takes makes → total weight makes < total weight takes
  opens_none : ∀ r ∈ B, ∀ takes makes, table r takes makes → total weight makes ≤ total weight takes

namespace HandOver

variable {weight : Fact → ℕ} (handing : table.HandOver B H weight)

include handing

theorem falls {r : Rule} (inH : r ∈ H) (fired : table.book r s t) : total weight t < total weight s := by
  obtain ⟨takes, makes, rest, row, rfl, rfl⟩ := fired
  have := handing.closes r inH takes makes row
  simp only [total_add]
  omega

theorem not_up {r : Rule} (inB : r ∈ B) (fired : table.book r s t) : total weight t ≤ total weight s := by
  obtain ⟨takes, makes, rest, row, rfl, rfl⟩ := fired
  have := handing.opens_none r inB takes makes row
  simp only [total_add]
  omega

/-- **The hand-over rules fire at most as often as there was something open**, whatever else fires in between. -/
theorem firings_le [DecidablePred (· ∈ H)] {v w : FreeMonoid Rule}
    (run : table.book.recorded.Reach (B ∪ H) (s, v) (t, v * w)) : w.toList.countP (· ∈ H) ≤ total weight s :=
  (Nat.le_add_right _ _).trans (Book.firings_le (fires := table.book) (μ := total weight)
    (fun _ inH _ _ fired => handing.falls inH fired) (fun _ inB _ _ fired => handing.not_up inB fired) run)

/-- When nothing is open any more, it stays so. -/
theorem done_stays : table.book.Keeps (B ∪ H) (total weight · = 0) := by
  rintro r (inB | inH) s t fired none
  · exact Nat.le_zero.mp (none ▸ handing.not_up inB fired)
  · exact absurd (none ▸ handing.falls inH fired) (Nat.not_lt_zero _)

/-- **Then the hand-over rules can go**: where nothing is open they have no firing, so every modal statement is the same
with them and without them (`Book.sat_iff_of_sameSteps`). -/
theorem can_go : table.book.SameSteps B (B ∪ H) (total weight · = 0) :=
  Book.sameSteps_of_growth Set.subset_union_left (fun _ inB _ _ fired none => handing.done_stays _ (.inl inB) fired none)
    fun _ isNew _ _ none fired => absurd (none ▸ handing.falls (isNew.1.resolve_left isNew.2) fired) (Nat.not_lt_zero _)

/-- **The hand-over ends when the others rest**, if one of its rules can fire as long as something is open. `I` is what
else is known of the states. -/
theorem ends_alone {I : Multiset Fact → Prop} (inside : table.book.Keeps H I)
    (more : table.book.GoesOn H I (total weight · = 0)) (start : I s) :
    table.book.Eventually H (total weight · = 0) s :=
  Book.eventually_of_lowers (I := I) (μ := total weight)
    (fun r inH _ _ fired there _ => ⟨inside r inH fired there, handing.falls inH fired⟩) more start

/-- **It ends beside the others**, if they come to an end by themselves as long as something is open. -/
theorem ends_beside {I : Multiset Fact → Prop} (inside : table.book.Keeps (B ∪ H) I)
    (more : table.book.GoesOn (B ∪ H) I (total weight · = 0))
    (others : ∀ s, I s → table.book.Ends B (total weight · = 0) s) (start : I s) :
    table.book.Eventually (B ∪ H) (total weight · = 0) s := by
  let c : Change H (B ∪ H) := ⟨H, subset_rfl, Set.subset_union_right⟩
  have inB : ∀ {r}, r ∈ c.added → r ∈ B := fun isNew => isNew.1.resolve_right isNew.2
  refine Book.eventually_after_of_ends (I := I) (μ := total weight) c
    (fun r inH _ _ fired there _ => ⟨inside r (.inr inH) fired there, handing.falls inH fired⟩)
    (fun r isNew _ _ fired there _ => ⟨inside r isNew.1 fired there, handing.not_up (inB isNew) fired⟩)
    (fun s there => ?_) more start
  exact Subrelation.accessible (fun {_ _} ⟨missing, r, isNew, fired⟩ => ⟨missing, r, inB isNew, fired⟩) (others s there)

end HandOver

end Table

/-! ## Small systems in which it goes wrong -/

namespace Table.Controls

/-- `job true` and `job false` are open facts. `source` stands for somebody who opens jobs, and `other` for somebody who
does something else. -/
inductive Thing
  | job (b : Bool)
  | source
  | other
  deriving DecidableEq

inductive Name
  /-- A job is passed on for the other. -/
  | passes
  /-- A job is done. -/
  | closes
  /-- A new job comes. -/
  | opens
  /-- Somebody does something else, again and again. -/
  | goesRound
  deriving DecidableEq

open Thing

inductive Row : Name → Multiset Thing → Multiset Thing → Prop
  | passes (b) : Row .passes {job b} {job !b}
  | closes (b) : Row .closes {job b} 0
  | opens : Row .opens {source} {source, job true}
  | goesRound : Row .goesRound {other} {other}

abbrev work : Book Name (Multiset Thing) := Table.book Row

/-- How many jobs are open. -/
def jobs : Thing → ℕ
  | job _ => 1
  | _ => 0

/-- **A busy system may never have a quiet moment.** The old theory passes a job on, again and again. That rule is taken
out, and only it used the two facts up. At each moment one of them lies there. -/
theorem never_quiet : work.Never {.passes} (Table.Clean Row (.keepAll {.passes} ∅)) {job true} := by
  have orphan : ∀ b, Table.Orphan Row (.keepAll {Name.passes} ∅) (job b) := fun b =>
    ⟨⟨.passes, rfl, _, _, .passes b, by simp, by simp⟩, fun _ none => none.elim⟩
  refine Book.never_of_keeps (I := fun s => ∃ b, job b ∈ s) (Table.keeps_iff.mpr ?_) ⟨true, by simp⟩ ?_
  · rintro _ rfl _ _ ⟨b⟩ rest -
    exact ⟨!b, by simp⟩
  · rintro _ ⟨b, there⟩ clean
    exact clean _ there (orphan b)

/-- As long as a job is open it can be done. -/
theorem can_close {s : Multiset Thing} (some : total jobs s ≠ 0) : ∃ t, work.Step {.closes} s t := by
  obtain ⟨f, there, heavy⟩ := exists_of_total_pos (Nat.pos_of_ne_zero some)
  obtain ⟨rest, rfl⟩ := Multiset.exists_cons_of_mem there
  cases f with
  | job b => exact ⟨0 + rest, .closes, rfl, _, _, rest, .closes b, by simp, rfl⟩
  | source | other => simp [jobs] at heavy

/-- **Opened again and again.** The hand-over could always go on, and each of its firings leaves less open. But somebody
opens new jobs, and so there may be something open for ever. -/
theorem opened_for_ever : (∀ takes makes, Row .closes takes makes → total jobs makes < total jobs takes) ∧
    ¬ Table.HandOver Row {.opens} {.closes} jobs ∧
      ¬ work.Eventually ({.opens} ∪ {.closes}) (total jobs · = 0) {source, job true} := by
  refine ⟨?_, fun handing => ?_, ?_⟩
  · rintro _ _ ⟨b⟩
    simp [jobs]
  · simpa [jobs] using handing.opens_none .opens rfl _ _ .opens
  · refine Book.not_eventually_of_trap (fun s => source ∈ s ∧ job true ∈ s) ?_ ?_ (by simp)
    · rintro s ⟨-, open_⟩ none
      exact absurd (none ▸ weight_le_total (weight := jobs) open_) (by simp [jobs])
    · rintro s ⟨there, open_⟩
      obtain ⟨rest, rfl⟩ := Multiset.exists_cons_of_mem there
      exact .inr ⟨{source, job true} + rest, ⟨.opens, .inl rfl, _, _, rest, .opens, by simp, rfl⟩, by simp, by simp⟩

/-- **Starved.** It is a hand-over, and it could always go on. Alone it ends. But beside somebody who never rests it may
never get a turn. -/
theorem starved : Table.HandOver Row {.goesRound} {.closes} jobs ∧
    work.Eventually {.closes} (total jobs · = 0) {job true, other} ∧
      ¬ work.Eventually ({.goesRound} ∪ {.closes}) (total jobs · = 0) {job true, other} := by
  have handing : Table.HandOver Row {.goesRound} {.closes} jobs := by
    constructor
    · rintro _ rfl _ _ ⟨b⟩
      simp [jobs]
    · rintro _ rfl _ _ ⟨⟩
      exact le_rfl
  refine ⟨handing, handing.ends_alone (I := fun _ => True) (fun _ _ _ _ _ _ => trivial)
    (fun _ _ some => can_close some) trivial, ?_⟩
  refine Book.not_eventually_of_trap (· = {job true, other}) ?_ ?_ rfl
  · rintro _ rfl
    simp [jobs]
  · rintro _ rfl
    exact .inr ⟨_, ⟨.goesRound, .inl rfl, {other}, {other}, {job true}, .goesRound, by decide, by decide⟩, rfl⟩

end Table.Controls

#print axioms Table.never_used_up_iff
#print axioms Table.any_moment_iff
#print axioms Table.waits_in_vain
#print axioms Table.HandOver.firings_le
#print axioms Table.HandOver.can_go
#print axioms Table.HandOver.ends_beside
#print axioms Table.Controls.never_quiet
#print axioms Table.Controls.opened_for_ever
#print axioms Table.Controls.starved

end Mettapedia.GSLT.Dynamics.RuleChange
