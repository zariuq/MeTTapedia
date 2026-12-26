module

public import Mettapedia.GSLT.Coordination.InteractionLaws.HoldingAnew.EqualThings
public import Mettapedia.GSLT.Coordination.StandingAnswers.JudgedInSteps

/-!
# Choices with a question

The condition of a rule can contain a question, a piece of program that reads the store and has answers. Only whether
there is an answer that fits belongs to the choice. So the choice holds as long as the question still has one, and
another answer, or one more, is no new choice. If the answers themselves belonged to it, a question that has another one
each time would give the rule something new at each look (`Controls.what_counts`). The laws are stated for whatever of
the answers belongs to the choice (`holdsWith`). For yes or no the main one is `AsksAtLooks.anew_iff_yes`.

In the journal one sees that somebody has touched what the question has read, but not what it would have answered then.
So the rule asks when it looks (`AsksAtLooks`). If the question answers as at the firing, that counts as if it had done
so all the time.

* **It never fires twice in one time** (`AsksAtLooks.fires_rightly`), but it can miss one (`Controls.nobody_asked`).
* **It misses none exactly if this is so**: whenever between two looks that find the choice its question had no answer
  that fits for a while, and all else of the choice held, some look in between has found that (`AsksAtLooks.anew_iff`,
  `AsksAtLooks.anew_iff_yes`). So it is if somebody looks whenever the question has none (`AsksAtLooks.anew_of_looks`).

**When nobody has to look in between:**

* as long as nobody has touched what the question reads, it has the same answers, and needn't be asked at all
  (`untouched`). All that it reads has to be watched (`Controls.reads_more`);
* if more things don't change a yes (`Stays`), there is an answer that fits as long as nothing goes that the question
  reads (`stays_while_none_goes`). When something has gone, nothing follows. For whether anything is there, it matters
  if the one went before the other came, and which things came and went doesn't tell that (`Controls.order_decides`);
* if the answers show all that the question has read (`Shows`), a touch is an end (`shown_ended_iff`), and the rule is
  as exact as with exclusions alone (`by_touches`). Such a question is a collection (`shown_is_collection`). That there
  is an answer doesn't show it in general, but that there is none does (`Controls.anything_stays`). All the answers
  together show it if there is one for each thing that fits, and they tell the things apart (`oneForEach_shows`,
  `oneForEach_shows_none`). Answers that only count the things don't (`Controls.only_counted`).

**These are questions that only look.** One that changes the store does so again whenever it is asked, and can have
other answers each time (`StandingAnswers.Controls.drawn_twice`).

**One judge for both.** That a firing is remembered is a read of its choice, which falls when something comes that has
to be absent (`Journal.Fresh.stands_iff`). So who judges the reads of questions in steps (`StandingAnswers`) can keep
the memory of firings as well.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Coordination.InteractionLaws.HoldingAnew

open Interaction (Excludes)
open Mettapedia.GSLT.Coordination.StandingAnswers (Reads Made)
open Mettapedia.Languages.ProcessCalculi.MeTTaCalculus.OccurrenceCommits.Equivalence (Rule Avoids)

universe u v w

/-! ## Asked when the rule looks -/

section Asked

variable {Choice : Type u} {Answers : Type v} (holds : ℕ → Choice → Prop) (answers : ℕ → Choice → Answers)

/-- **A choice with a question**: a choice, and what of the answers belongs to it. At the moment `n` that is `answers n
c` for the question of `c`. With yes or no, `(c, true)` says that this question has an answer that fits. -/
def holdsWith (n : ℕ) (c : Choice × Answers) : Prop := holds n c.1 ∧ answers n c.1 = c.2

/-- **The rule asks only when it looks.** Of what the choice uses and excludes it notices each end. That the question
answers otherwise it notices only at a look. If it answers as at the firing, that counts as if it had done so all the
time. -/
def AsksAtLooks (fired looks : ℕ → Choice × Answers → Prop) : Prop :=
  ByNotice (holdsWith holds answers) (fun j c => ¬ holds j c.1 ∨ looks j c ∧ answers j c.1 ≠ c.2) fired looks

variable {holds answers} {fired looks : ℕ → Choice × Answers → Prop}

/-- What the rule notices so is true. -/
theorem noticed_rightly (j : ℕ) (c : Choice × Answers) (notice : ¬ holds j c.1 ∨ looks j c ∧ answers j c.1 ≠ c.2) :
    ¬ holdsWith holds answers j c := fun here =>
  notice.elim (fun ends => ends here.1) fun other => other.2 here.2

/-- **It never fires where the rule that knows all wouldn't**, so not twice while the choice holds and the question has
the same answers. -/
theorem AsksAtLooks.fires_rightly (rule : AsksAtLooks holds answers fired looks) {n : ℕ} {c : Choice × Answers}
    (fires : fired n c) : firings (holdsWith holds answers) looks n c :=
  ByNotice.fires_rightly rule noticed_rightly fires

/-- **When it does the same.** Two looks find the choice with the same answers, in between it held all the time, and
the question had other answers. Then some look in between has to find other answers. -/
theorem AsksAtLooks.anew_iff (rule : AsksAtLooks holds answers fired looks) :
    Anew (holdsWith holds answers) fired looks ↔ ∀ m n c, m < n → looks m c → holdsWith holds answers m c → looks n c →
      holdsWith holds answers n c → (∀ j, m < j → j < n → holds j c.1) →
        (∃ j, m < j ∧ j < n ∧ answers j c.1 ≠ c.2) → ∃ j, m < j ∧ j < n ∧ looks j c ∧ answers j c.1 ≠ c.2 := by
  rw [ByNotice.anew_iff_misses_none rule noticed_rightly]
  refine forall₃_congr fun m n c => forall₄_congr fun _ _ _ _ => forall_congr' fun now => ?_
  have inside : ∀ {j}, j ≤ n → ¬ (holds j c.1 ∧ answers j c.1 = c.2) → j < n := fun upTo ends =>
    lt_of_le_of_ne upTo fun same => ends (same ▸ now)
  constructor
  · rintro misses held ⟨j, after, before, other⟩
    obtain ⟨i, after', upTo, ends | ⟨look, other'⟩⟩ := misses ⟨j, after, before.le, fun here => other here.2⟩
    · exact absurd (held i after' (inside upTo fun here => ends here.1)) ends
    · exact ⟨i, after', inside upTo fun here => other' here.2, look, other'⟩
  · rintro sees ⟨j, after, upTo, ends⟩
    by_cases held : ∀ i, m < i → i < n → holds i c.1
    · have before := inside upTo ends
      obtain ⟨i, after', before', look, other⟩ := sees held
        ⟨j, after, before, fun same => ends ⟨held j after before, same⟩⟩
      exact ⟨i, after', before'.le, .inr ⟨look, other⟩⟩
    · push Not at held
      obtain ⟨i, after', before', ends'⟩ := held
      exact ⟨i, after', before'.le, .inl ends'⟩

/-- **With yes or no**, where the rule goes on only with a yes. It does the same exactly if this is so: whenever two
looks find a yes, all else of the choice held in between, and the question had no answer that fits, some look in between
has found that. -/
theorem AsksAtLooks.anew_iff_yes {yes : ℕ → Choice → Bool} {fired looks : ℕ → Choice × Bool → Prop}
    (rule : AsksAtLooks holds yes fired looks) (only_yes : ∀ n c, ¬ looks n (c, false)) :
    Anew (holdsWith holds yes) fired looks ↔ ∀ m n c, m < n → looks m (c, true) → holds m c ∧ yes m c = true →
      looks n (c, true) → holds n c ∧ yes n c = true → (∀ j, m < j → j < n → holds j c) →
        (∃ j, m < j ∧ j < n ∧ yes j c = false) → ∃ j, m < j ∧ j < n ∧ looks j (c, true) ∧ yes j c = false := by
  rw [rule.anew_iff]
  constructor
  · intro all m n c lt look here look' now held none_
    simpa using all m n (c, true) lt look here look' now held (by simpa using none_)
  · rintro all m n ⟨c, _ | _⟩ lt look here look' now held none_
    · exact absurd look (only_yes m c)
    · simpa using all m n c lt look here look' now held (by simpa using none_)

/-- So it is if **somebody looks whenever the question has other answers**. -/
theorem AsksAtLooks.anew_of_looks (rule : AsksAtLooks holds answers fired looks)
    (looked : ∀ j c, holds j c.1 → answers j c.1 ≠ c.2 → looks j c) : Anew (holdsWith holds answers) fired looks :=
  rule.anew_iff.mpr fun _ _ c _ _ _ _ _ held ⟨j, after, before, other⟩ =>
    ⟨j, after, before, looked j c (held j after before) other, other⟩

end Asked

/-! ## What the question has read -/

section Read

variable {Thing : Type u} {Answers : Type v} (fits : Thing → Bool) (asks : Multiset Thing → Answers)

/-- **The question reads only what fits**: wherever the same things fit, it has the same answers. -/
def ReadsOnly : Prop :=
  ∀ M M' : Multiset Thing, M.filter (fits · = true) = M'.filter (fits · = true) → asks M = asks M'

/-- **The answers show all that the question has read**: wherever it has the answers `a`, the same things fit. -/
def Shows (a : Answers) : Prop :=
  ∀ M M' : Multiset Thing, asks M = a → asks M' = a → M.filter (fits · = true) = M'.filter (fits · = true)

/-- **More things don't change the answers `a`.** -/
def Stays (a : Answers) : Prop := ∀ M M' : Multiset Thing, M ≤ M' → asks M = a → asks M' = a

/-- **The step touches what the question reads**: of what fits it takes something else than it makes. -/
def Journal.Touched (J : Journal Thing) (k : ℕ) : Prop :=
  (J.step k).take.filter (fits · = true) ≠ (J.step k).make.filter (fits · = true)

variable {fits asks} (J : Journal Thing) {m n : ℕ} {a : Answers}

theorem Journal.next_filter (k : ℕ) :
    (J.store (k + 1)).filter (fits · = true) + (J.step k).take.filter (fits · = true) =
      (J.store k).filter (fits · = true) + (J.step k).make.filter (fits · = true) := by
  rw [← Multiset.filter_add, ← Multiset.filter_add, J.next]

theorem Journal.touched_iff {k : ℕ} : J.Touched fits k ↔
    (J.store (k + 1)).filter (fits · = true) ≠ (J.store k).filter (fits · = true) := by
  have next := J.next_filter (fits := fits) k
  refine not_congr ⟨fun same => ?_, fun same => ?_⟩
  · rw [same] at next
    exact add_right_cancel next
  · rw [same] at next
    exact add_left_cancel next

/-- **As long as nobody touches what it has read, it needn't be asked again.** -/
theorem untouched (reads : ReadsOnly fits asks) (quiet : ∀ k, m ≤ k → k < n → ¬ J.Touched fits k) {j : ℕ}
    (from_ : m ≤ j) (upTo : j ≤ n) : asks (J.store j) = asks (J.store m) := by
  have same : ∀ j, m ≤ j → j ≤ n → (J.store j).filter (fits · = true) = (J.store m).filter (fits · = true) := by
    intro j from_
    induction j, from_ using Nat.le_induction with
    | base => exact fun _ => rfl
    | succ j from_ ih =>
      intro upTo
      exact (not_not.mp (mt J.touched_iff.mpr (quiet j from_ (by omega)))).trans (ih (by omega))
  exact reads _ _ (same j from_ upTo)

/-- **If the answers show all that it has read, a touch is an end.** Then nobody has to look in between: the question
has had other answers since the moment `m` exactly if a step since then has touched what it reads. -/
theorem shown_ended_iff (reads : ReadsOnly fits asks) (shown : Shows fits asks a) (here : asks (J.store m) = a) :
    EndedSince (fun n a => asks (J.store n) = a) m n a ↔ ∃ k, m ≤ k ∧ k < n ∧ J.Touched fits k := by
  classical
  constructor
  · rintro ⟨j, after, upTo, ends⟩
    by_contra quiet
    push Not at quiet
    exact ends ((untouched J reads quiet after.le upTo).trans here)
  · intro some_
    obtain ⟨from_, before, touched⟩ := Nat.find_spec some_
    have first : asks (J.store (Nat.find some_)) = a := (untouched J reads (n := Nat.find some_)
      (fun k from_' less touched' => Nat.find_min some_ less ⟨from_', by omega, touched'⟩) from_ le_rfl).trans here
    exact ⟨Nat.find some_ + 1, by omega, before, fun again => J.touched_iff.mp touched (shown _ _ again first)⟩

variable [DecidableEq Thing] in
/-- **Such a question is a collection**, or an exclusion if it has read nothing: it has these answers exactly while the
things that it has read are all that fit. -/
theorem shown_is_collection (reads : ReadsOnly fits asks) {found : Multiset Thing}
    (shown : Shows fits asks (asks found)) (fit : ∀ x ∈ found, fits x = true) {M : Multiset Thing} :
    asks M = asks found ↔ (collection fits found).Enabled M := by
  rw [collection_iff fit]
  have all : found.filter (fits · = true) = found := Multiset.filter_eq_self.mpr fit
  exact ⟨fun same => (shown M found same rfl).trans all, fun same => reads M found (same.trans all.symm)⟩

/-- **A question that has one answer for each thing that fits.** -/
def oneForEach {Answer : Type w} (fits : Thing → Bool) (tells : Thing → Answer) (M : Multiset Thing) :
    Multiset Answer := (M.filter (fits · = true)).map tells

theorem oneForEach_reads {Answer : Type w} (tells : Thing → Answer) : ReadsOnly fits (oneForEach fits tells) :=
  fun _ _ same => congrArg (Multiset.map tells) same

/-- **It shows all that it has read if it tells the things apart.** -/
theorem oneForEach_shows {Answer : Type w} {tells : Thing → Answer}
    (apart : ∀ x y, fits x = true → fits y = true → tells x = tells y → x = y) (a : Multiset Answer) :
    Shows fits (oneForEach fits tells) a := by
  classical
  have back : ∀ M : Multiset Thing, ∀ x ∈ M.filter (fits · = true),
      Multiset.count x (M.filter (fits · = true)) = Multiset.count (tells x) (oneForEach fits tells M) := by
    intro M x member
    have fit := (Multiset.mem_filter.mp member).2
    rw [oneForEach, Multiset.count_map, ← Multiset.countP_eq_card_filter, Multiset.count]
    exact Multiset.countP_congr rfl fun y member' => propext
      ⟨congrArg tells, fun same => apart x y fit (Multiset.mem_filter.mp member').2 same⟩
  have less : ∀ M M' : Multiset Thing, oneForEach fits tells M = oneForEach fits tells M' →
      M.filter (fits · = true) ≤ M'.filter (fits · = true) := by
    intro M M' same
    refine Multiset.le_iff_count.mpr fun x => ?_
    by_cases member : x ∈ M.filter (fits · = true)
    · have found : tells x ∈ oneForEach fits tells M' := same ▸ Multiset.mem_map_of_mem tells member
      obtain ⟨y, member', eq⟩ := Multiset.mem_map.mp found
      obtain rfl := apart y x (Multiset.mem_filter.mp member').2 (Multiset.mem_filter.mp member).2 eq
      rw [back M y member, back M' y member', same]
    · rw [Multiset.count_eq_zero_of_notMem member]
      exact Nat.zero_le _
  exact fun M M' here here' => le_antisymm (less M M' (here.trans here'.symm)) (less M' M (here'.trans here.symm))

/-- **And in any case that there was nothing.** -/
theorem oneForEach_shows_none {Answer : Type w} (tells : Thing → Answer) : Shows fits (oneForEach fits tells) 0 :=
  fun _ _ none none' => (Multiset.map_eq_zero.mp none).trans (Multiset.map_eq_zero.mp none').symm

/-- **If more things don't change the answers**, they stand as long as nothing goes that the question has read. So a
question that only needs something to be there still has an answer that fits. -/
theorem stays_while_none_goes (reads : ReadsOnly fits asks) (stays : Stays asks a) (here : asks (J.store m) = a)
    (none : ∀ k, m ≤ k → k < n → (J.step k).take.filter (fits · = true) = 0) :
    ¬ EndedSince (fun n a => asks (J.store n) = a) m n a := by
  rintro ⟨j, after, upTo, ends⟩
  have grown : ∀ j, m ≤ j → j ≤ n → (J.store m).filter (fits · = true) ≤ (J.store j).filter (fits · = true) := by
    intro j from_
    induction j, from_ using Nat.le_induction with
    | base => exact fun _ => le_rfl
    | succ j from_ ih =>
      intro upTo
      have next := J.next_filter (fits := fits) j
      rw [none j from_ (by omega), add_zero] at next
      exact (ih (by omega)).trans (next ▸ Multiset.le_add_right _ _)
  have twice : ∀ M : Multiset Thing, asks (M.filter (fits · = true)) = asks M := fun M =>
    reads _ _ (by simp [Multiset.filter_filter])
  refine ends ((twice _).symm.trans (stays _ _ (grown j after.le upTo) ((twice _).trans here)))

end Read

/-! ## Rules that are exact, whoever looks -/

section Exactly

variable {Thing : Type u} [DecidableEq Thing] {Answers : Type v} (J : Journal Thing) {ρ : Rule Thing}
  {fits : Thing → Bool} {asks : Rule (Thing × ℕ) → Multiset Thing → Answers}
  {fired looks : ℕ → Rule (Thing × ℕ) × Answers → Prop}

/-- **A choice with a question whose answers show all that it has read** needs no look in between either. Of a firing
with it the rule keeps whether something has come since then that has to be absent, and whether something was touched
that the question has read. -/
theorem by_touches {c : Rule (Thing × ℕ) × Answers} (numbers : Numbers ρ c.1) (reads : ReadsOnly fits (asks c.1))
    (shown : Shows fits (asks c.1) c.2) :
    (∀ n, fired n c ↔ looks n c ∧ holdsWith J.numbered.holds (fun n c => asks c (J.store n)) n c ∧
      ∀ m < n, fired m c → ∃ k, m ≤ k ∧ k < n ∧
        ((∃ x ∈ (J.step k).make, ρ.closed x = true) ∨ J.Touched fits k)) ↔
      ∀ n, fired n c ↔ firings (holdsWith J.numbered.holds fun n c => asks c (J.store n)) looks n c := by
  refine decides_rightly fun m n _ here now => ?_
  have parts : EndedSince (holdsWith J.numbered.holds fun n c => asks c (J.store n)) m n c ↔
      EndedSince J.numbered.holds m n c.1 ∨ EndedSince (fun n a => asks c.1 (J.store n) = a) m n c.2 :=
    ended_and (holds := fun n (c : Rule (Thing × ℕ) × Answers) => J.numbered.holds n c.1)
      (holds' := fun n c => asks c.1 (J.store n) = c.2)
  rw [parts, numbered_ended_iff J numbers here.1 now.1, shown_ended_iff J reads shown here.2, ← exists_or]
  exact exists_congr fun k => by rw [← and_or_left, ← and_or_left]

end Exactly

/-! ## A firing is judged as a read is -/

section Judged

variable {Thing : Type u} [DecidableEq Thing]

/-- The journal as a judge of reads sees it (`StandingAnswers.Reads`): all changes are alike to him. -/
def Journal.entries (J : Journal Thing) (n : ℕ) : List (Made (Rule Thing) Unit) :=
  (List.range n).map fun k => ⟨J.step k, none⟩

/-- **A firing is a read of its choice**, and what meets it is a step that makes something that has to be absent. -/
def asRead : Reads (Rule Thing) Unit (Rule Thing) Unit :=
  Reads.plain (fun _ => ()) fun σ ρ => decide (σ.make.countP (ρ.closed · = true) ≠ 0)

/-- **The choice has ended since the firing exactly if that read has fallen.** So one judge can serve for both. Judged
in steps, he goes through each entry of the journal once for each firing (`StandingAnswers.same_verdicts`,
`StandingAnswers.looks_once`). -/
theorem Journal.Fresh.stands_iff {J : Journal Thing} (fresh : J.Fresh) {m n : ℕ} {ρ : Rule Thing}
    (here : J.holds m ρ) (now : J.holds n ρ) :
    asRead.Stands (J.entries n) ρ m () ↔ ¬ EndedSince J.holds m n ρ := by
  rw [asRead, Reads.plain_stands_iff, or_iff_right, fresh.ended_iff_came here now]
  · have entries : (J.entries n).drop m = (List.range' m (n - m)).map fun k => ⟨J.step k, none⟩ := by
      rw [Journal.entries, List.range_eq_range', ← List.map_drop, List.drop_range']
      simp
    rw [entries]
    constructor
    · rintro quiet ⟨k, from_, before, x, made, closed⟩
      have := quiet _ (List.mem_map.mpr ⟨k, List.mem_range'_1.mpr ⟨from_, by omega⟩, rfl⟩)
      simp only [decide_eq_false_iff_not, not_not, Multiset.countP_eq_zero] at this
      exact this x made closed
    · intro none entry member
      obtain ⟨k, inside, rfl⟩ := List.mem_map.mp member
      obtain ⟨from_, before⟩ := List.mem_range'_1.mp inside
      simp only [decide_eq_false_iff_not, not_not, Multiset.countP_eq_zero]
      exact fun x made closed => none ⟨k, from_, by omega, x, made, closed⟩
  · rintro ⟨made, member, own, _⟩
    obtain ⟨σ, _, rfl⟩ := List.mem_map.mp member
    cases own

end Judged

/-! ## What happens otherwise -/

namespace Controls

/-- `2` comes, and then `1` goes. -/
def overlap : Journal ℕ where
  store n := if n = 0 then {1} else if n = 1 then {1, 2} else {2}
  step n := if n = 0 then ⟨0, 0, {2}, fun _ => false⟩ else if n = 1 then ⟨{1}, 0, 0, fun _ => false⟩ else idle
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

/-- `1` goes, and then `2` comes. -/
def gap : Journal ℕ where
  store n := if n = 0 then {1} else if n = 1 then 0 else {2}
  step n := if n = 0 then ⟨{1}, 0, 0, fun _ => false⟩ else if n = 1 then ⟨0, 0, {2}, fun _ => false⟩ else idle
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

/-- Is anything there? -/
def anything (M : Multiset ℕ) : Bool := decide (M ≠ 0)

/-- More things don't change a yes, but it doesn't show what was read. -/
theorem anything_stays : ReadsOnly (fun _ => true) anything ∧ Stays anything true ∧
    ¬ Shows (fun _ => true) anything true ∧ Shows (fun _ => true) anything false := by
  refine ⟨fun M M' same => ?_, fun M M' le some_ => ?_, fun shown => ?_, fun M M' none none' => ?_⟩
  · simpa [Multiset.filter_true] using congrArg anything same
  · simp only [anything, ne_eq, decide_not, Bool.not_eq_true', decide_eq_false_iff_not] at some_ ⊢
    exact fun none => some_ (Multiset.le_zero.mp (none ▸ le))
  · exact absurd (shown {1} {2} (by decide) (by decide)) (by decide)
  · simp only [anything, ne_eq, decide_not, Bool.not_eq_false', decide_eq_true_eq] at none none'
    rw [none, none']

/-- **A question that only counts** doesn't show which things there are. If a `2` comes in the place of a `1`, it has
the same answers. -/
theorem only_counted : ¬ Shows (fun _ => true) (oneForEach (fun _ => true) fun _ : ℕ => ()) {()} := fun shown =>
  absurd (shown {1} {2} (by decide) (by decide)) (by decide)

/-- **What came and what went doesn't tell whether a question has had other answers.** In both courses the same is there
at both looks, and the same has come and gone in between. In the first there was always something there, and in the
second there wasn't. -/
theorem order_decides : overlap.store 0 = gap.store 0 ∧ overlap.store 2 = gap.store 2 ∧
    (overlap.step 0).make + (overlap.step 1).make = (gap.step 0).make + (gap.step 1).make ∧
    (overlap.step 0).take + (overlap.step 1).take = (gap.step 0).take + (gap.step 1).take ∧
    ¬ EndedSince (fun n a => anything (overlap.store n) = a) 0 2 true ∧
    EndedSince (fun n a => anything (gap.store n) = a) 0 2 true := by
  refine ⟨rfl, rfl, by decide, by decide, fun ⟨j, after, upTo, ends⟩ => ?_, ⟨1, by decide, by decide, by decide⟩⟩
  rcases (show j = 1 ∨ j = 2 by omega) with rfl | rfl
  · exact ends (by decide)
  · exact ends (by decide)

/-- **Who watches only a part of what the question reads** misses that it has other answers. Nobody touches a `5`. -/
theorem reads_more : ¬ ReadsOnly (fun x => decide (x = 5)) anything ∧
    (∀ k, ¬ gap.Touched (fun x => decide (x = 5)) k) ∧ anything (gap.store 0) = true ∧
      anything (gap.store 1) = false := by
  refine ⟨fun reads => absurd (reads {1} 0 (by decide)) (by decide), fun k => ?_, by decide, by decide⟩
  rcases k with _ | _ | k
  · exact not_not.mpr (by decide)
  · exact not_not.mpr (by decide)
  · exact not_not.mpr rfl

/-- **If nobody looks when the question has other answers**, the rule that asks at its looks fires once, and the rule
that knows all fires twice. -/
theorem nobody_asked {fired : ℕ → Unit × Bool → Prop}
    (rule : AsksAtLooks (fun _ _ => True) (fun n _ => anything (gap.store n)) fired fun n _ => n = 0 ∨ n = 2) :
    fired 0 ((), true) ∧ ¬ fired 2 ((), true) ∧ firings (holdsWith (fun _ _ => True) fun n _ => anything (gap.store n))
      (fun n _ => n = 0 ∨ n = 2) 2 ((), true) := by
  have first : fired 0 ((), true) :=
    (rule 0 ((), true)).mpr ⟨.inl rfl, ⟨trivial, by decide⟩, fun m before => absurd before (Nat.not_lt_zero m)⟩
  refine ⟨first, fun again => ?_, .inr rfl, ⟨trivial, by decide⟩, fun m before _ here => ?_⟩
  · obtain ⟨j, after, upTo, ends | ⟨look, other⟩⟩ := ((rule 2 ((), true)).mp again).2.2 0 (by decide) first
    · exact ends trivial
    · rcases look with rfl | rfl
      · omega
      · exact other (by decide)
  · rcases (show m = 0 ∨ m = 1 by omega) with rfl | rfl
    · exact ⟨1, by decide, by decide, fun held => absurd held.2 (by decide)⟩
    · exact absurd here.2 (by decide)

/-- And if somebody looks then, it fires twice as well. -/
theorem somebody_asked {fired : ℕ → Unit × Bool → Prop}
    (rule : AsksAtLooks (fun _ _ => True) (fun n _ => anything (gap.store n)) fired fun _ _ => True) :
    fired 0 ((), true) ∧ fired 2 ((), true) :=
  ⟨(rule 0 ((), true)).mpr ⟨trivial, ⟨trivial, by decide⟩, fun m before => absurd before (Nat.not_lt_zero m)⟩,
    (rule 2 ((), true)).mpr ⟨trivial, ⟨trivial, by decide⟩, fun m before fires => ⟨1, by
      rcases (show m = 0 ∨ m = 1 by omega) with rfl | rfl
      · decide
      · exact absurd ((rule 1 ((), true)).mp fires).2.1.2 (by decide), by decide, .inr ⟨trivial, by decide⟩⟩⟩⟩

/-- **A question that has another answer each time it is asked** would give the rule something new at each look if the
answer belonged to the choice. If only this does, whether there is one, the rule fires once. -/
theorem what_counts (n : ℕ) :
    firings (holdsWith (fun _ (_ : Unit) => True) fun n _ => n) (fun _ _ => True) n ((), n) ∧
      (firings (holdsWith (fun _ (_ : Unit) => True) fun n _ => (some n).isSome) (fun _ _ => True) n ((), true) ↔
        n = 0) := by
  refine ⟨⟨trivial, ⟨trivial, rfl⟩, fun _ before _ here => absurd here.2 (Nat.ne_of_lt before)⟩, ?_, ?_⟩
  · rintro ⟨_, _, first⟩
    by_contra later
    obtain ⟨_, _, _, ends⟩ := first 0 (Nat.pos_of_ne_zero later) trivial ⟨trivial, rfl⟩
    exact ends ⟨trivial, rfl⟩
  · rintro rfl
    exact ⟨trivial, ⟨trivial, rfl⟩, fun m before => absurd before (Nat.not_lt_zero m)⟩

end Controls

#print axioms AsksAtLooks.fires_rightly
#print axioms AsksAtLooks.anew_iff
#print axioms AsksAtLooks.anew_iff_yes
#print axioms AsksAtLooks.anew_of_looks
#print axioms untouched
#print axioms shown_ended_iff
#print axioms shown_is_collection
#print axioms oneForEach_shows
#print axioms oneForEach_shows_none
#print axioms stays_while_none_goes
#print axioms by_touches
#print axioms Journal.Fresh.stands_iff
#print axioms Controls.anything_stays
#print axioms Controls.only_counted
#print axioms Controls.order_decides
#print axioms Controls.reads_more
#print axioms Controls.nobody_asked
#print axioms Controls.somebody_asked
#print axioms Controls.what_counts

end Mettapedia.GSLT.Coordination.InteractionLaws.HoldingAnew
