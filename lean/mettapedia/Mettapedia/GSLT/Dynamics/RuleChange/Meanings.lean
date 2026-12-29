module

public import Mettapedia.GSLT.Dynamics.RuleChange.OpenFacts

/-!
# Facts that a new rule takes for something else

A fact doesn't say what it means. The rule that makes it means something by it, and the rule that takes it takes it for
something: a number may be "asked so far" for the one and "may still be asked" for the other. Within one version of a
program somebody has seen to it that the two agree. After a change, facts of the old rules lie before the new ones.
Nothing gets stuck then, and no fact is left lying. It just goes on, wrongly (`Controls.counts_the_wrong_way`).

`Meanings` says of each rule what it means by a fact that it makes, and what it takes a fact for. The rules of a theory
understand each other if what one writes, each that takes it reads as it was meant (`Understands`).

## What has to be checked

Suppose that this holds among the old rules, and among the new ones. Then across the change there is something to check
only for the **pairs of a removed writer and an added reader** (`understands_across_iff`). No test of the old version
contains such a pair, and no test of the new one does.

* If all these pairs agree, no fact is ever taken for something that it wasn't meant to be, whenever the change comes
  (`never_misread`). This is `Book.never_after_running_iff` for meanings: the old invariant is "each fact was written by
  an old rule", the new one is "each fact is what the new rules take it for", and the first lies within the second.
* Nothing less is enough: it is so exactly if each such pair agrees about each fact that the writer does make in a run of
  the old theory (`never_misread_iff`). Otherwise the moment after that firing is a wrong moment for the change.

An old rule that still waits in the state (`WaitingRules`) reads what the new ones write. For it the pairs go the other
way round, too: an added writer, and a reader that is no longer in the program (`understands_waiting_iff`).

## What can be done

* **Convert** the facts when the change comes, so that each says to the new rules what it was meant to say
  (`converted_as_meant`). If the shared rules do with converted facts what they did with the old ones, the conversion is
  a map from the shared part into the new theory, in the place of the identity (`converting`).
* **Rename**: give the fact another name when its meaning changes. Then no added rule takes the old one. It is an orphan
  (`OpenFacts`), and that shows.
-/

@[expose] public section

set_option autoImplicit false

open CategoryTheory

namespace Mettapedia.GSLT.Dynamics.RuleChange

open Mettapedia.GSLT.IndexedOperational

universe u v w

/-- **What rules mean by facts**: what a rule means by a fact that it makes, and what it takes a fact for. -/
structure Meanings (Rule : Type u) (Fact : Type v) (Meaning : Type w) where
  writes : Rule → Fact → Meaning
  reads : Rule → Fact → Meaning

namespace Table

variable {Rule : Type u} {Fact : Type v} (table : Table Rule Fact)

/-- The rule `r` takes the fact `f`, in one of its ways to fire. -/
def Takes (r : Rule) (f : Fact) : Prop := ∃ takes makes, table r takes makes ∧ f ∈ takes

/-- The rule `r` makes the fact `f`, in one of its ways to fire. -/
def Makes (r : Rule) (f : Fact) : Prop := ∃ takes makes, table r takes makes ∧ f ∈ makes

end Table

namespace Meanings

variable {Rule : Type u} {Fact : Type v} {Meaning : Type w} (meanings : Meanings Rule Fact Meaning)
  (table : Table Rule Fact) {A B : Set Rule}

/-- **What the rules in `W` write, those in `R` read as it was meant.** -/
def Understands (W R : Set Rule) : Prop :=
  ∀ r ∈ W, ∀ r' ∈ R, ∀ f, table.Makes r f → table.Takes r' f → meanings.reads r' f = meanings.writes r f

variable {meanings table}

/-- **To check: a removed writer with an added reader.** Every other pair is in one of the two versions. -/
theorem understands_across_iff (c : Change A B) (old : meanings.Understands table A A)
    (new : meanings.Understands table B B) :
    meanings.Understands table A B ↔ meanings.Understands table c.removed c.added := by
  refine ⟨fun all r goes r' comes => all r goes.1 r' comes.1, fun check r inA r' inB => ?_⟩
  by_cases stays : r ∈ c.shared
  · exact new r (c.new stays) r' inB
  · by_cases stays' : r' ∈ c.shared
    · exact old r inA r' (c.old stays')
    · exact check r ⟨inA, stays⟩ r' ⟨inB, stays'⟩

/-- **Old rules that still wait**, here `R`, read what the new ones write. To check: an added writer with a rule that
waits and is not in the new theory. -/
theorem understands_waiting_iff (c : Change A B) {R : Set Rule} (old : meanings.Understands table A R)
    (new : meanings.Understands table B B) :
    meanings.Understands table B R ↔ meanings.Understands table c.added (R \ B) := by
  refine ⟨fun all r comes r' waits => all r comes.1 r' waits.1, fun check r inB r' inR => ?_⟩
  by_cases stays : r ∈ c.shared
  · exact old r (c.old stays) r' inR
  · by_cases isNew : r' ∈ B
    · exact new r inB r' isNew
    · exact check r ⟨inB, stays⟩ r' ⟨inR, isNew⟩

/-! ## The facts with what was meant by them -/

variable (meanings table) in
/-- The same rules on facts that carry what was meant by them. A rule doesn't see that, and writes its own meaning on
what it makes. -/
def meant : Table Rule (Fact × Meaning) := fun r takes makes =>
  ∃ plain, table r (takes.map Prod.fst) plain ∧ makes = plain.map fun f => (f, meanings.writes r f)

/-- If a bag is mapped to a sum, it is a sum itself. -/
theorem split_of_map {α : Type*} {β : Type*} {f : α → β} {s : Multiset α} {a b : Multiset β} (same : s.map f = a + b) :
    ∃ a' b', a'.map f = a ∧ b'.map f = b ∧ s = a' + b' := by
  obtain ⟨a', b', first, second, rfl⟩ :=
    Multiset.rel_add_right.mp (Multiset.rel_map_left.mp (Multiset.rel_eq.mpr same))
  exact ⟨a', b', Multiset.rel_eq.mp (Multiset.rel_map_left.mpr first),
    Multiset.rel_eq.mp (Multiset.rel_map_left.mpr second), rfl⟩

/-- **What was meant takes no part in what happens**: each firing on plain facts is one on facts with meanings, and the
other way round. -/
theorem fires_iff_meant {r : Rule} {s : Multiset (Fact × Meaning)} {t : Multiset Fact} :
    table.book r (s.map Prod.fst) t ↔ ∃ t', (meanings.meant table).book r s t' ∧ t'.map Prod.fst = t := by
  constructor
  · rintro ⟨takes, makes, rest, row, same, rfl⟩
    obtain ⟨takes', rest', rfl, rfl, rfl⟩ := split_of_map same
    refine ⟨makes.map (fun f => (f, meanings.writes r f)) + rest', ⟨takes', _, rest', ⟨makes, row, rfl⟩, rfl, rfl⟩, ?_⟩
    simp
  · rintro ⟨_, ⟨takes, _, rest, ⟨makes, row, rfl⟩, rfl, rfl⟩, rfl⟩
    exact ⟨takes.map Prod.fst, makes, rest.map Prod.fst, row, by simp, by simp⟩

variable (meanings table) in
/-- **Each fact is what the rules in `B` take it for**, those that can take it at all. -/
def AsMeant (B : Set Rule) (s : Multiset (Fact × Meaning)) : Prop :=
  ∀ p ∈ s, ∀ r ∈ B, table.Takes r p.1 → meanings.reads r p.1 = p.2

variable (meanings table) in
/-- Each fact was written by a rule of `A`. -/
def WrittenBy (A : Set Rule) (s : Multiset (Fact × Meaning)) : Prop :=
  ∀ p ∈ s, ∃ r ∈ A, table.Makes r p.1 ∧ p.2 = meanings.writes r p.1

theorem written_stays : (meanings.meant table).book.Keeps A (meanings.WrittenBy table A) := by
  refine Table.keeps_iff.mpr ?_
  rintro r inA takes _ ⟨makes, row, rfl⟩ rest before p there
  rcases Multiset.mem_add.mp there with made | beside
  · obtain ⟨f, inMakes, rfl⟩ := Multiset.mem_map.mp made
    exact ⟨r, inA, ⟨_, _, row, inMakes⟩, rfl⟩
  · exact before p (Multiset.mem_add.mpr (.inr beside))

theorem asMeant_stays (new : meanings.Understands table B B) :
    (meanings.meant table).book.Keeps B (meanings.AsMeant table B) := by
  refine Table.keeps_iff.mpr ?_
  rintro r inB takes _ ⟨makes, row, rfl⟩ rest before p there r' inB' takes'
  rcases Multiset.mem_add.mp there with made | beside
  · obtain ⟨f, inMakes, rfl⟩ := Multiset.mem_map.mp made
    exact new r inB r' inB' f ⟨_, _, row, inMakes⟩ takes'
  · exact before p (Multiset.mem_add.mpr (.inr beside)) r' inB' takes'

/-- **No fact is ever taken for something that it wasn't meant to be, whenever the change comes**, if the new rules read
what the old ones write as it is meant. At the start each fact was written by an old rule. -/
theorem never_misread (across : meanings.Understands table A B) (new : meanings.Understands table B B)
    {s : Multiset (Fact × Meaning)} (start : meanings.WrittenBy table A s) :
    ∀ m, (meanings.meant table).book.Reach A s m →
      (meanings.meant table).book.Never B (fun t => ¬ meanings.AsMeant table B t) m :=
  Book.never_after_running_iff.mpr ⟨meanings.WrittenBy table A, meanings.AsMeant table B, start, written_stays,
    fun _ written p there r inB takes => by
      obtain ⟨r', inA, makes, same⟩ := written p there
      exact (across r' inA r inB p.1 makes takes).trans same.symm,
    asMeant_stays new, fun _ asMeant => not_not.mpr asMeant⟩

/-- **Nothing less is enough**: each pair of a removed writer and an added reader has to agree about each fact that the
writer makes in a run of the old theory. -/
theorem never_misread_iff (c : Change A B) (old : meanings.Understands table A A) (new : meanings.Understands table B B)
    {s : Multiset (Fact × Meaning)} (start : meanings.AsMeant table B s) :
    (∀ m, (meanings.meant table).book.Reach A s m →
      (meanings.meant table).book.Never B (fun t => ¬ meanings.AsMeant table B t) m) ↔
      ∀ r ∈ c.removed, ∀ takes makes rest, table r (takes.map Prod.fst) makes →
        (meanings.meant table).book.Reach A s (takes + rest) →
          ∀ f ∈ makes, ∀ r' ∈ c.added, table.Takes r' f → meanings.reads r' f = meanings.writes r f := by
  refine (Book.kept_whenever_iff (asMeant_stays new)).trans ⟨?_, ?_⟩
  · intro never r goes takes makes rest row run f made r' comes takes'
    exact not_not.mp (never _ (run.tail ⟨r, goes.1, takes, _, rest, ⟨makes, row, rfl⟩, rfl, rfl⟩))
      (f, meanings.writes r f) (Multiset.mem_add.mpr (.inl (Multiset.mem_map_of_mem _ made))) r' comes.1 takes'
  · intro agree t run
    refine not_not.mpr ?_
    induction run with
    | refl => exact start
    | tail run step ih =>
        obtain ⟨r, inA, takes, _, rest, ⟨makes, row, rfl⟩, rfl, rfl⟩ := step
        intro p there r' inB takes'
        rcases Multiset.mem_add.mp there with made | beside
        · obtain ⟨f, inMakes, rfl⟩ := Multiset.mem_map.mp made
          by_cases stays : r ∈ c.shared
          · exact new r (c.new stays) r' inB f ⟨_, _, row, inMakes⟩ takes'
          · by_cases stays' : r' ∈ c.shared
            · exact old r inA r' (c.old stays') f ⟨_, _, row, inMakes⟩ takes'
            · exact agree r ⟨inA, stays⟩ takes makes rest row run f inMakes r' ⟨inB, stays'⟩ takes'
        · exact ih p (Multiset.mem_add.mpr (.inr beside)) r' inB takes'

/-! ## Converted facts -/

/-- **Converted facts are as they were meant**, if the conversion gives for each fact of an old rule one that says the
same to the new ones. -/
theorem converted_as_meant (convert : Fact → Fact)
    (faithful : ∀ r ∈ A, ∀ f, table.Makes r f → ∀ r' ∈ B, table.Takes r' (convert f) →
      meanings.reads r' (convert f) = meanings.writes r f)
    {s : Multiset (Fact × Meaning)} (written : meanings.WrittenBy table A s) :
    meanings.AsMeant table B (s.map (Prod.map convert id)) := by
  rintro _ there r' inB takes
  obtain ⟨p, inS, rfl⟩ := Multiset.mem_map.mp there
  obtain ⟨r, inA, makes, same⟩ := written p inS
  exact (faithful r inA p.1 makes r' inB takes).trans same.symm

end Meanings

/-- **A change with a conversion of the facts**: a pair of maps out of the shared part, the second one converts. For that
the shared rules have to do with converted facts what they did with the old ones. -/
def Table.converting {Rule : Type u} {Fact : Type v} (table : Table Rule Fact) {A B : Set Rule} (c : Change A B)
    (convert : Fact → Fact) (respects : ∀ r ∈ c.shared, ∀ takes makes, table r takes makes →
      table r (takes.map convert) (makes.map convert)) : Span ⊤ ⊤ (table.book.theory A) (table.book.theory B) where
  apex := table.book.theory c.shared
  l := table.book.incl c.old
  r := ⟨Multiset.map convert, congrArg _, fun {_ _} ⟨r, stays, takes, makes, rest, row, before, after⟩ =>
    ⟨r, c.new stays, _, _, rest.map convert, respects r stays takes makes row,
      before ▸ Multiset.map_add convert takes rest, after ▸ Multiset.map_add convert makes rest⟩⟩
  wl := trivial
  wr := trivial

/-! ## Example: a number that is counted up, and one that is counted down -/

namespace Meanings.Controls

/-- Both versions may ask ten times, and count. -/
inductive Name
  /-- The old version asks, and the number says how often it has asked. -/
  | countUp
  /-- The new version asks, and the number says how often it may still ask. -/
  | countDown
  deriving DecidableEq

/-- The only fact is a number. -/
inductive Row : Name → Multiset ℕ → Multiset ℕ → Prop
  | countUp (n) : Row .countUp {n} {n + 1}
  | countDown (n) : Row .countDown {n + 1} {n}

abbrev counter : Book Name (Multiset ℕ) := Table.book Row

/-- What a number says: how often may still be asked. -/
def budget : Meanings Name ℕ ℕ where
  writes | .countUp, n => 10 - n | .countDown, n => n
  reads | .countUp, n => 10 - n | .countDown, n => n

/-- **Each version understands itself, and the new one doesn't understand the old one.** -/
theorem each_alone : budget.Understands Row {.countUp} {.countUp} ∧ budget.Understands Row {.countDown} {.countDown} ∧
    ¬ budget.Understands Row {.countUp} {.countDown} := by
  refine ⟨?_, ?_, fun across => ?_⟩
  · rintro _ rfl _ rfl f - -
    rfl
  · rintro _ rfl _ rfl f - -
    rfl
  · exact absurd (across .countUp rfl .countDown rfl 1 ⟨_, _, .countUp 0, by simp⟩ ⟨_, _, .countDown 0, by simp⟩)
      (by simp [budget])

/-- The new version can ask `k` times exactly if the number is no smaller. -/
theorem asks_iff {n k : ℕ} : (∃ t, counter.Along (List.replicate k .countDown) {n} t) ↔ k ≤ n := by
  induction k generalizing n with
  | zero => exact ⟨fun _ => Nat.zero_le n, fun _ => ⟨{n}, rfl⟩⟩
  | succ k ih =>
      constructor
      · rintro ⟨t, m, ⟨_, _, rest, row, same, rfl⟩, run⟩
        cases row with
        | countDown n' =>
            have none : rest = 0 := by simpa using congrArg Multiset.card same
            subst none
            obtain rfl : n = n' + 1 := by simpa using same
            exact Nat.succ_le_succ (ih.mp ⟨t, by simpa using run⟩)
      · intro le
        obtain ⟨n', rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by omega⟩
        obtain ⟨t, run⟩ := ih.mpr (Nat.le_of_succ_le_succ le)
        exact ⟨t, {n'}, ⟨_, _, 0, .countDown n', by simp, by simp⟩, run⟩

/-- **It goes on, wrongly.** The old version has asked `n` times. After the change the new one can ask `n` times more:
the more was asked, the more may be asked, and if nothing was asked yet it may not ask at all. With the number converted
it can ask as often as is left. -/
theorem counts_the_wrong_way (n : ℕ) : counter.Along (List.replicate n .countUp) {0} {n} ∧
    (∀ k, (∃ t, counter.Along (List.replicate k .countDown) {n} t) ↔ k ≤ n) ∧
      ∀ k, (∃ t, counter.Along (List.replicate k .countDown) (({n} : Multiset ℕ).map (10 - ·)) t) ↔ k ≤ 10 - n := by
  refine ⟨?_, fun k => asks_iff, fun k => by simpa using asks_iff⟩
  have up : ∀ n m, counter.Along (List.replicate n .countUp) {m} {m + n} := by
    intro n
    induction n with
    | zero => exact fun m => rfl
    | succ n ih =>
        intro m
        have rest := ih (m + 1)
        rw [Nat.add_right_comm, Nat.add_assoc] at rest
        exact ⟨{m + 1}, ⟨_, _, 0, .countUp m, by simp, by simp⟩, rest⟩
  simpa using up n 0

/-- The conversion is faithful: each number says to the new version what it said to the old one. -/
theorem converted {s : Multiset (ℕ × ℕ)} (written : budget.WrittenBy Row {.countUp} s) :
    budget.AsMeant Row {.countDown} (s.map (Prod.map (10 - ·) id)) :=
  converted_as_meant _ (by rintro _ rfl f - _ rfl -; rfl) written

end Meanings.Controls

#print axioms Meanings.understands_across_iff
#print axioms Meanings.fires_iff_meant
#print axioms Meanings.never_misread
#print axioms Meanings.never_misread_iff
#print axioms Meanings.converted_as_meant
#print axioms Meanings.Controls.counts_the_wrong_way

end Mettapedia.GSLT.Dynamics.RuleChange
