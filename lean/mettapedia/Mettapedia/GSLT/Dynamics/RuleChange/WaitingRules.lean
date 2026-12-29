module

public import Mettapedia.GSLT.Dynamics.RuleChange.Meanings

/-!
# Old rules that still wait when the program changes

In some systems a rule can lie in the state itself. Somebody puts it there, it waits until everything that it takes is
there, fires once, and is gone. "When the answer comes, note it" is such a rule. A change of the program does not reach
it: it is a fact among the facts, and goes on waiting, and it was written for the old program. What must hold of it
under the new one?

Here a program is a theory as before, and `waits r` is the fact that the rule `r` lies in the state and waits. So each
rule comes twice (`Waking`): as a rule of the program, and as one that waits. The second one takes the fact `waits r`
along when it fires. A change of the program leaves all of the second kind in force (`withWaiting`).

## A rule that waits has not been removed yet

**The theory in force is the new program together with the rules that wait** (`keeps_waiting_iff`). So this is what has
to be asked about an old rule that still waits:

* **Does it keep what is promised?** For an invariant of the old system there is nothing to ask, the rule kept it before
  and does so now: among all that is in force the rules that wait are shared rules (`Change.waiting`,
  `never_after_waiting`). But an invariant that is new with the new program has to be checked for each old rule that may
  wait, as if it were a new rule, and nothing less is enough (`keeps_old_ones_iff`). To check the new program, however
  well, says nothing about them (`WaitingControls.old_rule_breaks_it`).
* **Does what it waits for still come?** If only removed rules made it, the rule waits in vain and lies there for ever
  (`waits_for_ever`).
* **Does it read what the new rules write as it was meant, and does somebody read what it makes?** See
  `Meanings.understands_waiting_iff` and `Table.Orphan`.

## When it is over

Each of the old rules fires at most once. So the change comes to an end by itself, if nobody puts old rules there anew:
the rules that wait are a hand-over (`old_ones_handOver`). They fire at most as often as there were old ones waiting
(`Table.HandOver.firings_le`), and when none waits any more, only the new program is left (`Table.HandOver.can_go`).

Whoever will not wait for that can **withdraw** them: take them out of the state together with the change. Then none of
the three questions is left, but what they were waiting for may be an orphan now.

`WaitingInStores` connects this with the waiting rules of a store, where the program itself lies in the state.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Dynamics.RuleChange

universe u v

namespace Table

variable {Rule : Type u} {Fact : Type v} (table : Table Rule Fact) (waits : Rule → Fact)

/-- **Each rule comes twice.** `inl r` is the rule `r` of the program. `inr r` is the rule `r` that lies in the state and
waits: its firing takes the fact `waits r` along. -/
inductive Waking : Rule ⊕ Rule → Multiset Fact → Multiset Fact → Prop
  | program {r : Rule} {takes makes : Multiset Fact} : table r takes makes → Waking (.inl r) takes makes
  | waiting {r : Rule} {takes makes : Multiset Fact} : table r takes makes → Waking (.inr r) (waits r ::ₘ takes) makes

/-- The program `A`, and whatever waits. -/
def withWaiting (A : Set Rule) : Set (Rule ⊕ Rule) := Sum.inl '' A ∪ Set.range Sum.inr

/-- The rules with their waiting ones, as a book. -/
abbrev waking : Book (Rule ⊕ Rule) (Multiset Fact) := Table.book (Waking table waits)

variable {table waits} {A B W : Set Rule} {I J P : Multiset Fact → Prop} {s t : Multiset Fact}

variable (waits) in
/-- **The property `I` allows the rules in `W` to wait**, and no others, and says nothing more about what waits. -/
def Allows (W : Set Rule) (I : Multiset Fact → Prop) : Prop := ∀ r s, I (waits r ::ₘ s) ↔ r ∈ W ∧ I s

/-- **A rule that waits is a rule like the others.** Let `I` allow the rules in `W` to wait. The program `B` keeps it,
with whatever waits, exactly if all rules in `B` and `W` do. -/
theorem keeps_waiting_iff (allows : Allows waits W I) :
    (waking table waits).Keeps (withWaiting B) I ↔ table.book.Keeps (B ∪ W) I := by
  rw [Table.keeps_iff, Table.keeps_iff]
  constructor
  · rintro keeps r (inB | inW) takes makes row rest inside
    · exact keeps (.inl r) (.inl ⟨r, inB, rfl⟩) takes makes (.program row) rest inside
    · refine keeps (.inr r) (.inr ⟨r, rfl⟩) _ makes (.waiting row) rest ?_
      rw [Multiset.cons_add]
      exact (allows r _).mpr ⟨inW, inside⟩
  · rintro keeps _ (⟨r, inB, rfl⟩ | ⟨r, rfl⟩) _ makes row rest inside
    · cases row with
      | program row => exact keeps r (.inl inB) _ makes row rest inside
    · cases row with
      | waiting row =>
          rw [Multiset.cons_add] at inside
          obtain ⟨inW, inside⟩ := (allows r _).mp inside
          exact keeps r (.inr inW) _ makes row rest inside

/-- Such a property: one that doesn't look at the waiting rules, and that only rules of `W` wait. -/
theorem allows_of_blind (injective : Function.Injective waits) (blind : ∀ r s, J (waits r ::ₘ s) ↔ J s) :
    Allows waits W fun s => J s ∧ ∀ r, waits r ∈ s → r ∈ W := by
  intro r s
  simp only [blind]
  constructor
  · exact fun ⟨inside, all⟩ => ⟨all r (Multiset.mem_cons_self _ _), inside, fun r' there =>
      all r' (Multiset.mem_cons_of_mem there)⟩
  · rintro ⟨inW, inside, all⟩
    refine ⟨inside, fun r' there => ?_⟩
    rcases Multiset.mem_cons.mp there with same | there
    · exact injective same ▸ inW
    · exact all r' there

/-- **A change of the program is a change of the system in which all that waits stays.** -/
def _root_.Mettapedia.GSLT.Dynamics.RuleChange.Change.waiting (c : Change A B) :
    Change (withWaiting A) (withWaiting B) where
  shared := withWaiting c.shared
  old := Set.union_subset_union_left _ (Set.image_mono c.old)
  new := Set.union_subset_union_left _ (Set.image_mono c.new)

theorem waiting_added (c : Change A B) : c.waiting.added = Sum.inl '' c.added := by
  ext (r | r) <;> simp [Change.waiting, Change.added, withWaiting]

theorem waiting_removed (c : Change A B) : c.waiting.removed = Sum.inl '' c.removed := by
  ext (r | r) <;> simp [Change.waiting, Change.removed, withWaiting]

theorem keeps_program_iff : (waking table waits).Keeps (Sum.inl '' A) I ↔ table.book.Keeps A I := by
  rw [Table.keeps_iff, Table.keeps_iff]
  constructor
  · exact fun keeps r inA takes makes row => keeps _ ⟨r, inA, rfl⟩ takes makes (.program row)
  · rintro keeps _ ⟨r, inA, rfl⟩ _ makes row
    cases row with
    | program row => exact keeps r inA _ makes row

/-- **For an invariant of the old system there is nothing to check about rules that wait.** They kept it before the
change, as they do now. Only the added rules are looked at. -/
theorem never_after_waiting (c : Change A B) (old : (waking table waits).Keeps (withWaiting A) I)
    (added : table.book.Keeps c.added I) (start : I s) (excludes : ∀ t, I t → ¬ P t) :
    (waking table waits).Never (withWaiting B) P s :=
  Book.never_after c.waiting old (waiting_added c ▸ keeps_program_iff.mpr added) start excludes

/-- **For an invariant of the new program each old rule that may wait has to be checked**, and nothing less is enough. -/
theorem keeps_old_ones_iff (allows : Allows waits W I) (new : table.book.Keeps B I) :
    (waking table waits).Keeps (withWaiting B) I ↔ table.book.Keeps (W \ B) I := by
  refine (keeps_waiting_iff allows).trans ⟨fun keeps r isOld => keeps r (.inr isOld.1), ?_⟩
  rintro check r (inB | inW)
  · exact new r inB
  · by_cases inB : r ∈ B
    · exact new r inB
    · exact check r ⟨inW, inB⟩

/-- **A rule that waits in vain.** It needs a fact from `G`. None is there, and they don't come from elsewhere. If nobody
else takes the rule away, it lies there for ever. -/
theorem waits_for_ever {G : Set Fact} {r : Rule} (injective : Function.Injective waits)
    (needs : ∀ takes makes, table r takes makes → ∃ g ∈ takes, g ∈ G)
    (alone : ∀ r' takes makes, table r' takes makes → waits r ∉ takes)
    (siphon : Table.Siphon (Waking table waits) (withWaiting B) G) (there : waits r ∈ s) (empty : ∀ g ∈ s, g ∉ G)
    (run : (waking table waits).Reach (withWaiting B) s t) : waits r ∈ t := by
  refine Table.waits_in_vain siphon ?_ there empty run
  rintro _ - _ _ row taken -
  cases row with
  | @program r' _ _ row => exact absurd taken (alone r' _ _ row)
  | @waiting r' _ _ row =>
      obtain rfl : r = r' := injective ((Multiset.mem_cons.mp taken).resolve_right (alone r' _ _ row))
      obtain ⟨g, needed, inG⟩ := needs _ _ row
      exact ⟨g, Multiset.mem_cons_of_mem needed, inG⟩

open Classical in
variable (waits) in
/-- How many rules of `Old` wait. -/
noncomputable def waitingIn (Old : Set Rule) (f : Fact) : ℕ := if ∃ r ∈ Old, waits r = f then 1 else 0

/-- **The old rules that wait are a hand-over**, if no rule puts an old one there anew. `N` are the other rules that may
wait. -/
theorem old_ones_handOver {N Old : Set Rule}
    (noneAnew : ∀ r ∈ B ∪ N ∪ Old, ∀ takes makes, table r takes makes → ∀ r' ∈ Old, waits r' ∉ makes) :
    Table.HandOver (Waking table waits) (Sum.inl '' B ∪ Sum.inr '' N) (Sum.inr '' Old) (waitingIn waits Old) := by
  have nothing : ∀ r ∈ B ∪ N ∪ Old, ∀ takes makes, table r takes makes → total (waitingIn waits Old) makes = 0 := by
    intro r among takes makes row
    by_contra some
    obtain ⟨f, made, heavy⟩ := exists_of_total_pos (Nat.pos_of_ne_zero some)
    simp only [waitingIn] at heavy
    split at heavy
    next old =>
      obtain ⟨r', isOld, rfl⟩ := old
      exact noneAnew r among takes makes row r' isOld made
    next => exact absurd heavy (Nat.lt_irrefl 0)
  constructor
  · rintro _ ⟨r, isOld, rfl⟩ _ makes row
    cases row with
    | waiting row =>
        rw [nothing r (.inr isOld) _ makes row, total_cons]
        have one : waitingIn waits Old (waits r) = 1 := by simp [waitingIn]; exact ⟨r, isOld, rfl⟩
        omega
  · rintro _ (⟨r, inB, rfl⟩ | ⟨r, inN, rfl⟩) _ makes row
    · cases row with
      | program row => rw [nothing r (.inl (.inl inB)) _ makes row]; exact Nat.zero_le _
    · cases row with
      | waiting row => rw [nothing r (.inl (.inr inN)) _ makes row]; exact Nat.zero_le _

end Table

/-! ## Example: an old rule that files what nobody has checked -/

namespace Table.WaitingControls

inductive Name
  /-- The old program: somebody replies, and the answer is filed as it is. -/
  | reply | file
  /-- The new program: an answer is checked first, and then filed. -/
  | check | approve
  deriving DecidableEq

inductive Thing
  | question
  | answer
  | checked
  | filed (wasChecked : Bool)
  /-- The rule lies there and waits. -/
  | waits (r : Name)
  deriving DecidableEq

open Thing

inductive Row : Name → Multiset Thing → Multiset Thing → Prop
  | reply : Row .reply {question} {answer}
  | file : Row .file {answer} {filed false}
  | check : Row .check {answer} {checked}
  | approve : Row .approve {checked} {filed true}

/-- The new program. -/
def careful : Set Name := {.check, .approve}

/-- Nothing is filed that was not checked. -/
def AllChecked (s : Multiset Thing) : Prop := filed false ∉ s

/-- The new program keeps it. -/
theorem careful_keeps : (Table.book Row).Keeps careful AllChecked := by
  refine Table.keeps_iff.mpr fun r isNew takes makes row rest => ?_
  cases row <;> simp [careful, AllChecked] at isNew ⊢

/-- **But an old rule that waits breaks it.** If none waits, nothing is ever filed that was not checked. If `file` waits
for the answer, it can happen. -/
theorem old_rule_breaks_it :
    (waking Row waits).Never (withWaiting careful) (fun t => ¬ AllChecked t) {answer} ∧
      (waking Row waits).Can (withWaiting careful) (fun t => ¬ AllChecked t) {waits .file, answer} := by
  constructor
  · have allows : Allows waits ∅ fun s => AllChecked s ∧ ∀ r, waits r ∈ s → r ∈ (∅ : Set Name) :=
      allows_of_blind (fun _ _ same => by simpa using same) (fun r s => by simp [AllChecked])
    refine Book.never_of_keeps ((keeps_waiting_iff allows).mpr ?_) (by simp [AllChecked])
      fun t inside => not_not.mpr inside.1
    refine Table.keeps_iff.mpr fun r isNew takes makes row rest => ?_
    cases row <;> simp [careful, AllChecked] at isNew ⊢
  · exact ⟨{filed false}, .single ⟨.inr .file, .inr ⟨_, rfl⟩, _, _, 0, .waiting .file, by decide, by decide⟩,
      by simp [AllChecked]⟩

/-- **And it may wait in vain.** Nobody replies any more, so there will be no answer, and `file` lies there for ever. -/
theorem file_waits_for_ever {t : Multiset Thing}
    (run : (waking Row waits).Reach (withWaiting careful) {waits .file, question} t) : waits .file ∈ t := by
  refine waits_for_ever (G := {answer, waits .reply}) (r := .file) (fun _ _ same => by simpa using same) ?_ ?_ ?_
    (by simp) (by simp) run
  · rintro _ _ ⟨⟩
    exact ⟨answer, by simp, by simp⟩
  · rintro r' _ _ row
    cases row <;> simp
  · rintro _ among _ _ row ⟨g, made, inG⟩
    cases row with
    | program row => cases row <;> simp [withWaiting, careful] at among made inG <;> simp_all
    | waiting row => cases row <;> simp at made inG <;> simp_all

end Table.WaitingControls

#print axioms Table.keeps_waiting_iff
#print axioms Table.never_after_waiting
#print axioms Table.keeps_old_ones_iff
#print axioms Table.waits_for_ever
#print axioms Table.old_ones_handOver
#print axioms Table.WaitingControls.old_rule_breaks_it
#print axioms Table.WaitingControls.file_waits_for_ever

end Mettapedia.GSLT.Dynamics.RuleChange
