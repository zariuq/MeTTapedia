module

public import Mettapedia.Languages.ProcessCalculi.MeTTaCalculus.OccurrenceCommits.Commits

/-!
# How many copies of an atom a commit needs

A store may hold several copies of one atom, and a commit takes some of them while it keeps others.
What it needs depends on what it keeps.

* `beside_a_read_iff`: a commit that takes `t` copies and keeps at least one exists exactly when the
  store holds `t + 1` copies: a read is met by any copy that is not taken.
* `beside_every_copy_iff`: a commit that takes `t` copies and keeps **every** copy exists exactly when
  `t = 0`: a query for every match keeps the taken copies too, and no occurrence is both.

So the count `t + 1` decides the first and says nothing of the second (`count_does_not_decide`): with
three copies, one of them taken, the count is enough and no commit keeps all three.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.ProcessCalculi.MeTTaCalculus.OccurrenceCommits.CopiesTakenAndKept

universe u v
variable {O : Type u} {R : Type v} [DecidableEq O] [DecidableEq R] {label : O → R} {store : Finset O} {atom : R}

/-- The occurrences of one atom among some occurrences. -/
def copies (label : O → R) (among : Finset O) (atom : R) : Finset O := among.filter fun o => label o = atom

omit [DecidableEq O] in
theorem mem_copies {among : Finset O} {o : O} : o ∈ copies label among atom ↔ o ∈ among ∧ label o = atom :=
  Finset.mem_filter

/-- **Beside a read of the atom**, `t` copies can be taken exactly when there is one more. -/
theorem beside_a_read_iff (t : ℕ) :
    (∃ commit : Commit O R, Enabled label store commit ∧ (copies label commit.taken atom).card = t ∧
        ∃ o ∈ commit.kept, label o = atom) ↔ t + 1 ≤ (copies label store atom).card := by
  constructor
  · rintro ⟨commit, enabled, rfl, o, kept, named⟩
    have untaken : o ∉ copies label commit.taken atom := fun member =>
      Finset.disjoint_left.mp enabled.apart (mem_copies.mp member).1 kept
    rw [← Finset.card_insert_of_notMem untaken]
    refine Finset.card_le_card fun other member => ?_
    rcases Finset.mem_insert.mp member with rfl | taken
    · exact mem_copies.mpr ⟨enabled.kept_subset kept, named⟩
    · exact mem_copies.mpr ⟨enabled.taken_subset (mem_copies.mp taken).1, (mem_copies.mp taken).2⟩
  · intro enough
    obtain ⟨chosen, inside, size⟩ := Finset.exists_subset_card_eq enough
    obtain ⟨o, member⟩ := Finset.card_pos.mp (by omega : 0 < chosen.card)
    have here := mem_copies.mp (inside member)
    have all : copies label (chosen.erase o) atom = chosen.erase o :=
      Finset.filter_true_of_mem fun other left => (mem_copies.mp (inside (Finset.mem_of_mem_erase left))).2
    refine ⟨⟨chosen.erase o, {o}, ∅, []⟩, ⟨fun other left => (mem_copies.mp (inside (Finset.mem_of_mem_erase left))).1,
      by simpa using here.1, by simp, by simp, by simp⟩, ?_, o, by simp, here.2⟩
    rw [all, Finset.card_erase_of_mem member, size, Nat.add_sub_cancel]

omit [DecidableEq O] in
/-- **Beside every copy of the atom** none can be taken, however many there are. -/
theorem beside_every_copy_iff (t : ℕ) :
    (∃ commit : Commit O R, Enabled label store commit ∧ (copies label commit.taken atom).card = t ∧
        ∀ o ∈ store, label o = atom → o ∈ commit.kept) ↔ t = 0 := by
  constructor
  · rintro ⟨commit, enabled, rfl, every⟩
    refine Finset.card_eq_zero.mpr (Finset.eq_empty_of_forall_notMem fun o member => ?_)
    obtain ⟨taken, named⟩ := mem_copies.mp member
    exact Finset.disjoint_left.mp enabled.apart taken (every o (enabled.taken_subset taken) named)
  · rintro rfl
    exact ⟨⟨∅, copies label store atom, ∅, []⟩, ⟨by simp, Finset.filter_subset _ _, by simp, by simp, by simp⟩,
      by simp [copies], fun o here named => mem_copies.mpr ⟨here, named⟩⟩

/-- With three copies and one taken, the count for a read is enough, and no commit keeps all three. -/
theorem count_does_not_decide :
    (∃ commit : Commit (Fin 3) Unit, Enabled (fun _ => ()) Finset.univ commit ∧
        (copies (fun _ => ()) commit.taken ()).card = 1 ∧ ∃ o ∈ commit.kept, (fun _ => ()) o = ()) ∧
      ¬ ∃ commit : Commit (Fin 3) Unit, Enabled (fun _ => ()) Finset.univ commit ∧
        (copies (fun _ => ()) commit.taken ()).card = 1 ∧ ∀ o ∈ Finset.univ, (fun _ => ()) o = () → o ∈ commit.kept :=
  ⟨(beside_a_read_iff 1).mpr (by decide), fun keeps => absurd ((beside_every_copy_iff 1).mp keeps) one_ne_zero⟩

#print axioms beside_a_read_iff
#print axioms beside_every_copy_iff
#print axioms count_does_not_decide

end Mettapedia.Languages.ProcessCalculi.MeTTaCalculus.OccurrenceCommits.CopiesTakenAndKept
