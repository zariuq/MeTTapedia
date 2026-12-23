module

public import Mettapedia.Machines.SliceRepair
public import Mettapedia.Machines.SupportWord

/-!
# Reusing a journal across changes described by a word

A lane can stand for many keys. A clear intersection suffices to keep
an adaptive run. Conversely, if the only information about the edit is
which lanes it may affect, any overlapping lane permits a change to an
actual read. This converse is for the observer of the complete trace.

On overlap the machine validates the exact journal and repairs the
changed suffix. The word is never used to conclude two keys are equal.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Machines

open SparseOccupancy ReadOnlyQuery

namespace SupportWord

variable {Key Value Answer : Type} (lane : Lane Key)

/-- A revision may touch fewer keys than advertised. -/
def Changes (before after : Key → Value) (dirty : Word) : Prop :=
  Covers lane (fun k => before k ≠ after k) dirty

theorem Changes.symm {lane : Lane Key} {a b : Key → Value} {x : Word}
    (edit : Changes lane a b x) : Changes lane b a x :=
  fun k changed => edit k (Ne.symm changed)

theorem Changes.then_change {lane : Lane Key} {a b c : Key → Value} {x y : Word}
    (first : Changes lane a b x) (second : Changes lane b c y) :
    Changes lane a c (x ||| y) := by
  intro k changed
  apply Covers.union first second k
  by_cases same : a k = b k
  · exact Or.inr (same ▸ changed)
  · exact Or.inl same

def footprint (reads : Reads Key Value) := summarize lane (reads.map Prod.fst)

theorem clear_iff (dirty : Word) (reads : Reads Key Value) :
    separated (footprint lane reads) dirty = true ↔
      ∀ p ∈ reads, dirty.getLsbD (lane p.1).val = false := by
  constructor
  · intro clear p member
    exact separated_iff.mp clear (lane p.1)
      (covers lane (reads.map Prod.fst) p.1 (List.mem_map_of_mem member))
  · induction reads with
    | nil => exact fun _ => none_left _
    | cons p tail ih =>
      intro clear
      refine combine (separated_iff.mpr ?_) (ih (fun q h => clear q (List.mem_cons_of_mem _ h)))
      intro i hit
      rw [bit,Word.test_change _ _ _ _ i.isLt] at hit
      by_cases h : i.val = (lane p.1).val
      · rw [h]; exact clear p List.mem_cons_self
      · simp [h] at hit

theorem untouched {old fresh : Key → Value} {dirty : Word} {reads : Reads Key Value}
    (change : Changes lane old fresh dirty) (valid : Agrees old reads)
    (clear : separated (footprint lane reads) dirty) : Agrees fresh reads := by
  intro p member
  have off := (clear_iff lane dirty reads).mp clear p member
  by_cases same : old p.1 = fresh p.1
  · exact same.symm.trans (valid p member)
  · exact (Bool.false_ne_true (off.symm.trans (change p.1 same))).elim

/-- Only the possible lanes are known. With two distinguishable values,
one edit to a read in such a lane suffices to change the full certificate. -/
theorem robust_iff [Nontrivial Value] (old : Key → Value) (dirty : Word)
    (program : Program Key Value Answer) :
    separated (footprint lane (run old program).reads) dirty = true ↔
      ∀ fresh, Changes lane old fresh dirty → run fresh program = run old program := by
  classical
  refine ⟨fun clear _ change => ?_, ?_⟩
  · exact run_eq_of_agrees _ _ _ (untouched lane change (run_agrees _ _) clear)
  · intro robust
    apply (clear_iff lane _ _).mpr
    intro p member
    apply Bool.eq_false_iff.mpr
    intro hit
    obtain ⟨other, different⟩ := exists_ne p.2
    let fresh := Function.update old p.1 other
    have sound : Changes lane old fresh dirty := by
      intro k changed
      by_cases same : k = p.1
      · exact same.symm ▸ hit
      · exact (changed (Function.update_of_ne same _ _).symm).elim
    have valid := run_agrees fresh program
    rw [robust fresh sound] at valid
    exact different (by simpa [fresh] using valid p member)

end SupportWord

namespace AdaptiveSlice.Machine

open SupportWord

variable {Input State Key Value : Type} (M : Machine Input State Key Value)
  (lane : Lane Key)

/-- A journal with its inexpensive observations stored alongside it.
The key, source machine and lane assignment are fixed by the caller. -/
structure Block (State Key Value : Type) where
  budget : Nat
  rows : List (Attempt State Key Value)
  reply : Observation Key Value (State × Nat)
  word : Word

def pack (n : Nat) (s : State) (rows : List (Attempt State Key Value)) :
    Block State Key Value :=
  let reply := Machine.summarize s rows
  ⟨n,rows,reply,footprint lane reply.reads⟩

def prepare (store : Key → Value) (n : Nat) (s : State) :=
  pack lane n s (M.record store n s)

def Block.fits (b : Block State Key Value) (m : Nat) : Bool :=
  b.budget == m || (b.reply.answer.2 < b.budget && b.reply.answer.2 < m)

/-- The clear branch reads the cached fields only. An exhausted
computation needs its exact budget. A settled one can be retimed. -/
def refresh [DecidableEq Value] (fresh : Key → Value) (m : Nat) (s : State)
    (dirty : Word) (b : Block State Key Value) : Block State Key Value × Nat :=
  if b.fits m && separated b.word dirty then
    ({ b with budget := m }, min b.budget (b.reply.answer.2 + 1))
  else
    let r := M.repair fresh m s b.rows
    (pack lane m s r.journal, r.kept)

theorem prepare_reply (store : Key → Value) (n : Nat) (s : State) :
    (M.prepare lane store n s).reply = M.observe store n s := by
  simp only [prepare,pack,summarize_record]

private theorem fitting_record (store : Key → Value) (n m : Nat) (s : State)
    (fits : (M.prepare lane store n s).fits m) :
    M.record store n s = M.record store m s := by
  rw [Block.fits,prepare_reply,Bool.or_eq_true,beq_iff_eq,
    Bool.and_eq_true,decide_eq_true_eq,decide_eq_true_eq] at fits
  change n = m ∨ (M.observe store n s).answer.2 < n ∧
    (M.observe store n s).answer.2 < m at fits
  rcases fits with rfl | ⟨done,enough⟩
  · rfl
  have same := M.finished_at done enough
  rcases Nat.le_total m n with le | le
  · have size : (M.record store n s).length ≤ m := by rw [M.record_length]; omega
    exact (List.take_of_length_le size).symm.trans (M.record_take store le s)
  · have size : (M.record store m s).length ≤ n := by rw [M.record_length,same]; omega
    exact (M.record_take store le s).symm.trans (List.take_of_length_le size)

variable [DecidableEq Value] {old fresh : Key → Value} {dirty : Word}

/-- The clear and repair branches agree with full re-execution and
with exact validation of every attempt, including the retained length.
The implementation takes neither the old store nor an injective lane map. -/
theorem refresh_exact (change : Changes lane old fresh dirty) (n m : Nat) (s : State) :
    M.refresh lane fresh m s dirty (M.prepare lane old n s) =
      (M.prepare lane fresh m s, (M.repair fresh m s (M.record old n s)).kept) := by
  unfold refresh
  split
  · rename_i fast
    rw [Bool.and_eq_true] at fast
    obtain ⟨fits,clear⟩ := fast
    change separated (footprint lane (M.prepare lane old n s).reply.reads) dirty = true at clear
    rw [prepare_reply] at clear
    have valid := untouched lane change (run_agrees _ _) clear
    have equal : M.record old n s = M.record fresh m s := by
      have fix := (M.record_iff old fresh n s).mpr ((checkReads_iff _ _).mpr valid)
      have time : (M.prepare lane fresh n s).fits m := by
        rw [prepare,← fix]
        exact fits
      exact fix.trans (M.fitting_record lane fresh n m s time)
    have retained := M.longest old fresh n m s
    rw [← equal] at retained
    have size : (M.repair fresh m s (M.record old n s)).kept =
        (M.record old n s).length :=
      le_antisymm retained.1.1 (retained.2 ⟨le_rfl,le_rfl,rfl⟩)
    rw [size,M.record_length,prepare_reply]
    simp only [prepare,← equal,pack,summarize_record]
  · simp only [prepare,pack,repair_record]

theorem refresh_longest (change : Changes lane old fresh dirty) (n m : Nat) (s : State) :
    IsGreatest {k | Common (M.record old n s) (M.record fresh m s) k}
      (M.refresh lane fresh m s dirty (M.prepare lane old n s)).2 := by
  rw [refresh_exact M lane change]
  exact M.longest old fresh n m s

/-- Successive revisions and their conservative combined mask agree on
the completed block. The number of attempts kept can differ. -/
theorem refresh_twice {next : Key → Value} {extra : Word}
    (first : Changes lane old fresh dirty) (second : Changes lane fresh next extra)
    (n m k : Nat) (s : State) :
    (M.refresh lane next k s extra
      (M.refresh lane fresh m s dirty (M.prepare lane old n s)).1).1 =
      (M.refresh lane next k s (dirty ||| extra) (M.prepare lane old n s)).1 := by
  simp only [refresh_exact M lane first,refresh_exact M lane second,
    refresh_exact M lane (first.then_change second)]

end AdaptiveSlice.Machine

end Mettapedia.Machines
