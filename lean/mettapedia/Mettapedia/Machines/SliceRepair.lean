module

public import Mettapedia.Machines.AdaptiveSlice

/-!
# Retaining the longest valid prefix of an adaptive computation

Each attempted transition records its ordered reads and its answer. A
failed attempt to advance establishes finality and uses no transition
budget. It is still an observation and must be checked after an edit.

Repair takes the new store, the new budget, and a journal from the same
machine and starting state. It validates one attempt at a time. At the
first disagreement it runs the remaining computation on the new store.
The retained length is maximal for the observer of complete attempts.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Machines.AdaptiveSlice.Machine

open ReadOnlyQuery

variable {Input State Key Value : Type}

abbrev Attempt (State Key Value : Type) := Observation Key Value (Option State)

variable (M : Machine Input State Key Value)

def record (store : Key → Value) : Nat → State → List (Attempt State Key Value)
  | 0, _ => []
  | n+1, s =>
    let step := run store (M.advance s)
    step :: match step.answer with
      | none => []
      | some t => record store n t

/-- Turn a journal into the residual, debit, and ordered dependencies that a
caller of the original machine observes. Repeated reads stay repeated. -/
def summarize : State → List (Attempt State Key Value) →
    Observation Key Value (State × Nat)
  | s, [] => ⟨(s,0),[]⟩
  | s, step :: tail =>
    match step.answer with
    | none => ⟨(s,0),step.reads⟩
    | some t =>
      let r := summarize t tail
      ⟨(r.answer.1,r.answer.2+1),step.reads ++ r.reads⟩

theorem summarize_record (store : Key → Value) (n : Nat) (s : State) :
    summarize s (M.record store n s) = M.observe store n s := by
  induction n generalizing s with
  | zero => rfl
  | succ n ih =>
    rw [record,summarize,observe,slice,run_bind]
    dsimp only
    cases (run store (M.advance s)).answer with
    | none => simp [run]
    | some t => simp only [ih,observe,run_map]

theorem record_take (store : Key → Value) {n m : Nat} (le : m ≤ n) (s : State) :
    (M.record store n s).take m = M.record store m s := by
  induction m generalizing n s with
  | zero => simp [record]
  | succ m ih =>
    cases n with
    | zero => omega
    | succ n =>
      rw [record,record,List.take_succ_cons]
      cases (run store (M.advance s)).answer with
      | none => simp
      | some t => rw [ih (Nat.le_of_succ_le_succ le)]

/-- A final observation adds one attempt but no debit. -/
theorem record_length (store : Key → Value) (n : Nat) (s : State) :
    (M.record store n s).length = min n ((M.observe store n s).answer.2 + 1) := by
  induction n generalizing s with
  | zero => simp [record]
  | succ n ih =>
    rw [record,List.length_cons,observe,slice,run_bind]
    dsimp only
    cases (run store (M.advance s)).answer with
    | none => simp [run]
    | some t =>
      simp only [ih,observe,run_map]
      omega

/-- The extra observation that establishes finality determines the smallest
budget that can report it, even when the previous budget was larger. -/
theorem finished_at {store : Key → Value} {n m : Nat} {s : State}
    (final : (M.observe store n s).answer.2 < n)
    (enough : (M.observe store n s).answer.2 < m) :
    M.observe store m s = M.observe store n s := by
  rw [← summarize_record, ← summarize_record]
  rcases Nat.le_total m n with shorter | longer
  · rw [← M.record_take store shorter, List.take_of_length_le]
    rw [M.record_length]
    omega
  · obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le longer
    have size : (M.record store (n+k) s).length ≤ n := by
      rw [M.record_length, M.stable k (run_agrees _ _) final]
      omega
    apply congrArg (summarize s)
    exact (List.take_of_length_le size).symm.trans
      (M.record_take store (Nat.le_add_right n k) s)

theorem exhausts_to_debit {store : Key → Value} {n m : Nat} {s : State}
    (short : m ≤ (M.observe store n s).answer.2) :
    (M.observe store m s).answer.2 = m := by
  apply M.exhausts_prefix store short
  simp only [M.exact]
  rw [MachineCore.runSlice_replay_used]

structure Repair (State Key Value : Type) where
  journal : List (Attempt State Key Value)
  kept : Nat

/-- The suffix behind a changed read is discarded. Even a coincidentally
equal next state does not preserve the old read certificate. -/
def repair [DecidableEq Value] (store : Key → Value) :
    Nat → State → List (Attempt State Key Value) → Repair State Key Value
  | 0, _, _ => ⟨[],0⟩
  | n+1, s, [] => ⟨M.record store (n+1) s,0⟩
  | n+1, s, step :: tail =>
    if checkReads store step.reads then
      match step.answer with
      | none => ⟨[step],1⟩
      | some t =>
        let next := repair store n t tail
        ⟨step :: next.journal,next.kept+1⟩
    else ⟨M.record store (n+1) s,0⟩

variable [DecidableEq Value]
variable (old fresh : Key → Value)

private theorem checked_iff (s : State) :
    checkReads fresh (run old (M.advance s)).reads = true ↔
      run old (M.advance s) = run fresh (M.advance s) := by
  rw [checkReads_iff]
  exact ⟨fun h => (run_eq_of_agrees _ _ _ h).symm,fun h => h ▸ run_agrees _ _⟩

theorem repair_record (n m : Nat) (s : State) :
    (M.repair fresh m s (M.record old n s)).journal = M.record fresh m s := by
  induction m generalizing n s with
  | zero => rfl
  | succ m ih =>
    cases n with
    | zero => rfl
    | succ n =>
      rw [record,repair]
      split
      · rename_i ok
        have same := (M.checked_iff old fresh s).mp ok
        rw [record, ← same]
        cases (run old (M.advance s)).answer with
        | none => rfl
        | some t => simp only [ih]
      · rfl

theorem repair_observe (n m : Nat) (s : State) :
    summarize s (M.repair fresh m s (M.record old n s)).journal =
      M.observe fresh m s := by
  rw [repair_record,summarize_record]

/-- At each positive length the common prefix condition decomposes into
agreement on the first attempt and agreement on the shorter prefix. -/
def Common {α : Type} (xs ys : List α) (k : Nat) : Prop :=
  k ≤ xs.length ∧ k ≤ ys.length ∧ xs.take k = ys.take k

private theorem common_cons {α : Type} {x y : α} {xs ys : List α} {k : Nat} :
    Common (x :: xs) (y :: ys) (k+1) ↔ x = y ∧ Common xs ys k := by
  simp only [Common,List.length_cons,List.take_succ_cons,Nat.succ_le_succ_iff,
    List.cons.injEq]
  exact ⟨fun ⟨a,b,c,d⟩ => ⟨c,a,b,d⟩,fun ⟨c,a,b,d⟩ => ⟨a,b,c,d⟩⟩

theorem kept_iff (n m : Nat) (s : State) (k : Nat) :
    k ≤ (M.repair fresh m s (M.record old n s)).kept ↔
      Common (M.record old n s) (M.record fresh m s) k := by
  induction m generalizing n s k with
  | zero => cases k <;> simp [Common,record,repair]
  | succ m ih =>
    cases n with
    | zero => cases k <;> simp [Common,record,repair]
    | succ n =>
      cases k with
      | zero => simp [Common]
      | succ k =>
        rw [record,repair,record,common_cons]
        split
        · rename_i ok
          have same := (M.checked_iff old fresh s).mp ok
          rw [← same]
          cases (run old (M.advance s)).answer with
          | none => simp [Common]
          | some t => simp [ih]
        · rename_i bad
          have different := mt (M.checked_iff old fresh s).mpr bad
          simp [different]

theorem longest (n m : Nat) (s : State) :
    IsGreatest {k | Common (M.record old n s) (M.record fresh m s) k}
      (M.repair fresh m s (M.record old n s)).kept :=
  ⟨(M.kept_iff old fresh n m s _).mp le_rfl,
   fun k h => (M.kept_iff old fresh n m s k).mpr h⟩

/-- Validation of the ordinary flat trace is necessary and sufficient for
equality of the finer journals, including the attempt boundaries. -/
theorem record_iff (n : Nat) (s : State) :
    M.record old n s = M.record fresh n s ↔
      checkReads fresh (M.observe old n s).reads = true := by
  constructor
  · intro equal
    rw [← summarize_record, equal, summarize_record, checkReads_iff]
    exact run_agrees _ _
  · induction n generalizing s with
    | zero => intro _; rfl
    | succ n ih =>
      rw [observe,slice,run_bind]
      dsimp only
      rw [checkReads_append,Bool.and_eq_true]
      rintro ⟨step, tail⟩
      have same := (M.checked_iff old fresh s).mp step
      rw [record,record,← same]
      cases he : (run old (M.advance s)).answer with
      | none => rfl
      | some t =>
        rw [he] at tail
        simp only [run_map] at tail
        simp only [ih t tail]

/-- A caller can characterize the cut using only ordinary slices of the old
run. The executable algorithm never constructs the shorter slices. -/
theorem kept_reads_iff (n m : Nat) (s : State) (k : Nat) :
    k ≤ (M.repair fresh m s (M.record old n s)).kept ↔
      k ≤ (M.record old n s).length ∧ k ≤ m ∧
        checkReads fresh (M.observe old k s).reads = true := by
  rw [kept_iff, ← record_iff]
  constructor
  · rintro ⟨short, fits, same⟩
    have a := short.trans ((M.record_length old n s).le.trans (min_le_left _ _))
    have b := fits.trans ((M.record_length fresh m s).le.trans (min_le_left _ _))
    rw [record_take M old a, record_take M fresh b] at same
    exact ⟨short, b, same⟩
  · rintro ⟨short, b, same⟩
    have a := short.trans ((M.record_length old n s).le.trans (min_le_left _ _))
    rw [← record_take M old a, ← record_take M fresh b] at same
    refine ⟨short, ?_, same⟩
    have size := congrArg List.length same
    rw [List.length_take,List.length_take,min_eq_left short] at size
    exact size.le.trans (min_le_right _ _)

/-- The origin is a proof, erased on execution. No old store or old budget
is an input to validation. A journal for one program or starting state
cannot be used for a different one by this interface. -/
structure Snapshot (s : State) where
  journal : List (Attempt State Key Value)
  origin : ∃ store n, journal = M.record store n s

def capture (store : Key → Value) (n : Nat) (s : State) : M.Snapshot s :=
  ⟨M.record store n s,store,n,rfl⟩

def revise (store : Key → Value) (n : Nat) {s : State} (saved : M.Snapshot s) :
    M.Snapshot s × Nat :=
  let work := M.repair store n s saved.journal
  (⟨work.journal,store,n,by
     obtain ⟨past,budget,history⟩ := saved.origin
     exact (congrArg (fun rows => (M.repair store n s rows).journal) history).trans
       (M.repair_record past store budget n s)⟩,work.kept)

theorem revise_exact (n : Nat) {s : State} (saved : M.Snapshot s) :
    (M.revise fresh n saved).1 = M.capture fresh n s := by
  obtain ⟨rows, past, budget, rfl⟩ := saved
  unfold revise capture
  simp only [repair_record]

theorem revise_longest (n : Nat) {s : State} (saved : M.Snapshot s) :
    IsGreatest {k | Common saved.journal (M.record fresh n s) k}
      (M.revise fresh n saved).2 := by
  obtain ⟨rows, past, budget, rfl⟩ := saved
  exact M.longest past fresh budget n s

/-- Two edits may change both the dependencies and the available budget.
The second repair recertifies the new prefix and still reports the exact
ordered observation. -/
theorem revise_twice (next : Key → Value) (n m : Nat) {s : State} (saved : M.Snapshot s) :
    summarize s (M.revise next m (M.revise fresh n saved).1).1.journal =
      M.observe next m s := by
  rw [revise_exact]
  exact M.summarize_record next m s

end Mettapedia.Machines.AdaptiveSlice.Machine
