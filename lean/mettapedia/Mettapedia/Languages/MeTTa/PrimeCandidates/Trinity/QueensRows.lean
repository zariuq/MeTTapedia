module

public import Mettapedia.Languages.MeTTa.PrimeCandidates.Trinity.QueensPartial

/-!
# Ordered repair without storing the search program

The menu and remaining depth determine what follows a guard. A missing
question stores its square and earlier board. A used question stores
evidence at that exact square, even if it ended the branch.

The consumer uses only the decision. A client inspecting the conflicting
row needs the witness too. These statements concern the pure search
with a fixed interpretation of the guards.
-/

@[expose] public section
set_option autoImplicit false

namespace Mettapedia.Languages.MeTTa.PrimeCandidates.Trinity.Queens.Partial

open Mettapedia.Algorithms.NQueensSummary (ScanSafe Separated)
open Mettapedia.Languages.MeTTa.Relay Handler AllResults RetainedAnswers RequestFrontier
open Natural (decisions)
open Natural.Recorded (Table)

variable {cs : List Int} {xs : Board} {k : Nat} {w : Known Reply}

inductive Rows where
  | answer : Board → Rows
  | failed : Rows
  | fork : Rows → Rows → Rows
  | unanswered : Query → Rows
  | tried : (q : Query) → Natural.GuardEvidence q → Rows → Rows

namespace Rows

open Natural (decision)

def branches : Frontier.Fork Rows where
  join := .fork
  left | .fork l _ => l | t => t
  right | .fork _ r => r | t => t
  first _ _ := rfl
  rest _ _ := rfl

/-- This particular consumer ignores the witness of the clash. -/
def follow {X : Type} (stop : X) (go : Board → X) (q : Query) : Reply q → X
  | .isFalse _ => stop
  | .isTrue _ => go (q.1 :: q.2)

def test (w : Table) (go : Board → Rows) (q : Query) : Rows :=
  match w q with
  | none => .unanswered q
  | some a => .tried q a (follow .failed go q (decision a))

/-- Construct the next row only upon a clearance. -/
def start (cs : List Int) (w : Table) : Nat → Board → Rows
  | 0, xs => .answer xs
  | n+1, xs =>
    branches.row (cs.map fun c => test w (start cs w n) (c,xs)) .failed

/-- Expose the corresponding request tree with a continuation at each
missing key and the full history, including reads on failed branches. -/
def read (cs : List Int) : Nat → Reads Reply → Rows → Frontier.Saved
  | _, r, .answer b => .answer b r
  | _, r, .failed => .noneLeft r
  | n, r, .fork l t => .both (read cs n r l) (read cs n r t)
  | n, r, .unanswered q => .wait q (follow .fail (place cs (n-1)) q) r
  | n, r, .tried q a t => read cs (n-1) (⟨q, decision a⟩ :: r) t

private theorem run_row {f : Int → Frontier.Job} {g : Int → Rows}
    (cols : List Int) {n : Nat} {r : Reads Reply}
    (step : ∀ c, Runs w r (f c) (read cs n r (g c))) :
    Runs w r (Frontier.syntaxFork.row (cols.map f) .fail)
      (read cs n r (branches.row (cols.map g) .failed)) := by
  induction cols with
  | nil => exact .failed
  | cons c cols ih => exact .fork (step c) ih

theorem runs (cs : List Int) (w : Table) (n : Nat) (xs : Board) (r : Reads Reply) :
    Runs (decisions w) r (place cs n xs) (read cs n r (start cs w n xs)) := by
  induction n generalizing xs r with
  | zero => exact .done
  | succ n ih =>
    rw [Frontier.clause, start]
    apply run_row
    intro c
    cases e : w (c,xs) with
    | none =>
      rw [test, e]
      have missing : decisions w (c,xs) = none := by simp [decisions, e]
      have key : Frontier.guard cs n xs c =
          Program.ask (c,xs) (follow .fail (place cs n) (c,xs)) := by
        unfold Frontier.guard
        apply congrArg (Program.ask (c,xs))
        funext a
        change Decidable (ScanSafe c xs 1) at a
        cases a <;> rfl
      rw [key]
      exact Runs.stop (r := r) (k := follow .fail (place cs n) (c,xs)) missing
    | some a =>
      rw [test, e]
      refine Runs.reply (a := decision a) (by simp [decisions, e]) ?_
      simp only [read, Nat.add_sub_cancel]
      generalize decision a = d
      change Decidable (ScanSafe c xs 1) at d
      cases d with
      | isFalse => exact .failed
      | isTrue => exact ih _ _

/-- A withdrawal stops at the affected guard. Only an unanswered
guard can cause construction of a new row. -/
def repair (cs : List Int) (v : Table) : Nat → Rows → Rows
  | n, .fork l r => .fork (repair cs v n l) (repair cs v n r)
  | n, .unanswered q => test v (start cs v (n-1)) q
  | n, .tried q _ t =>
    match v q with
    | none => .unanswered q
    | some a => .tried q a (repair cs v (n-1) t)
  | _, t => t

private theorem map_row (edit : Rows → Rows) (nil : edit .failed = .failed)
    (pair : ∀ a b, edit (.fork a b) = .fork (edit a) (edit b))
    (cols : List Int) (f : Int → Rows) :
    edit (branches.row (cols.map f) .failed) = branches.row (cols.map (edit ∘ f)) .failed := by
  induction cols with
  | nil => exact nil
  | cons c cols ih =>
    exact (pair _ _).trans (congrArg (Rows.fork (edit (f c))) ih)

/-- Even replacement of the actual proof and withdrawal above an
entire set of answers agree with a new search at the later table. -/
theorem repair_start (cs : List Int) (w v : Table) (n : Nat) (xs : Board) :
    repair cs v n (start cs w n xs) = start cs v n xs := by
  induction n generalizing xs with
  | zero => rfl
  | succ n ih =>
    rw [start, start, map_row (repair cs v (n+1)) rfl (fun _ _ => rfl)]
    congr 2
    funext c
    simp only [Function.comp_apply, test]
    cases hw : w (c,xs) with
    | none => rfl
    | some a =>
      simp only [repair, Nat.add_sub_cancel]
      cases hv : v (c,xs) with
      | none => rfl
      | some b =>
        change tried (c,xs) b (repair cs v n (follow failed (start cs w n) (c,xs) (decision a))) =
          tried (c,xs) b (follow failed (start cs v n) (c,xs) (decision b))
        rw [Subsingleton.elim (decision a) (decision b)]
        generalize decision b = d
        change Decidable (ScanSafe c xs 1) at d
        cases d with
        | isFalse => rfl
        | isTrue => exact congrArg (Rows.tried (c,xs) b) (ih _)

/-- Rechecking an arbitrary sequence of changes need only retain the
latest record. In particular restoring the first table restores its tree. -/
theorem through (cs : List Int) (w v z : Table) (n : Nat) (xs : Board) :
    repair cs z n (repair cs v n (start cs w n xs)) = repair cs z n (start cs w n xs) := by
  rw [repair_start, repair_start, repair_start]

/-- Supply the original ordered frontier, including its unavailable
suffix. After an edit a fresh frontier might require a repair rather
than an ordinary resumption. -/
theorem resume_iff (w v : Table) (initial : Separated xs) (cs : List Int) (n : Nat) :
    let t := start cs w n xs
    Resumes (decisions v) (read cs n [] t) (read cs n [] (repair cs v n t)) ↔
      Covered (decisions w) (decisions v) cs n xs := by
  dsimp only
  rw [repair_start, (runs cs w n xs []).replay_iff, preserves_iff initial]
  exact ⟨fun h => h.2.1, fun h => ⟨by simp [Current], h, runs cs v n xs []⟩⟩

/-- Order is visible up to the first wait. No permission to reissue
an earlier page follows merely from the final board set. -/
theorem issued (w v : Table) (initial : Separated xs)
    (keep : Covered (decisions w) (decisions v) cs k xs) :
    let t := start cs w k xs
    Frontier.available (read cs k [] t) <+: Frontier.available (read cs k [] (repair cs v k t)) :=
  Frontier.grows ((resume_iff w v initial cs k).mpr keep)

def answers (old : Table) (s : Request) : Multiset (Board ⊕ Query) :=
  let c := s.1
  let t := start c.columns old c.remaining c.board
  let t' := repair c.columns s.2 c.remaining t
  (visible (read c.columns c.remaining [] t')).map OpenBag.project

/-- Repaired occurrences agree with the computation of indexed proofs.
Projecting to membership gives the same geometric description. -/
theorem comparison (old : Table) (s : Request) :
    answers old s = erase (derive s) ∧ {o | o ∈ answers old s} = geometry s := by
  have eq : answers old s = erase (derive s) := by
    unfold answers
    dsimp only
    rw [repair_start, (runs ..).visible_eq, erasure]
    rfl
  exact ⟨eq, by rw [eq]; exact agree s⟩

variable {ds : List Int}

def beneath (visit : Rows → Rows) : Rows → Rows
  | .tried q a t => .tried q a (Natural.Recorded.onClear visit a t)
  | t => t

/-- An unanswered offer contains no deeper rows. Its later expansion
will take the destination menu as a parameter. -/
def move (h : cs.Perm ds) : Nat → Rows → Rows
  | 0, t => t
  | n+1, t => branches.reorder h (beneath (move h n)) t

theorem move_start (h : cs.Perm ds) (w : Table) (n : Nat) (xs : Board) :
    move h n (start cs w n xs) = start ds w n xs := by
  induction n generalizing xs with
  | zero => rfl
  | succ n ih =>
    rw [start, start, move, Frontier.Fork.reorder_row]
    congr 2
    funext c
    simp only [Function.comp_apply, test]
    cases hw : w (c,xs) with
    | none => rfl
    | some a =>
      simp only [beneath, Natural.Recorded.onClear]
      generalize decision a = d
      change Decidable (ScanSafe c xs 1) at d
      cases d with
      | isFalse => rfl
      | isTrue => exact congrArg (tried (c,xs) a) (ih _)

/-- The same compact tree results from both orders of repair and
permutation, including an edit beneath a previously unanswered guard. -/
theorem repair_square (h : cs.Perm ds) (w v : Table) (n : Nat) (xs : Board) :
    move h n (repair cs v n (start cs w n xs)) =
      repair ds v n (move h n (start cs w n xs)) := by
  rw [repair_start, move_start, move_start, repair_start]

open Mettapedia.GSLT.Core.NonFactorization in
/-- The outstanding board and column alone cannot replace the remaining
depth. Both searches wait on the same square but have different futures. -/
theorem depth_needed :
    let w : Table := fun _ => none
    let v := learn w (1, []) (.clear (.noRows 1))
    ¬ Factors (fun n => start [1] w n []) (fun n => start [1] v n []) := by
  intro w v recover
  have same := recover.constantOnFibers 1 2 (by rfl)
  have different := congrArg (fun t => Frontier.available (read [1] 1 [] t)) same
  change [[1]] = [] at different
  contradiction

/-- Counts of answered occurrences. Equal columns still occupy separate
slots. These counts exclude the cost of looking up a key and of
rechecking a changed proof. -/
def used : Rows → Nat
  | .fork l r => used l + used r
  | .tried _ _ t => 1 + used t
  | _ => 0

def retained (v : Table) : Rows → Nat
  | .fork l r => retained v l + retained v r
  | .tried q _ t => match v q with
    | none => 0
    | some _ => 1 + retained v t
  | _ => 0

/-- Count a newly answered question and the fresh decisions below it.
Withdrawal stops the walk, including any old waits hidden below it. -/
def opened (cs : List Int) (v : Table) : Nat → Rows → Nat
  | n, .fork l r => opened cs v n l + opened cs v n r
  | n, .tried q _ t => match v q with
    | none => 0
    | some _ => opened cs v (n-1) t
  | n, .unanswered q => match v q with
    | none => 0
    | some a => 1 + used (follow .failed (start cs v (n-1)) q (decision a))
  | _, _ => 0

theorem accounting (cs : List Int) (v : Table) (n : Nat) (t : Rows) :
    used (repair cs v n t) = retained v t + opened cs v n t := by
  induction t generalizing n with
  | answer | failed => rfl
  | fork l r il ir =>
    simp only [repair, used, retained, opened, il, ir]
    omega
  | unanswered q => cases h : v q <;> simp [repair, test, retained, opened, used, h]
  | tried q a t ih =>
    cases h : v q <;> simp [repair, retained, opened, used, h, ih, Nat.add_assoc]

theorem retained_le (v : Table) (t : Rows) : retained v t ≤ used t := by
  induction t with
  | fork l r il ir => exact Nat.add_le_add il ir
  | tried q a t ih =>
    cases h : v q <;> simp [retained, used, h, ih]
  | _ => exact Nat.le_refl _

private theorem current_iff (v : Table) (cs : List Int) (n : Nat) (r : Reads Reply) (t : Rows) :
    Current (decisions v) (read cs n r t).consumed ↔
      Current (decisions v) r ∧ retained v t = used t := by
  induction t generalizing n r with
  | answer | failed | unanswered => simp [read, Tree.consumed, retained, used]
  | fork l t il it =>
    have left := retained_le v l
    have right := retained_le v t
    rw [read, Tree.consumed, current_append, il, it, retained, used]
    constructor
    · rintro ⟨⟨a,b⟩,_,d⟩
      exact ⟨a, by omega⟩
    · rintro ⟨a,b⟩
      exact ⟨⟨a, by omega⟩, a, by omega⟩
  | tried q a t ih =>
    rw [read, ih, current_cons]
    cases h : v q with
    | none => simp [decisions, h, retained, used, Nat.add_comm 1]
    | some b =>
      have same : decisions v q = some (decision a) := by
        simp [decisions, h, Subsingleton.elim (decision b) (decision a)]
      simp [same, retained, used, h]

/-- Every old decision survives precisely when each answered offer at
a reachable prefix still has evidence. Equal counts of final answers
alone would miss a lost rejection. -/
theorem retained_iff (w v : Table) (initial : Separated xs) (cs : List Int) (n : Nat) :
    let t := start cs w n xs
    retained v t = used t ↔ Covered (decisions w) (decisions v) cs n xs := by
  have eq := (runs cs w n xs []).reusable (v := decisions v)
  rw [Tree.resume_iff, current_iff, preserves_iff initial] at eq
  simpa [Current] using eq

/-! ### A single withdrawal without consulting either table -/

def without (w : Table) (target : Query) : Table :=
  fun q => if q = target then none else w q

/-- The prior board in a question contains all its ancestors.
Equal offers can have several occurrences on the same row. -/
def withdraw (target : Query) : Rows → Rows
  | .fork l r => .fork (withdraw target l) (withdraw target r)
  | .tried q a t =>
    if q = target then .unanswered q
    else if q.1 :: q.2 <:+ target.2 then .tried q a (withdraw target t)
    else .tried q a t
  | t => t

private theorem outside (w : Table) (cs : List Int) (target : Query) (n : Nat)
    (miss : ¬ xs <:+ target.2) :
    start cs (without w target) n xs = start cs w n xs := by
  induction n generalizing xs with
  | zero => rfl
  | succ n ih =>
    rw [start, start]
    congr 2
    funext c
    have ne : (c,xs) ≠ target := by rintro rfl; exact miss (List.suffix_refl _)
    have no : ¬ c :: xs <:+ target.2 := fun h => miss ((xs.suffix_cons c).trans h)
    simp only [test, without, ne, ↓reduceIte]
    cases hw : w (c,xs) with
    | none => rfl
    | some a =>
      simp only
      generalize decision a = d
      change Decidable (ScanSafe c xs 1) at d
      cases d with
      | isFalse => rfl
      | isTrue => exact congrArg (tried (c,xs) a) (ih no)

theorem withdraw_start (cs : List Int) (w : Table) (target : Query) (n : Nat) (xs : Board) :
    withdraw target (start cs w n xs) = start cs (without w target) n xs := by
  induction n generalizing xs with
  | zero => rfl
  | succ n ih =>
    rw [start, start, map_row (withdraw target) rfl (fun _ _ => rfl)]
    congr 2
    funext c
    simp only [Function.comp_apply, test]
    by_cases atKey : (c,xs) = target
    · cases hw : w (c,xs) <;> simp [without, withdraw, atKey]
    have same : without w target (c,xs) = w (c,xs) := ite_eq_right atKey
    rw [same]
    cases hw : w (c,xs) with
    | none => rfl
    | some a =>
      simp only [withdraw, atKey, ↓reduceIte]
      generalize decision a = d
      change Decidable (ScanSafe c xs 1) at d
      cases d with
      | isFalse => split <;> rfl
      | isTrue =>
        change (if c :: xs <:+ target.2 then
            tried (c,xs) a (withdraw target (start cs w n (c :: xs)))
          else tried (c,xs) a (start cs w n (c :: xs))) =
            tried (c,xs) a (start cs (without w target) n (c :: xs))
        split
        · rw [ih]
        · rw [outside w cs target n ‹_›]

/-- Two withdrawals commute even when the first one has already
hidden every occurrence of the second key. -/
theorem withdraw_comm (cs : List Int) (w : Table) (p q : Query) (n : Nat) (xs : Board) :
    withdraw p (withdraw q (start cs w n xs)) = withdraw q (withdraw p (start cs w n xs)) := by
  have swap : without (without w q) p = without (without w p) q := by
    funext u
    by_cases h : u = p <;> simp [without, h]
  simp only [withdraw_start, swap]

theorem withdraw_twice (cs : List Int) (w : Table) (q : Query) (n : Nat) (xs : Board) :
    withdraw q (withdraw q (start cs w n xs)) = withdraw q (start cs w n xs) := by
  have once : without (without w q) q = without w q := by
    funext u
    by_cases h : u = q <;> simp [without, h]
  simp only [withdraw_start, once]

/-- Count guard slots inspected by a withdrawal. The traversal also
visits the forks delimiting each such row. This is separate from the
cost of comparing board suffixes and constructing the result. -/
def inspected (target : Query) : Rows → Nat
  | .fork l r => inspected target l + inspected target r
  | .tried q _ t =>
    if q = target then 1
    else if q.1 :: q.2 <:+ target.2 then 1 + inspected target t else 1
  | .unanswered _ => 1
  | _ => 0

private theorem shallow (cols : List Int) {target : Query} {f : Int → Rows}
    (small : ∀ c ∈ cols, inspected target (f c) ≤ 1) :
    inspected target (branches.row (cols.map f) .failed) ≤ cols.length := by
  induction cols with
  | nil => exact Nat.le_refl _
  | cons c cols ih =>
    obtain ⟨this, rest⟩ := List.forall_mem_cons.mp small
    rw [List.map_cons, Frontier.Fork.row, List.foldr_cons]
    exact (Nat.add_le_add this (ih rest)).trans_eq (Nat.add_comm _ _)

private theorem one_deep (target : Query) (f : Int → Rows) (xs : Board) (m : Nat)
    (small : ∀ c, ¬ c :: xs <:+ target.2 → inspected target (f c) ≤ 1)
    (deep : ∀ c, inspected target (f c) ≤ 1 + m)
    (distinct : cs.Nodup) :
    inspected target (branches.row (cs.map f) .failed) ≤ cs.length + m := by
  induction cs with
  | nil => exact Nat.zero_le _
  | cons c cols ih =>
    obtain ⟨fresh, tail⟩ := List.nodup_cons.mp distinct
    change inspected target (f c) + inspected target (branches.row (cols.map f) .failed) ≤
      cols.length + 1 + m
    by_cases here : c :: xs <:+ target.2
    · have low : ∀ d ∈ cols, inspected target (f d) ≤ 1 := by
        intro d hd
        apply small
        intro there
        apply fresh
        have eq : c = d := by
          rcases List.suffix_or_suffix_of_suffix here there with h | h
          · exact (List.cons.inj (h.eq_of_length rfl)).1
          · exact (List.cons.inj (h.eq_of_length rfl)).1.symm
        exact eq.symm ▸ hd
      have := shallow cols low
      have := deep c
      omega
    · have := small c here
      have := ih tail
      omega

/-- A board in a question fixes at most one earlier offer per row
when the menu is distinct. The entire tree need not be scanned. -/
theorem inspected_le (target : Query) (distinct : cs.Nodup) (w : Table) (n : Nat) (xs : Board) :
    inspected target (start cs w n xs) ≤ n * cs.length := by
  induction n generalizing xs with
  | zero => simp [start, inspected]
  | succ n ih =>
    rw [start, Nat.succ_mul, Nat.add_comm]
    apply one_deep target _ xs _ _ _ distinct
    · intro c off
      cases h : w (c,xs) <;> simp [test, h, inspected, off]
    · intro c
      cases h : w (c,xs) with
      | none => simp [test, h, inspected]
      | some a =>
        simp only [test, h, inspected]
        split
        · omega
        split
        · generalize decision a = d
          change Decidable (ScanSafe c xs 1) at d
          cases d with
          | isFalse => exact Nat.add_le_add_left (Nat.zero_le _) _
          | isTrue => exact Nat.add_le_add_left (ih _) _
        · omega

/-- Four copies of the first column can all lead to the same guard.
One representative per value would silently lose three paths. -/
example :
    let w : Table := learn (fun _ => none) (1,[]) (.clear (.noRows 1))
    inspected (1,[1]) (start [1,1,1,1] w 2 []) = 20 := by
  rfl

namespace Service

/-- Edits which have been admitted by the owner. A replacement has to
carry evidence for this key, even beneath a missing parent. -/
inductive Edit where
  | report (q : Query) (evidence : Natural.GuardEvidence q)
  | retract (q : Query)

def update (t : Table) : Edit → Table
  | .report q e => learn t q e
  | .retract q => without t q

def applyEdit (c : Call) (s : Table × Rows) (e : Edit) : Table × Rows :=
  let now := update s.1 e
  (now, match e with
    | .report .. => repair c.columns now c.remaining s.2
    | .retract q => withdraw q s.2)

def openAt (c : Call) (t : Table) := (t, start c.columns t c.remaining c.board)

/-- Retain all replies, including those absent from the current tree.
Each single withdrawal can use the path to its square. -/
theorem stream (c : Call) (t : Table) (edits : List Edit) :
    edits.foldl (applyEdit c) (openAt c t) = openAt c (edits.foldl update t) := by
  induction edits generalizing t with
  | nil => rfl
  | cons e es ih =>
    have step : applyEdit c (openAt c t) e = openAt c (update t e) := by
      cases e <;> simp [applyEdit, openAt, update, repair_start, withdraw_start]
    rw [List.foldl_cons, List.foldl_cons, step, ih]

theorem readings (c : Call) (t : Table) (edits : List Edit) :
    let s := edits.foldl (applyEdit c) (openAt c t)
    let bag := (visible (read c.columns c.remaining [] s.2)).map OpenBag.project
    let r : Request := (c, edits.foldl update t)
    bag = erase (derive r) ∧ {o | o ∈ bag} = geometry r := by
  rw [stream]
  have h := comparison t (c, edits.foldl update t)
  simpa only [answers, repair_start, openAt] using h

/-- An empty remainder and a mismatch at position zero are different.
Positions are counted from the beginning of the issued sequence. -/
def reconcile {A : Type} [DecidableEq A] : List A → List A → Nat ⊕ List A
  | [], ys => .inr ys
  | _ :: _, [] => .inl 0
  | x :: xs, y :: ys =>
    if x = y then Sum.map Nat.succ id (reconcile xs ys) else .inl 0

variable {B : Type} [DecidableEq B]

theorem rest_iff (shown now rest : List B) :
    reconcile shown now = .inr rest ↔ now = shown ++ rest := by
  induction shown generalizing now with
  | nil => simp [reconcile]
  | cons x xs ih =>
    cases now with
    | nil => simp [reconcile]
    | cons y ys =>
      by_cases eq : x = y
      · subst y
        rw [List.cons_append, List.cons.injEq, ← ih]
        cases h : reconcile xs ys <;> simp [reconcile,h]
      · simp [reconcile,eq, Ne.symm eq]

theorem changed_iff (shown now : List B) (i : Nat) :
    reconcile shown now = .inl i ↔
      i < shown.length ∧ shown.take i = now.take i ∧ shown[i]? ≠ now[i]? := by
  induction shown generalizing now i with
  | nil => simp [reconcile]
  | cons x xs ih =>
    cases now with
    | nil => cases i <;> simp [reconcile]
    | cons y ys =>
      by_cases eq : x = y
      · subst y
        cases i with
        | zero => cases h : reconcile xs ys <;> simp [reconcile,h]
        | succ i =>
          have next := ih ys i
          cases h : reconcile xs ys <;> simpa [reconcile,h] using next
      · cases i <;> simp [reconcile,eq]

#print axioms stream
#print axioms readings
#print axioms rest_iff
#print axioms changed_iff

end Service

#print axioms inspected_le

#print axioms withdraw_start
#print axioms withdraw_comm
#print axioms withdraw_twice

#print axioms accounting
#print axioms retained_iff

#print axioms resume_iff
#print axioms issued
#print axioms through
#print axioms move_start
#print axioms comparison
#print axioms repair_square
#print axioms depth_needed
#print axioms runs
#print axioms repair_start

end Rows

end Mettapedia.Languages.MeTTa.PrimeCandidates.Trinity.Queens.Partial
