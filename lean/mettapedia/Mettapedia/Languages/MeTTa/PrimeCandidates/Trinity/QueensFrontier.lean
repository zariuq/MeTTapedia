module

public import Mettapedia.Languages.MeTTa.PrimeCandidates.Trinity.QueensOrder
public import Mettapedia.Languages.MeTTa.Relay.BranchRevision

/-!
# Reordering an interrupted queens search

A change of menu acts on the saved tree. Each sibling keeps its rank
among offers of the same column. A wait keeps the question and all the
reads already made. Its saved continuation gets a change of order under
the binder, to be applied when a guard supplies a decision.

This concerns pure guards and one fixed permutation at every remaining
row. The prefix available before the first wait is a separate observation
from the order of the final boards.
-/

@[expose] public section
set_option autoImplicit false

namespace Mettapedia.Languages.MeTTa.PrimeCandidates.Trinity.Queens.Frontier

open Mettapedia.Languages.MeTTa.Relay Handler AllResults RetainedAnswers RequestFrontier
open MaterialOccurrence (Position)
open Mettapedia.Algorithms.NQueensSummary (ScanSafe)

variable {cs ds es : List Int}

section Offers

local instance : BEq Int := instBEqOfDecidableEq

def entries (cs : List Int) : Fin cs.length ≃ Σ c, Position c cs where
  toFun i := ⟨cs.get i, i.val, List.getElem?_eq_some_iff.mpr ⟨i.isLt, rfl⟩⟩
  invFun v := ⟨v.2.val, (List.getElem?_eq_some_iff.mp v.2.property).choose⟩
  left_inv _ := rfl
  right_inv := by
    rintro ⟨c, i, h⟩
    obtain ⟨_, rfl⟩ := List.getElem?_eq_some_iff.mp h
    rfl

/-- An offer is identified by its column and the number of earlier copies. -/
def labels (cs : List Int) : Fin cs.length ≃ Σ c, Fin (cs.count c) :=
  (entries cs).trans (Equiv.sigmaCongrRight fun c => RequestPaths.Rank.rank c cs)

def moveSlot (h : cs.Perm ds) : Fin cs.length ≃ Fin ds.length :=
  (labels cs).trans ((Equiv.sigmaCongrRight fun c => finCongr (h.count_eq c)).trans
    (labels ds).symm)

theorem slot_label (h : cs.Perm ds) (i : Fin cs.length) :
    labels ds (moveSlot h i) =
      ⟨(labels cs i).1, Fin.cast (h.count_eq _) (labels cs i).2⟩ := by
  simp only [moveSlot, Equiv.trans_apply, Equiv.apply_symm_apply]
  rfl

theorem slot_value (h : cs.Perm ds) (i : Fin cs.length) :
    ds.get (moveSlot h i) = cs.get i :=
  congrArg Sigma.fst (slot_label h i)

theorem slot_through (h : cs.Perm ds) (j : ds.Perm es) (i : Fin cs.length) :
    moveSlot j (moveSlot h i) = moveSlot (h.trans j) i := by
  apply (labels es).injective
  rw [slot_label, slot_label, slot_label]
  rfl

end Offers

/-- A right-nested sequence of binary alternatives, either in the
original expression or in a frontier left by partial execution. -/
structure Fork (A : Type) where
  join : A → A → A
  left : A → A
  right : A → A
  first : ∀ a b, left (join a b) = a
  rest : ∀ a b, right (join a b) = b

namespace Fork

variable {A : Type} (s : Fork A)

def row (xs : List A) (tail : A) := xs.foldr s.join tail

def drop : Nat → A → A
  | 0, t => t
  | n+1, t => drop n (s.right t)

def item (t : A) (i : Nat) := s.left (s.drop i t)

theorem tail_row (xs : List A) (tail : A) :
    s.drop xs.length (s.row xs tail) = tail := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simpa [row, drop, s.rest] using ih

theorem item_row (xs : List A) (tail : A) (i : Fin xs.length) :
    s.item (s.row xs tail) i.val = xs.get i := by
  induction xs with
  | nil => exact Fin.elim0 i
  | cons x xs ih =>
    obtain ⟨_ | n, h⟩ := i
    · exact s.first _ _
    · change s.item (s.right (s.join x (s.row xs tail))) n = _
      rw [s.rest]
      exact ih ⟨n, Nat.lt_of_succ_lt_succ h⟩

/-- For each new position use the old sibling of matching rank. -/
def reorder (h : cs.Perm ds) (visit : A → A) (saved : A) : A :=
  s.row (List.ofFn (fun j : Fin ds.length =>
    visit (s.item saved (moveSlot h.symm j).val))) (s.drop cs.length saved)

theorem sibling (h : cs.Perm ds) (visit : A → A) (saved : A) (j : Fin ds.length) :
    s.item (s.reorder h visit saved) j.val =
      visit (s.item saved (moveSlot h.symm j).val) := by
  unfold reorder
  rw [s.item_row _ _ ⟨j.val, by simp⟩]
  simp

theorem reorder_row (h : cs.Perm ds) (visit : A → A) (f : Int → A) (tail : A) :
    s.reorder h visit (s.row (cs.map f) tail) = s.row (ds.map (visit ∘ f)) tail := by
  have item_eq (i : Fin cs.length) : s.item (s.row (cs.map f) tail) i.val = f (cs.get i) := by
    rw [s.item_row _ _ ⟨i.val, by simp⟩]
    simp
  have last := s.tail_row (cs.map f) tail
  rw [List.length_map] at last
  simp only [reorder, last, item_eq, slot_value]
  congr 1
  apply List.ext_get
  · simp
  · intro j _ _
    simp

end Fork


abbrev Job := Search Board
abbrev Saved := Tree Query Reply Board

def syntaxFork : Fork Job where
  join := .choose
  left | .choose p _ => p | t => t
  right | .choose _ q => q | t => t
  first _ _ := rfl
  rest _ _ := rfl

def savedFork : Fork Saved where
  join := .both
  left | .both p _ => p | t => t
  right | .both _ q => q | t => t
  first _ _ := rfl
  rest _ _ := rfl

/-- Only the success arm has a further choice of columns. Apply the
saved closure to the actual reply before changing its future order. -/
def underGuard (visit : Job → Job) {q : Query} (f : Reply q → Job) : Reply q → Job
  | .isFalse no => f (.isFalse no)
  | .isTrue ok => visit (f (.isTrue ok))

def beneath (visit : Job → Job) : Job → Job
  | .ask q f => .ask q (underGuard visit f)
  | p => p

def rebind (h : cs.Perm ds) : Nat → Job → Job
  | 0, p => p
  | k+1, p => syntaxFork.reorder h (beneath (rebind h k)) p

def next (visit : Job → Job) (move : Saved → Saved) : Saved → Saved
  | .wait q f r => .wait q (underGuard visit f) r
  | .noneLeft r => .noneLeft r
  | t => move t

/-- The transformation takes the actual saved tree. It takes neither a
reply table nor a fresh execution of the reordered program. -/
def move (h : cs.Perm ds) : Nat → Saved → Saved
  | 0, t => t
  | k+1, t => savedFork.reorder h (next (rebind h k) (move h k)) t

/-- Look directly at an old suspended branch in its new position. -/
theorem wait_at (h : cs.Perm ds) {t : Saved} (k : Nat) (i : Fin ds.length)
    {q : Query} {f : Reply q → Job} {r : Reads Reply}
    (waiting : savedFork.item t (moveSlot h.symm i).val = .wait q f r) :
    savedFork.item (move h (k+1) t) i.val = .wait q (underGuard (rebind h k) f) r := by
  rw [move, Fork.sibling, waiting, next]

def guard (cs : List Int) (k : Nat) (xs : Board) (c : Int) : Job :=
  .ask (c, xs) fun
    | .isFalse _ => .fail
    | .isTrue _ => place cs k (c :: xs)

private theorem let_eq (f : Int → Job) (cs : List Int) :
    continueWith f (pick cs) = syntaxFork.row (cs.map f) .fail := by
  induction cs with
  | nil => rfl
  | cons c cs ih => rw [pick, continueWith, continueWith, ih]; rfl

theorem clause (cs : List Int) (k : Nat) (xs : Board) :
    place cs (k+1) xs = syntaxFork.row (cs.map (guard cs k xs)) .fail := by
  rw [place, let_eq]
  rfl

theorem program (h : cs.Perm ds) (k : Nat) (xs : Board) :
    rebind h k (place cs k xs) = place ds k xs := by
  induction k generalizing xs with
  | zero => rfl
  | succ k ih =>
    rw [clause, clause, rebind, Fork.reorder_row]
    congr 2
    funext c
    simp only [Function.comp_apply, guard, beneath]
    congr 1
    funext r
    change Decidable (ScanSafe c xs 1) at r
    cases r with
    | isTrue _ => exact ih _
    | isFalse _ => rfl
variable {w v : Known Reply} {f g : Saved} {r : Reads Reply}
    {k : Nat} {xs : Board} {c : Int}

private theorem under_guard (h : cs.Perm ds) (k : Nat) (xs : Board) (c : Int) :
    beneath (rebind h k) (guard cs k xs c) = guard ds k xs c := by
  rw [guard, guard, beneath]
  congr 1
  funext a
  change Decidable (ScanSafe c xs 1) at a
  cases a with
  | isFalse _ => rfl
  | isTrue _ => exact program h k _

private theorem next_success (h : cs.Perm ds) (old : Runs w r (place cs k xs) f) :
    next (rebind h k) (move h k) f = move h k f := by
  cases k with
  | zero =>
    rw [place] at old
    cases old
    rfl
  | succ k =>
    rw [clause] at old
    cases cs with
    | nil =>
      obtain rfl : ds = [] := h.symm.eq_nil
      change Runs w r .fail f at old
      cases old
      rfl
    | cons c cs =>
      simp only [List.map_cons, Fork.row, List.foldr_cons, syntaxFork] at old
      cases old
      rfl

private theorem move_guard (h : cs.Perm ds)
    (ih : ∀ {xs r f}, Runs w r (place cs k xs) f →
      Runs w r (place ds k xs) (move h k f))
    (old : Runs w r (guard cs k xs c) f) :
    Runs w r (guard ds k xs c) (next (rebind h k) (move h k) f) := by
  unfold guard at old
  cases old with
  | stop e =>
    rw [← under_guard h]
    exact .stop e
  | @reply _ _ a _ _ found child =>
    change Decidable (ScanSafe c xs 1) at a
    cases a with
    | isFalse no =>
      change Runs w _ .fail _ at child
      cases child
      exact .reply found .failed
    | isTrue ok =>
      change Runs w _ (place cs k (c :: xs)) _ at child
      rw [next_success h child]
      exact .reply found (ih child)

-- Used only in proofs to name the unique subtrees present in a run.
private noncomputable def branch (w : Known Reply) (r : Reads Reply) (p : Job) : Saved :=
  (realizes w r p).choose

private theorem runs_branch (w : Known Reply) (r : Reads Reply) (p : Job) :
    Runs w r p (branch w r p) := (realizes w r p).choose_spec

private theorem branches (w : Known Reply) (r : Reads Reply)
    (cols : List Int) (p : Int → Job) :
    Runs w r (syntaxFork.row (cols.map p) .fail)
      (savedFork.row (cols.map (branch w r ∘ p)) (.noneLeft r)) := by
  induction cols with
  | nil => exact .failed
  | cons c cs ih => exact .fork (runs_branch w r _) ih

private theorem split_tree (old : Runs w r (place cs (k+1) xs) f) :
    f = savedFork.row (cs.map (branch w r ∘ guard cs k xs)) (.noneLeft r) := by
  rw [clause] at old
  exact old.determined (branches w r _ _)

/-- Moving an arbitrary saved frontier gives exactly a frontier of the
other program, with no change to the known requests. -/
theorem valid (h : cs.Perm ds) (old : Runs w r (place cs k xs) f) :
    Runs w r (place ds k xs) (move h k f) := by
  induction k generalizing r xs f with
  | zero => exact old
  | succ k ih =>
    rw [split_tree old, move, Fork.reorder_row, clause]
    have same : next (rebind h k) (move h k) ∘ (branch w r ∘ guard cs k xs) =
        branch w r ∘ guard ds k xs := by
      funext a
      exact (move_guard h ih (runs_branch _ _ _)).determined (runs_branch _ _ _)
    rw [same]
    exact branches w r _ _

/-- An intermediate order cannot alter the saved result, even at a
blocked branch. -/
theorem through (h : cs.Perm ds) (j : ds.Perm es) (old : Runs w r (place cs k xs) f) :
    move j k (move h k f) = move (h.trans j) k f :=
  (valid j (valid h old)).determined (valid _ old)

theorem back (h : cs.Perm ds) (old : Runs w r (place cs k xs) f) :
    move h.symm k (move h k f) = f :=
  (valid h.symm (valid h old)).determined old

/-! ## Histories and wake-up -/

/-- Each answer, unsuccessful leaf or open question travels together
with its own list of earlier decisions, in the order stored at that leaf. -/
def histories : Saved → Multiset (Option (Board ⊕ Query) × Reads Reply)
  | .answer a r => {(some (.inl a), r)}
  | .noneLeft r => {(none, r)}
  | .wait q _ r => {(some (.inr q), r)}
  | .both l t => histories l + histories t

private theorem collect_row {A : Type} (collect : Saved → Multiset A)
    (join : ∀ t u, collect (.both t u) = collect t + collect u)
    (cs : List Int) (z : Int → Saved) (tail : Saved) :
    collect (savedFork.row (cs.map z) tail) =
      (cs : Multiset Int).bind (collect ∘ z) + collect tail := by
  induction cs with
  | nil => simp [Fork.row]
  | cons c cs ih =>
    rw [← Multiset.cons_coe, Multiset.cons_bind, add_assoc, ← ih]
    exact join _ _

private theorem keep_collection {A : Type} (h : cs.Perm ds)
    (collect : Saved → Multiset A)
    (join : ∀ t u, collect (.both t u) = collect t + collect u)
    (blocked : ∀ k xs c r (t : Reply (c,xs) → Job), guard cs k xs c = .ask (c,xs) t →
      collect (.wait (c,xs) (underGuard (rebind h k) t) r) = collect (.wait (c,xs) t r))
    (old : Runs w r (place cs k xs) f) :
    collect (move h k f) = collect f := by
  induction k generalizing r xs f with
  | zero => rfl
  | succ k ih =>
    rw [split_tree old, move, Fork.reorder_row, collect_row _ join, collect_row _ join,
      Multiset.coe_eq_coe.mpr h]
    congr 2
    funext a
    suffices ∀ t, Runs w r (guard cs k xs a) t →
        collect (next (rebind h k) (move h k) t) = collect t from
      this _ (runs_branch w r _)
    intro t H
    cases H with
    | stop => exact blocked k xs a r _ rfl
    | @reply _ _ dec _ _ _ child =>
      change Decidable (ScanSafe a xs 1) at dec
      cases dec with
      | isFalse _ => cases child; rfl
      | isTrue _ =>
        change Runs w _ (place cs k (a :: xs)) _ at child
        rw [next_success h child]
        exact ih child

theorem keep_histories (h : cs.Perm ds) (old : Runs w r (place cs k xs) f) :
    histories (move h k f) = histories f :=
  keep_collection h histories (fun _ _ => rfl) (fun _ _ _ _ _ _ => rfl) old

private theorem consumed (t : Saved) :
    (t.consumed : Multiset (Sigma Reply)) =
      (histories t).bind (fun v => (v.2 : Multiset (Sigma Reply))) := by
  induction t with
  | answer | noneLeft | wait => simp [Tree.consumed, histories]
  | both _ _ l r =>
    rw [Tree.consumed, histories, ← Multiset.coe_add, Multiset.add_bind, l, r]

theorem reads_perm (h : cs.Perm ds) (old : Runs w r (place cs k xs) f) :
    (move h k f).consumed.Perm f.consumed := by
  apply Multiset.coe_eq_coe.mp
  rw [consumed, consumed f, keep_histories h old]

/-- Every old decision, even on a failed path, has to survive at the
new table. Decisions outside the explored guard histories are unrestricted. -/
theorem wake_iff (h : cs.Perm ds) (old : Runs w r (place cs k xs) f) (v : Known Reply) :
    (∃ next, Resumes v (move h k f) next) ↔ Current v f.consumed := by
  rw [Tree.resume_iff]
  simp only [Current, (reads_perm h old).mem_iff]

/-- The order change and a permitted resumption commute on the whole
frontier. The new table can leave some requests unanswered again. -/
theorem wake (h : cs.Perm ds) (old : Runs w r (place cs k xs) f) (advance : Resumes v f g) :
    Resumes v (move h k f) (move h k g) := by
  obtain ⟨after, moved⟩ := (wake_iff h old v).mpr (Tree.resume_iff _ _ |>.mp ⟨g, advance⟩)
  have fresh := (old.replay_iff.mp advance).2.2
  have fresh' := ((valid h old).replay_iff.mp moved).2.2
  rw [← fresh'.determined (valid h fresh)]
  exact moved

theorem wake_exact (h : cs.Perm ds) (old : Runs w r (place cs k xs) f) :
    Resumes v (move h k f) g ↔ ∃ before, Resumes v f before ∧ move h k before = g := by
  constructor
  · intro step
    have fresh := ((valid h old).replay_iff.mp step).2.2
    have backStep := wake h.symm (valid h old) step
    rw [back h old] at backStep
    exact ⟨_, backStep, back h.symm fresh⟩
  · rintro ⟨before, step, rfl⟩
    exact wake h old step


/-! ## When some reads are withdrawn -/

open Classical in
private noncomputable def survivors (v : Known Reply) : Saved → Multiset (Board ⊕ Query)
  | .answer b r => if Current v r then {.inl b} else 0
  | .noneLeft _ => 0
  | .both l t => survivors v l + survivors v t
  | .wait q t r => if Current v r then observe v (.ask q t) else 0

private theorem retains {out : Revision Query Reply Board} (updated : Revises v f out) :
    out.retained.map OpenBag.project = survivors v f := by
  induction updated with
  | answer h => simp [Revision.retained, visible, OpenBag.project, survivors, h]
  | failed | lostFailure => simp [Revision.retained, visible, survivors]
  | lostAnswer h | lostWait h => simp [Revision.retained, survivors, h]
  | both _ _ l r => simp [Revision.retained, Multiset.map_add, survivors, l, r]
  | wake h step =>
    rw [Revision.retained, step.visible_eq, survivors, ite_eq_left h]
    rfl

private theorem guard_perm (h : cs.Perm ds) (v : Known Reply) (k : Nat) (xs : Board) (c : Int) :
    observe v (guard cs k xs c) = observe v (guard ds k xs c) := by
  cases e : v (c,xs) with
  | none => simp [guard, observe, run, e, OpenBag.project]
  | some a =>
    simp only [guard, observe, run, e]
    change Decidable (ScanSafe c xs 1) at a
    cases a with
    | isTrue _ => exact open_perm h v _ _
    | isFalse _ => rfl

/-- After a withdrawal both orders retain exactly the same bag of
answers and open questions. Reassembly of the whole frontier can fail
on both sides, including when only a failed branch lost its support. -/
theorem revision (h : cs.Perm ds) (old : Runs w r (place cs k xs) f)
    {l t : Revision Query Reply Board} (before : Revises v f l)
    (after : Revises v (move h k f) t) :
    t.retained.map OpenBag.project = l.retained.map OpenBag.project ∧
    ((∃ g, t.whole = some g) ↔ ∃ g, l.whole = some g) := by
  constructor
  · rw [retains after, retains before]
    refine keep_collection h (survivors v) (fun _ _ => rfl) ?_ old
    intro k xs c r t ht
    rw [survivors, survivors]
    split
    · change observe v (beneath (rebind h k) (.ask (c,xs) t)) = observe v (.ask (c,xs) t)
      rw [← ht, under_guard]
      exact guard_perm h.symm v k xs c
    · rfl
  · rw [after.whole_iff, before.whole_iff, ← Tree.resume_iff, wake_iff h old]

/-! ## An ordered caller -/

/-- Answers that can be delivered in clause order without passing a wait. -/
def available : Saved → List Board
  | .answer b _ => [b]
  | .noneLeft _ | .wait .. => []
  | .both l t =>
    match finished l with
    | none => available l
    | some bs => bs ++ available t

theorem done {bs : List Board} (hf : finished f = some bs) : available f = bs := by
  induction f generalizing bs with
  | answer | noneLeft => cases hf; rfl
  | wait => cases hf
  | both l t _ ih =>
    rw [finished] at hf
    cases a : finished l <;> cases b : finished t <;> rw [a,b] at hf <;> cases hf
    rw [available, a]
    exact congrArg (_ ++ ·) (ih b)

private theorem keeps_finished (step : Resumes v f g) {bs : List Board}
    (hf : finished f = some bs) : finished g = some bs := by
  induction step generalizing bs with
  | keep | still => exact hf
  | wake => cases hf
  | @pair l t _ _ _ _ ih it =>
    rw [finished] at hf
    cases a : finished l <;> cases b : finished t <;> rw [a,b] at hf <;> cases hf
    rw [finished, ih a, it b]
    rfl

theorem grows (step : Resumes v f g) : available f <+: available g := by
  induction step with
  | keep | still | wake => simp [available]
  | @pair l t l' t' pair _ ih it =>
    rw [available, available]
    cases a : finished l with
    | some rows =>
      rw [keeps_finished pair a]
      exact (List.prefix_append_right_inj rows).mpr it
    | none =>
      cases b : finished l' with
      | none => exact ih
      | some rows =>
        rw [done b] at ih
        exact List.prefix_append_of_prefix ih

/-- A prefix can be kept for every permitted future, including leaving
all the current questions open, exactly when it already fits in front
of the first wait in the receiving order. -/
theorem issued_iff (h : cs.Perm ds) (old : Runs w [] (place cs k xs) f)
    {shown : List Board} (sent : shown <+: available f) :
    (∀ v g, Resumes v f g → shown <+: available g ∧ shown <+: available (move h k g)) ↔
      shown <+: available (move h k f) := by
  constructor
  · intro all
    have same : Refines w w := fun _ _ e => e
    have still : Resumes w f f :=
      old.replay_iff.mpr ⟨by simp [Current], same.preserves _, old⟩
    exact (all w f still).2
  · intro now v g step
    exact ⟨sent.trans (grows step), now.trans (grows (wake h old step))⟩

/-- When all the remaining decisions arrive, both readers can deliver
their suffix without repeating any of the published boards. -/
theorem suffix (h : cs.Perm ds) (old : Runs w [] (place cs k xs) f)
    {shown : List Board} (sent : shown <+: available f)
    (fits : shown <+: available (move h k f)) (step : Resumes full f g) :
    ∃ left right, finished g = some (shown ++ left) ∧
      finished (move h k g) = some (shown ++ right) ∧ left.Perm right := by
  have doneL := (Queens.resume old).2 g step
  have doneR := (Queens.resume (valid h old)).2 _ (wake h old step)
  rw [erasure] at doneL doneR
  obtain ⟨left,hl⟩ := sent.trans (grows step)
  obtain ⟨right,hr⟩ := fits.trans (grows (wake h old step))
  rw [done doneL] at hl
  rw [done doneR] at hr
  refine ⟨left,right,by rw [hl,doneL], by rw [hr,doneR], ?_⟩
  apply (List.perm_append_left_iff shown).mp
  rw [hl, hr]
  exact stream_perm h k xs

/-! ## Distinguishing observations -/

def onlyThree : Known Reply := fun u => if u.1 = 3 then some (indexed u) else none

theorem lastThree : [3, 1, (1 : Int)].Perm [1, 1, 3] :=
  (List.Perm.swap 1 3 [1]).trans (.cons 1 (.swap 1 3 []))

/-- Moving 3 past two copies of 1 moves its answer behind two waits.
Both copies of 1 will fail. The final stream and the open bag agree,
while the prefix available to a reader that stops at a wait changes. -/
theorem prefix_changes :
    ∃ t, Runs onlyThree [] (place [3,1,1] 1 [1]) t ∧
      available t = [[3,1]] ∧ available (move lastThree 1 t) = [] ∧
      (pending (visible (move lastThree 1 t))).card = 2 ∧
      observe onlyThree (place [3,1,1] 1 [1]) = observe onlyThree (place [1,1,3] 1 [1]) ∧
      stream [3,1,1] 1 [1] = [[3,1]] ∧ stream [1,1,3] 1 [1] = [[3,1]] := by
  have earlier : ∃ t, Runs onlyThree [] (place [3,1,1] 1 [1]) t ∧ available t = [[3,1]] :=
    ⟨_, .fork (.reply (a := indexed (3, [1])) rfl .done)
      (.fork (.stop rfl) (.fork (.stop rfl) .failed)), rfl⟩
  have later : ∃ t, Runs onlyThree [] (place [1,1,3] 1 [1]) t ∧ available t = [] :=
    ⟨_, .fork (.stop rfl) (.fork (.stop rfl)
      (.fork (.reply (a := indexed (3, [1])) rfl .done) .failed)), rfl⟩
  obtain ⟨t, old, early⟩ := earlier
  obtain ⟨u, now, late⟩ := later
  refine ⟨t, old, early, ?_, ?_, open_perm lastThree _ _ _, rfl, rfl⟩
  · rw [(valid lastThree old).determined now, late]
  · rw [(valid lastThree old).visible_eq]
    exact (rejected_pending 2).2.1

/-- A wait before the first placement stores a continuation which
itself chooses columns. Reordering the outer siblings alone would leave
the first two completed boards in the wrong order. -/
theorem inside_wait :
    let h : [1,3,(5 : Int)].Perm [1,5,3] := .cons 1 (.swap 5 3 [])
    ∃ t g, Runs (fun _ => none) [] (place [1,3,5] 2 []) t ∧
      finished t = none ∧ Resumes full t g ∧
      Resumes full (move h 2 t) (move h 2 g) ∧
      (finished g).map (List.take 2) = some [[3,1],[5,1]] ∧
      (finished (move h 2 g)).map (List.take 2) = some [[5,1],[3,1]] := by
  intro h
  have saved : ∃ t, Runs (fun _ => none) [] (place [1,3,5] 2 []) t ∧ finished t = none :=
    ⟨_, .fork (.stop rfl) (.fork (.stop rfl) (.fork (.stop rfl) .failed)), rfl⟩
  obtain ⟨t, old, paused⟩ := saved
  obtain ⟨⟨g, step⟩, left⟩ := Queens.resume old
  have right := (Queens.resume (valid h old)).2 _ (wake h old step)
  refine ⟨t, g, old, paused, step, wake h old step, ?_, ?_⟩
  · rw [left g step, erasure, operational]; rfl
  · rw [right, erasure, operational]; rfl
/-- Losing just the replies rejecting the two copies of 1 blocks
whole resumption. The positive answer remains independently justified
after the move. -/
theorem failed_reads :
    ∃ t out, Runs full [] (place [3,1,1] 1 [1]) t ∧
      Revises onlyThree (move lastThree 1 t) out ∧
      out.retained.map OpenBag.project = {.inl [3,1]} ∧
      ¬ ∃ g, Resumes onlyThree (move lastThree 1 t) g := by
  let yes : Reads Reply := [⟨(3, [1]), indexed (3, [1])⟩]
  let no : Reads Reply := [⟨(1, [1]), indexed (1, [1])⟩]
  let t : Saved := .both (.answer [3,1] yes) (.both (.noneLeft no)
    (.both (.noneLeft no) (.noneLeft [])))
  have old : Runs full [] (place [3,1,1] 1 [1]) t :=
    .fork (.reply (a := indexed (3, [1])) rfl .done)
      (.fork (.reply (a := indexed (1, [1])) rfl .failed)
        (.fork (.reply (a := indexed (1, [1])) rfl .failed) .failed))
  have ok : Current onlyThree yes := by simp [yes, onlyThree, Current]
  have lost : ¬ Current onlyThree no := by simp [no, onlyThree, Current]
  have update : ∃ report, Revises onlyThree t report ∧
      report.retained.map OpenBag.project = {.inl [3,1]} ∧ report.whole = none := by
    refine ⟨_, .both (.answer ok) (.both (.lostFailure lost)
      (.both (.lostFailure lost) (.failed (by simp [Current])))), ?_, rfl⟩
    simp [Revision.retained, visible, OpenBag.project]
  obtain ⟨before, revised, kept, misses⟩ := update
  obtain ⟨out, after⟩ := (move lastThree 1 t).revision onlyThree
  obtain ⟨same, whole⟩ := revision lastThree old revised after
  refine ⟨t, out, old, after, same.trans kept, ?_⟩
  rw [Tree.resume_iff, ← after.whole_iff, whole, misses]
  simp

/-- Even equal columns exchange positions with other columns. Their
relative ranks determine which wait the new menu takes. -/
theorem ranks :
    (moveSlot lastThree ⟨0, by decide⟩).val = 2 ∧
    (moveSlot lastThree ⟨1, by decide⟩).val = 0 ∧
    (moveSlot lastThree ⟨2, by decide⟩).val = 1 := by decide +kernel

#print axioms slot_label
#print axioms slot_through
#print axioms wait_at
#print axioms valid
#print axioms through
#print axioms back
#print axioms keep_histories
#print axioms wake_iff
#print axioms wake_exact
#print axioms revision
#print axioms issued_iff
#print axioms suffix
#print axioms prefix_changes
#print axioms inside_wait
#print axioms failed_reads
#print axioms ranks

end Mettapedia.Languages.MeTTa.PrimeCandidates.Trinity.Queens.Frontier

namespace Mettapedia.Languages.MeTTa.PrimeCandidates.Trinity.Queens.Natural

open Mettapedia.Languages.MeTTa.Relay Handler AllResults RequestFrontier
open Mettapedia.Algorithms.NQueensSummary (ScanSafe Separated)

/-- A rejection identifies both the earlier row and how that row attacks
the proposed column. Different earlier rows can supply different proofs. -/
inductive Clash : Nat → Nat → List Nat → Type where
  | col {q d xs} : Clash q d (q :: xs)
  | up {r d xs} : Clash (r+d) d (r :: xs)
  | down {q d xs} : Clash q d ((q+d) :: xs)
  | next {q d r xs} : Clash q (d+1) xs → Clash q d (r :: xs)

variable {q d : Nat} {xs : List Nat}

theorem clash_iff : Nonempty (Clash q d xs) ↔ ¬ ScanSafe q (widen xs) d := by
  constructor
  · rintro ⟨hit⟩
    induction hit with
    | col => exact fun safe => safe.1 rfl
    | up => exact fun safe => safe.2.1 (by dsimp only; omega)
    | down => exact fun safe => safe.2.2.1 (by dsimp only; omega)
    | next _ ih => exact fun safe => ih safe.2.2.2
  · induction xs generalizing d with
    | nil => exact fun h => False.elim (h trivial)
    | cons r rs ih =>
      change ¬ScanSafe q ((r : Int) :: widen rs) d → _
      intro bad
      by_cases col : q = r
      · subst r; exact ⟨.col⟩
      by_cases up : q = r+d
      · subst q; exact ⟨.up⟩
      by_cases down : r = q+d
      · subst r; exact ⟨.down⟩
      obtain ⟨tail⟩ := ih (d := d+1) (fun ok => bad ⟨by omega, by omega, by omega, ok⟩)
      exact ⟨.next tail⟩

def Clash.offset : {q d : Nat} → {xs : List Nat} → Clash q d xs → Nat
  | _, _, _, .col | _, _, _, .up | _, _, _, .down => 0
  | _, _, _, .next t => t.offset + 1

/-- Search from the nearest queen towards the oldest. -/
def firstHit (q : Nat) : (d : Nat) → (xs : List Nat) → Option (Clash q d xs)
  | _, [] => none
  | d, r :: rs =>
    if hc : q = r then some (hc ▸ (Clash.col (q := q) (d := d) (xs := rs)))
    else if hu : q = r+d then some (hu ▸ (Clash.up (r := r) (d := d) (xs := rs)))
    else if hd : r = q+d then some (hd ▸ (Clash.down (q := q) (d := d) (xs := rs)))
    else (firstHit q (d+1) rs).map .next

theorem earliest (hit : Clash q d xs) :
    ∃ first, firstHit q d xs = some first ∧ first.offset ≤ hit.offset := by
  induction xs generalizing d with
  | nil => cases hit
  | cons r rs ih =>
    rw [firstHit]
    by_cases col : q = r
    · subst r
      exact ⟨.col, by simp, Nat.zero_le _⟩
    rw [dite_eq_right col]
    by_cases up : q = r+d
    · subst q
      exact ⟨.up, by simp, Nat.zero_le _⟩
    rw [dite_eq_right up]
    by_cases down : r = q+d
    · subst r
      exact ⟨.down, by simp, Nat.zero_le _⟩
    rw [dite_eq_right down]
    cases hit with
    | col | up | down => contradiction
    | next tail =>
      obtain ⟨first, h, least⟩ := ih tail
      exact ⟨.next first, by simp [h], Nat.succ_le_succ least⟩

theorem no_hit : firstHit q d xs = none ↔ Nonempty (Clear q d xs) := by
  rw [clear_iff]
  constructor
  · intro no
    by_contra bad
    obtain ⟨hit⟩ := clash_iff.mpr bad
    obtain ⟨_, found, _⟩ := earliest hit
    simp [no] at found
  · intro good
    cases firstHit q d xs with
    | none => rfl
    | some hit => exact False.elim (clash_iff.mp ⟨hit⟩ good)

/-- Evidence for the exact column and board of a frontier question.
Missing answers belong to the partial reply table. -/
inductive GuardEvidence : Query → Type where
  | clear {q : Nat} {xs : List Nat} : Clear q 1 xs → GuardEvidence (q, widen xs)
  | clash {q : Nat} {xs : List Nat} : Clash q 1 xs → GuardEvidence (q, widen xs)

@[instance_reducible] def decision : {u : Query} → GuardEvidence u → Reply u
  | _, .clear good => isTrue (clear_iff.mp ⟨good⟩)
  | _, .clash bad => isFalse (clash_iff.mp ⟨bad⟩)

def GuardEvidence.origin : {u : Query} → GuardEvidence u → Option Nat
  | _, .clear _ => none
  | _, .clash hit => some hit.offset

def decisions (e : Known GuardEvidence) : Known Reply := fun u => (e u).map decision

/-- At the yes/no observation every old read must still have evidence.
It may now be a different proof of the same rejection. -/
theorem decisions_current (e : Known GuardEvidence) (r : Reads Reply) :
    Current (decisions e) r ↔ ∀ u ∈ r, ∃ t, e u.1 = some t := by
  unfold Current
  apply forall_congr'
  intro u
  apply forall_congr'
  intro _
  cases h : e u.fst with
  | none => simp [decisions, h]
  | some t => simp [decisions, h, Subsingleton.elim (decision t) u.snd]

open Frontier

/-- For a changed menu and a changed evidence table, the erased
frontier can wake iff all previously used questions still have replies.
A missing reply remains distinct from a certified attack. -/
theorem wake_with_evidence {cs ds : List Int} {n : Nat} {b : Board} {r : Reads Reply}
    {f : Saved} (h : cs.Perm ds) (earlier later : Known GuardEvidence)
    (old : Runs (decisions earlier) r (place cs n b) f) :
    (∃ g, Resumes (decisions later) (move h n f) g) ↔
      ∀ u ∈ f.consumed, ∃ t, later u.1 = some t := by
  rw [wake_iff h old, decisions_current]

/-- Replacing one certificate by another at the same question preserves
the entire table of choices seen by the yes/no reader. -/
theorem change_reason {u : Query} (a b : GuardEvidence u) (w : Known GuardEvidence) :
    decisions (learn w u a) = decisions (learn w u b) := by
  funext x
  by_cases hx : x = u
  · subst x
    simp [decisions, learn, Subsingleton.elim (decision a) (decision b)]
  · simp [decisions, learn, Function.update_of_ne hx]

/-- On the legal suffix [1,3], column 1 repeats the nearest queen's
column and is also two steps down from the older queen. Replacing the
nearest hit by the other one changes the provenance of the rejection. -/
theorem different_origins :
    let u : Query := (1, widen [1,3])
    let near : GuardEvidence u := .clash (.col (q := 1) (xs := [3]))
    let far : GuardEvidence u := .clash (.next (r := 1) (.down (q := 1) (xs := [])))
    let before := learn (fun _ => none) u near
    let later := learn (fun _ => none) u far
    Separated u.2 ∧ firstHit 1 1 [1,3] = some .col ∧
    near.origin = some 0 ∧ far.origin = some 1 ∧
    decisions before = decisions later ∧
    Current (decisions later) [⟨u, decision near⟩] ∧ ¬ Current later [⟨u, near⟩] := by
  intro u near far before later
  have different : far ≠ near := fun h =>
    (by decide : (some 1 : Option Nat) ≠ some 0) (congrArg GuardEvidence.origin h)
  refine ⟨?_, rfl, rfl, rfl, change_reason near far _, ?_, ?_⟩
  · change Separated [(1 : Int),3]
    rw [Mettapedia.Algorithms.NQueensSummary.separated_cons_iff]
    exact ⟨by decide, by simp [Separated]⟩
  · rw [decisions_current]
    simp [later, learn]
  · simp [Current, later, learn, different]

/-- At positive distance a row cannot attack the same column in two
different ways. Thus the offset determines the complete clash witness. -/
theorem Clash.offset_injective (pos : 0 < d) :
    Function.Injective (Clash.offset (q := q) (d := d) (xs := xs)) := by
  have unique {a : Nat} {s : List Nat} (x : Clash a d s)
      {b : Nat} {t : List Nat} (y : Clash b d t)
      (h : a = b) (e : s = t) (o : x.offset = y.offset) : HEq x y := by
    induction x generalizing b t with
    | col | up | down =>
      cases y <;> simp only [List.cons.injEq] at e <;> simp only [Clash.offset] at o
      all_goals first | omega | obtain ⟨rfl,rfl⟩ := e; rfl | obtain rfl := h; obtain ⟨_,rfl⟩ := e; rfl
    | next x ih =>
      cases y with
      | col | up | down => simp [Clash.offset] at o
      | next y =>
        obtain rfl := h
        obtain ⟨rfl,rfl⟩ := List.cons.inj e
        have eq := ih (by omega) y rfl rfl (Nat.succ.inj o)
        rw [eq_of_heq eq]
  exact fun x y e => eq_of_heq (unique x y rfl rfl e)

/-- For a fixed question the clear witness is unique. Each alternative
rejection has its own row. Witness comparison is therefore decidable
without assuming a global proof irrelevance principle for these types. -/
theorem GuardEvidence.origin_injective {u : Query} :
    Function.Injective (GuardEvidence.origin (u := u)) := by
  have same {i j : Nat} {s t : List Nat}
      (e : ((i : Int), widen s) = ((j : Int), widen t)) : i = j ∧ s = t := by
    obtain ⟨a,b⟩ := Prod.mk.inj e
    exact ⟨by exact_mod_cast a, (List.map_injective_iff (f := fun x : Nat => (x : Int))).mpr
      Nat.cast_injective b⟩
  have unique {a : Query} (x : GuardEvidence a) {b : Query} (y : GuardEvidence b)
      (h : a = b) (o : x.origin = y.origin) : HEq x y := by
    cases x with
    | clear x =>
      cases y with
      | clear y =>
        obtain ⟨rfl,rfl⟩ := same h
        exact heq_of_eq (congrArg GuardEvidence.clear (Subsingleton.elim x y))
      | clash => cases o
    | clash x =>
      cases y with
      | clear => cases o
      | clash y =>
        obtain ⟨rfl,rfl⟩ := same h
        exact heq_of_eq (congrArg GuardEvidence.clash
          (Clash.offset_injective Nat.zero_lt_one (Option.some.inj o)))
  exact fun x y e => eq_of_heq (unique x y rfl e)

instance (u : Query) : DecidableEq (GuardEvidence u) :=
  fun x y => decidable_of_iff (x.origin = y.origin) GuardEvidence.origin_injective.eq_iff

#print axioms Clash.offset_injective
#print axioms GuardEvidence.origin_injective

/-! ## Repair and permutation with the original evidence retained -/

namespace Recorded

open RetainedAnswers
open RequestFrontier.Saved

abbrev Checked := Program Query GuardEvidence Board
abbrev Record := RequestFrontier.Saved Query GuardEvidence Board

/-- Attach the actual replies to the request interface. Only the guard
sees the yes-or-no projection. The recorder keeps the evidence itself. -/
def withEvidence : Job → Checked
  | .ret b => .ret b
  | .fail => .fail
  | .choose p r => .choose (withEvidence p) (withEvidence r)
  | .ask u k => .ask u fun e => withEvidence (k (decision e))

theorem same_observation (w : Known GuardEvidence) (p : Job) :
    (run w (withEvidence p)).map OpenBag.project = observe (decisions w) p := by
  unfold observe
  induction p with
  | ret | fail => rfl
  | choose p r ip ir => simp [withEvidence, run, ip, ir]
  | ask u k ih =>
    cases h : w u with
    | none => simp [withEvidence, decisions, run, h, OpenBag.project]
    | some a => simpa [withEvidence, decisions, run, h] using ih (decision a)

def codeFork : Fork Checked where
  join := .choose
  left | .choose p _ => p | t => t
  right | .choose _ q => q | t => t
  first _ _ := rfl
  rest _ _ := rfl

def recordFork : Fork Record where
  join := .fork
  left | .fork l _ => l | t => t
  right | .fork _ r => r | t => t
  first _ _ := rfl
  rest _ _ := rfl

def onClear {X : Type} (visit : X → X) {u : Query} (a : GuardEvidence u) (x : X) : X :=
  match decision a with
  | .isTrue _ => visit x
  | .isFalse _ => x

def onCode (visit : Checked → Checked) : Checked → Checked
  | .ask u k => .ask u (fun a => onClear visit a (k a))
  | t => t

def onRecord (visit : Checked → Checked) (move : Record → Record) : Record → Record
  | .waiting u k => .waiting u (fun a => onClear visit a (k a))
  | .used u k a t => .used u (fun b => onClear visit b (k b)) a (onClear move a t)
  | t => t

variable {cs ds : List Int}

def reorderCode (h : cs.Perm ds) : Nat → Checked → Checked
  | 0, t => t
  | k+1, t => codeFork.reorder h (onCode (reorderCode h k)) t

def reorderRecord (h : cs.Perm ds) : Nat → Record → Record
  | 0, t => t
  | k+1, t => recordFork.reorder h (onRecord (reorderCode h k) (reorderRecord h k)) t

private theorem code_row (cols : List Int) (f : Int → Job) :
    withEvidence (syntaxFork.row (cols.map f) .fail) =
      codeFork.row (cols.map (withEvidence ∘ f)) .fail := by
  induction cols with
  | nil => rfl
  | cons c cs ih => exact congrArg (Program.choose (withEvidence (f c))) ih

private theorem record_row (w : Known GuardEvidence) (cols : List Int) (f : Int → Checked) :
    save w (codeFork.row (cols.map f) .fail) =
      recordFork.row (cols.map (save w ∘ f)) .failed := by
  induction cols with
  | nil => rfl
  | cons c cs ih => exact congrArg (RequestFrontier.Saved.fork (save w (f c))) ih

private theorem use_reply (h : cs.Perm ds) (k : Nat)
    (ih : ∀ b, reorderCode h k (withEvidence (place cs k b)) = withEvidence (place ds k b))
    (b : Board) (c : Int) :
    onCode (reorderCode h k) (withEvidence (guard cs k b c)) =
      withEvidence (guard ds k b c) := by
  rw [Frontier.guard, Frontier.guard, withEvidence, withEvidence, onCode]
  congr 1
  funext a
  unfold onClear
  by_cases ok : ScanSafe c b 1
  · rw [Subsingleton.elim (decision a) (isTrue ok)]
    exact ih _
  · rw [Subsingleton.elim (decision a) (isFalse ok)]

/-- Moving prior to a reply changes the ordering under its binder. -/
theorem code (h : cs.Perm ds) (k : Nat) (b : Board) :
    reorderCode h k (withEvidence (place cs k b)) = withEvidence (place ds k b) := by
  induction k generalizing b with
  | zero => rfl
  | succ k ih =>
    rw [clause, clause, code_row, code_row, reorderCode, Fork.reorder_row]
    congr 2
    exact funext (use_reply h k ih b)

/-- Neither a table nor the original caller is an input to the move.
The equality compares even the stored witnesses on unsuccessful paths. -/
theorem saved (h : cs.Perm ds) (w : Known GuardEvidence) (k : Nat) (b : Board) :
    reorderRecord h k (save w (withEvidence (place cs k b))) =
      save w (withEvidence (place ds k b)) := by
  induction k generalizing b with
  | zero => rfl
  | succ k ih =>
    rw [clause, clause, code_row, code_row, record_row, record_row,
      reorderRecord, Fork.reorder_row]
    congr 2
    funext c
    have eq := use_reply h k (code h k) b c
    simp only [Function.comp_apply]
    rw [← eq, Frontier.guard, withEvidence, onCode, save, save]
    cases hw : w (c, b) with
    | none => rfl
    | some a =>
      simp only [onRecord]
      congr 1
      unfold onClear
      by_cases ok : ScanSafe c b 1
      · rw [Subsingleton.elim (decision a) (isTrue ok)]
        change reorderRecord h k (save w (withEvidence (place cs k (c :: b)))) =
          save w (reorderCode h k (withEvidence (place cs k (c :: b))))
        rw [ih, code]
      · rw [Subsingleton.elim (decision a) (isFalse ok)]

/-- Both orders of operations produce the same entire record, even on
withdrawal or replacement of a rejecting witness. -/
theorem repair_square
    (h : cs.Perm ds) (w v : Known GuardEvidence) (k : Nat) (b : Board) :
    let t := save w (withEvidence (place cs k b))
    repair v (reorderRecord h k t) = reorderRecord h k (repair v t) ∧
      cut v (reorderRecord h k t) = reorderRecord h k (cut v t) := by
  simp only [saved h, repair_save, cut_save, and_self]

#print axioms same_observation
#print axioms code
#print axioms saved
#print axioms repair_square

end Recorded

#print axioms clash_iff
#print axioms earliest
#print axioms no_hit
#print axioms wake_with_evidence
#print axioms change_reason
#print axioms different_origins

end Mettapedia.Languages.MeTTa.PrimeCandidates.Trinity.Queens.Natural
