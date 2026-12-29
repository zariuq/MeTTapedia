module

public import Mathlib.Data.List.Basic
import all Init.Data.List.Sort.Basic
public import Mathlib.Logic.Function.Basic

/-!
# Comparing terms after removing a common prefix

A view exposes at most one frame of a term. The frame includes everything
the order needs to know before comparing the selected child. A private
index remembers how far a run continues and a shorter distance that can
be covered at once. Both distances below count frames *after* the first.
A new entry can join two equally long links to obtain distances 1, 3,
7, and so on. The table can stop growing at any point.

Only the frame law depends on a client's order. The table does not rely
on an ordering of keys, a bound on term depth, or sharing between the
two terms. The handles must keep their meaning during one use of the
index. Replacing the view requires reestablishing its invariant.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Machines.Order.Spine

universe u v w

structure Link (K : Type u) (A : Type v) where
  frame : K
  child : A
  span : Nat
  jump : A
  depth : Nat

abbrev Table (K : Type u) (A : Type v) := A → Option (Link K A)
abbrev View (K : Type u) (A : Type v) := A → Option (K × A)

variable {K : Type u} {A : Type v} {R : Type w}
  {m t : Table K A} {view : View K A} {k : K} {x y z : A} {i j : Nat}

/-- Only single edges, independent of the shortcut chosen by the index. -/
inductive Trail (m : Table K A) (k : K) : Nat → A → A → Prop
  | stop (x : A) : Trail m k 0 x x
  | step {n : Nat} {x y : A} {e : Link K A} (at_x : m x = some e) (same : e.frame = k)
      (rest : Trail m k n e.child y) : Trail m k (n+1) x y

theorem Trail.append (a : Trail m k i x y) (b : Trail m k j y z) :
    Trail m k (i+j) x z := by
  induction a with
  | stop => simpa using b
  | step at_x same _ ih =>
    rw [Nat.succ_add]
    exact .step at_x same (ih b)

theorem Trail.split (a : Trail m k i x y) (h : j ≤ i) :
    ∃ z, Trail m k j x z ∧ Trail m k (i-j) z y := by
  induction j generalizing i x with
  | zero => exact ⟨_, .stop _, a⟩
  | succ j ih =>
    cases a with
    | stop => omega
    | step at_x same rest =>
      obtain ⟨z, left, right⟩ := ih rest (Nat.le_of_succ_le_succ h)
      exact ⟨z, .step at_x same left, by simpa using right⟩

theorem Trail.unique (a : Trail m k i x y) (b : Trail m k i x z) : y = z := by
  induction a with
  | stop => cases b; rfl
  | step at_x _ _ ih =>
    cases b with
    | step there _ rest =>
      cases Option.some.inj (at_x.symm.trans there)
      exact ih rest

def Extends (m t : Table K A) : Prop := ∀ ⦃x e⦄, m x = some e → t x = some e

theorem Trail.keep (a : Trail m k i x y) (h : Extends m t) : Trail t k i x y := by
  induction a with
  | stop => exact .stop _
  | step at_x same _ ih => exact .step (h at_x) same ih

structure Valid (view : View K A) (m : Table K A) (x : A) (e : Link K A) : Prop where
  visible : view x = some (e.frame, e.child)
  shorter : e.span ≤ e.depth
  jump : Trail m e.frame e.span e.child e.jump
  next : ∀ n, e.depth = n+1 →
    ∃ b, m e.child = some b ∧ b.frame = e.frame ∧ b.depth = n

def Good (view : View K A) (m : Table K A) : Prop := ∀ ⦃x e⦄, m x = some e → Valid view m x e

theorem empty (v : View K A) : Good v (fun _ => none) := by
  intro _ _ h
  cases h

theorem Valid.keep {e : Link K A} (valid : Valid view m x e) (h : Extends m t) :
    Valid view t x e := by
  refine ⟨valid.visible, valid.shorter, valid.jump.keep h, ?_⟩
  intro n eq
  obtain ⟨b, found, key, height⟩ := valid.next n eq
  exact ⟨b, h found, key, height⟩

variable [DecidableEq K]

def read (m : Table K A) (k : K) (x : A) : Option (Link K A) :=
  (m x).filter (fun e => decide (e.frame = k))

theorem reading {e : Link K A} (h : read m k x = some e) :
    m x = some e ∧ e.frame = k := by
  simp [read] at h
  exact h

/-- Count a known run from its new root. A single edge is always available. -/
def extend (m : Table K A) (k : K) (x : A) : Link K A :=
  match read m k x with
  | none => ⟨k, x, 0, x, 0⟩
  | some a =>
    let short : Link K A := ⟨k, x, 0, x, a.depth + 1⟩
    if a.span < a.depth then
      match read m k a.jump with
      | none => short
      | some b =>
        if b.span = a.span then ⟨k, x, (a.span + 1) + (b.span + 1), b.jump, a.depth + 1⟩
        else short
    else short

omit [DecidableEq K] in
/-- All recorded heights on a run decrease together. Nothing is required at
the far boundary, which might have been reached with a full table. -/
theorem Good.height (ok : Good view m) {a b : Link K A} (first : m x = some a)
    (walk : Trail m a.frame i a.child y) (before : i < a.depth) (last : m y = some b) :
    i + b.depth + 1 = a.depth := by
  induction i generalizing x y a with
  | zero =>
    cases walk
    obtain ⟨c, atChild, _, size⟩ := (ok first).next (a.depth - 1) (by omega)
    cases Option.some.inj (last.symm.trans atChild)
    omega
  | succ i ih =>
    cases walk with
    | step atChild same rest =>
      obtain ⟨c, hit, _, size⟩ := (ok first).next (a.depth - 1) (by omega)
      cases Option.some.inj (hit.symm.trans atChild)
      rw [← same] at rest
      have := ih hit rest (by omega) last
      omega

omit [DecidableEq K] in
theorem Good.available (ok : Good view m) {a : Link K A} (first : m x = some a)
    (size : i ≤ a.depth) : ∃ y, Trail m a.frame i a.child y := by
  induction i generalizing x a with
  | zero => exact ⟨_, .stop _⟩
  | succ i ih =>
    obtain ⟨c, hit, same, height⟩ := (ok first).next (a.depth - 1) (by omega)
    obtain ⟨z, more⟩ := ih hit (by omega)
    rw [same] at more
    exact ⟨z, .step hit same more⟩

theorem Good.link (ok : Good view m) (atRoot : view x = some (k, y)) :
    Valid view m x (extend m k y) := by
  unfold extend
  split
  · exact ⟨atRoot, Nat.zero_le _, .stop _, by intro n; simp⟩
  next a ha =>
    obtain ⟨left, tag⟩ := reading ha
    subst k
    have short : Valid view m x ⟨a.frame, y, 0, y, a.depth + 1⟩ := by
      refine ⟨atRoot, Nat.zero_le _, .stop _, ?_⟩
      intro n size
      exact ⟨a, left, rfl, Nat.succ.inj size⟩
    split
    next before =>
      split
      · exact short
      next b hb =>
        split
        next equal =>
          obtain ⟨right, key⟩ := reading hb
          have limit := ok.height left (ok left).jump before right
          have bound := (ok right).shorter
          have trail := (ok right).jump
          rw [key] at trail
          refine ⟨atRoot, ?_, ?_, ?_⟩
          · show (a.span + 1) + (b.span + 1) ≤ a.depth + 1
            omega
          · exact (Trail.step left rfl (ok left).jump).append (.step right key trail)
          · intro n size
            exact ⟨a, left, rfl, Nat.succ.inj size⟩
        · exact short
    · exact short

theorem Good.insert [DecidableEq A] (ok : Good view m)
    (unused : m x = none) (atRoot : view x = some (k, y)) :
    Good view (Function.update m x (some (extend m k y))) := by
  have stable : Extends m (Function.update m x (some (extend m k y))) := by
    intro z b h
    have ne : z ≠ x := by rintro rfl; rw [unused] at h; contradiction
    rw [Function.update_of_ne ne]
    exact h
  intro z b h
  by_cases eq : z = x
  · subst z
    rw [Function.update_self] at h
    cases Option.some.inj h
    exact (ok.link atRoot).keep stable
  · rw [Function.update_of_ne eq] at h
    exact (ok h).keep stable

/-- Follow the long link only when it does not overshoot the requested
cut. A missing entry cannot be used to manufacture a child. -/
def descend (m : Table K A) (x : A) (steps : Nat) : Option A :=
  match steps with
  | 0 => some x
  | n+1 =>
    match m x with
    | none => none
    | some e =>
      if e.span ≤ n then descend m e.jump (n - e.span)
      else descend m e.child n
termination_by steps

omit [DecidableEq K] in
theorem Trail.descend_eq (a : Trail m k i x y) (ok : Good view m) :
    descend m x i = some y := by
  induction i using Nat.strongRecOn generalizing x y with
  | ind n ih =>
    cases a with
    | stop => rw [descend]
    | @step n x y e hit tag rest =>
      rw [descend, hit]
      dsimp only
      split
      next fits =>
        obtain ⟨z, first, last⟩ := rest.split fits
        have skip := (ok hit).jump
        rw [tag] at skip
        rw [skip.unique first]
        exact ih _ (by omega) last
      · exact ih _ (by omega) rest

/-- A run can be indexed only on one side, covered up to a shared
subterm, or missing entirely. The first frame is available directly. -/
def count (m : Table K A) (x : A) : Nat := ((m x).map (·.depth)).getD 0

omit [DecidableEq K] in
theorem Good.cut (ok : Good view m) (root : view x = some (k, y)) (fits : i ≤ count m x) :
    ∃ z, Trail m k i y z ∧ descend m y i = some z := by
  obtain ⟨z, path⟩ : ∃ z, Trail m k i y z := by
    unfold count at fits
    cases hit : m x with
    | none =>
      simp [hit] at fits
      subst i
      exact ⟨_, .stop _⟩
    | some a =>
      simp [hit] at fits
      cases Option.some.inj ((ok hit).visible.symm.trans root)
      exact ok.available hit fits
  exact ⟨z, path, path.descend_eq ok⟩

/-- Only peeling frames with the same key is permitted. The result may
be a comparison, an equality test or another paired observation. -/
def Preserves (v : View K A) (observe : A → A → R) : Prop :=
  ∀ ⦃k x y l r⦄, v x = some (k, l) → v y = some (k, r) → observe x y = observe l r

variable {observe : A → A → R}

omit [DecidableEq K] in
theorem Trail.pair {x' y' : A} (a : Trail m k i x y) (b : Trail m k i x' y')
    (ok : Good view m) (law : Preserves view observe) :
    observe x x' = observe y y' := by
  induction a generalizing x' with
  | stop => cases b; rfl
  | step at_x left _ ih =>
    cases b with
    | step at_y right more =>
      have l := (ok at_x).visible
      have r := (ok at_y).visible
      rw [left] at l
      rw [right] at r
      exact (law l r).trans (ih more)

def cancel (v : View K A) (m : Table K A) (x y : A) : A × A :=
  match v x, v y with
  | some (l, a), some (r, b) =>
    if l = r then
      let n := min (count m x) (count m y)
      match descend m a n, descend m b n with
      | some x', some y' => (x', y')
      | _, _ => (a, b)
    else (x, y)
  | _, _ => (x, y)

theorem Good.cancel_eq (ok : Good view m) (law : Preserves view observe) (x y : A) :
    observe (cancel view m x y).1 (cancel view m x y).2 = observe x y := by
  unfold cancel
  split
  next l a r b hx hy =>
    split
    next eq =>
      subst r
      obtain ⟨s, left, h⟩ := ok.cut hx (Nat.min_le_left (count m x) (count m y))
      obtain ⟨t, right, g⟩ := ok.cut hy (Nat.min_le_right (count m x) (count m y))
      simp only [h, g]
      exact ((law hx hy).trans (left.pair right ok law)).symm
    · rfl
  · rfl

/-- A strategy can stop early, change its cache, or fall back to
one edge at a time. Every step has the same paired observation. -/
def shrink (v : View K A) (schedule : List (Table K A)) (x y : A) : A × A :=
  match schedule with
  | [] => (x, y)
  | t :: ts =>
    let p := cancel v t x y
    shrink v ts p.1 p.2

theorem shrink_iff :
    (∀ (ts : List (Table K A)), (∀ t ∈ ts, Good view t) → ∀ x y,
      let q := shrink view ts x y
      observe q.1 q.2 = observe x y) ↔ Preserves view observe := by
  constructor
  · intro test k x y a b left right
    have result := test [fun _ => none] (by simp [empty]) x y
    simpa [shrink, cancel, count, left, right, descend] using result.symm
  · intro law ts
    induction ts with
    | nil => intro _ _ _; rfl
    | cons t ts ih =>
      intro ok x y
      exact (ih (fun u mem => ok u (List.mem_cons_of_mem _ mem)) _ _).trans
        ((ok t List.mem_cons_self).cancel_eq law x y)

theorem sort_eq {le : A → A → Bool} (law : Preserves view le)
    (plan : A → A → List (Table K A)) (safe : ∀ x y t, t ∈ plan x y → Good view t)
    (xs : List A) :
    xs.mergeSort (fun x y =>
      let q := shrink view (plan x y) x y
      le q.1 q.2) = xs.mergeSort le := by
  exact congrArg (xs.mergeSort ·) (funext fun x => funext fun y =>
    shrink_iff.mpr law (plan x y) (safe x y) x y)

section Append

open List

variable {le : A → A → Bool}
  (trans : ∀ a b c, le a b → le b c → le a c)
  (total : ∀ a b, le a b || le b a)

include trans total

/-- Sorting after appending a greatest element, including a tie. Give
the occurrences their original indices to express stability even when
the order cannot distinguish two different elements. -/
theorem append_greatest (xs : List A) (x : A) (upper : ∀ a ∈ xs, le a x) :
    mergeSort (xs ++ [x]) le = mergeSort xs le ++ [x] := by
  let rel := zipIdxLE le
  have perm : (xs ++ [x]).zipIdx.mergeSort rel ~
      xs.zipIdx.mergeSort rel ++ [(x, xs.length)] := by
    refine (mergeSort_perm ..).trans ?_
    rw [zipIdx_append]
    simpa using (mergeSort_perm xs.zipIdx rel).symm.append_right [(x, xs.length)]
  have sorted : (xs.zipIdx.mergeSort rel ++ [(x, xs.length)]).Pairwise (fun a b => rel a b) := by
    rw [pairwise_append]
    refine ⟨pairwise_mergeSort (zipIdxLE_trans trans) (zipIdxLE_total total) _, by simp, ?_⟩
    rintro ⟨a, i⟩ ha b hb
    obtain rfl := mem_singleton.mp hb
    have occurrence := mem_mergeSort.mp ha
    have before : i < xs.length := by simpa using snd_lt_of_mem_zipIdx occurrence
    have h : le a x := upper a (fst_mem_of_mem_zipIdx occurrence)
    simp [rel, zipIdxLE, h, Nat.le_of_lt before]
  have result := perm.eq_of_pairwise (le := fun a b => rel a b) (by
    rintro ⟨a, i⟩ ⟨b, j⟩ ha hb ab ba
    have left := mk_mem_zipIdx_iff_getElem?.mp (mem_mergeSort.mp ha)
    have right := mk_mem_zipIdx_iff_getElem?.mp (mem_mergeSort.mp (perm.mem_iff.mpr hb))
    have same : i = j := by
      cases h : le a b <;> cases g : le b a <;> simp [rel, zipIdxLE, h, g] at ab ba
      exact Nat.le_antisymm ab ba
    subst j
    rw [left] at right
    cases right
    rfl) (pairwise_mergeSort (zipIdxLE_trans trans) (zipIdxLE_total total) _) sorted
  simpa [rel, mergeSort_zipIdx] using congrArg (List.map Prod.fst) result

/-- A single boundary test suffices for a nonempty sorted prefix. -/
theorem append_checked {xs front : List A} {last extra : A}
    (stored : xs.mergeSort le = front ++ [last]) (check : le last extra) :
    (xs ++ [extra]).mergeSort le = front ++ [last, extra] := by
  have sorted := pairwise_mergeSort trans total xs
  rw [stored] at sorted
  have upper : ∀ a ∈ xs, le a extra := by
    intro a ha
    have mem : a ∈ front ++ [last] := stored ▸ (mem_mergeSort (le := le)).mpr ha
    rcases mem_append.mp mem with left | right
    · exact trans _ _ _ (sorted.rel_of_mem_append left mem_cons_self) check
    · exact mem_singleton.mp right ▸ check
  rw [append_greatest trans total xs extra upper, stored, append_assoc]
  rfl

theorem append_iff {xs front : List A} {last extra : A}
    (stored : xs.mergeSort le = front ++ [last]) :
    (xs ++ [extra]).mergeSort le = front ++ [last, extra] ↔ le last extra := by
  refine ⟨fun sorted => ?_, append_checked trans total stored⟩
  have order := pairwise_mergeSort trans total (xs ++ [extra])
  rw [sorted, pairwise_append] at order
  exact (pairwise_cons.mp order.2.1).1 _ mem_cons_self

end Append

section Controls

/-- A fixed comparison observes exactly the first differing field. -/
def headTail : View K (List K)
  | [] => none
  | x :: xs => some (x, xs)

omit [DecidableEq K] in
theorem lexicographic (cmp : K → K → Ordering) (diagonal : ∀ a, cmp a a = .eq) :
    Preserves headTail (List.compareLex cmp) := by
  intro k x y l r left right
  cases x <;> cases y <;> simp only [headTail, Option.some.injEq, Prod.mk.injEq,
    reduceCtorEq] at left right
  obtain ⟨rfl, rfl⟩ := left
  obtain ⟨rfl, rfl⟩ := right
  simp [List.compareLex_cons_cons, diagonal]

/-- A tag collision would cancel two different heads and reverse this answer. -/
def parity : View Nat (List Nat)
  | [] => none
  | n :: ns => some (n % 2, ns)

theorem collision : ¬ Preserves parity (List.compareLex compare) := by
  intro ok
  have wrong := ok (k := 0) (x := [0, 3]) (y := [2, 1]) (l := [3]) (r := [1]) rfl rfl
  exact absurd wrong (by decide)

theorem stale (xs : List Nat) (a : Nat) :
    let m : Table Nat (List Nat) := fun _ => none
    let built := Function.update m (a :: xs) (some (extend m a xs))
    Good headTail built ∧ ¬ Good (fun _ => none) built := by
  refine ⟨(empty _).insert rfl rfl, ?_⟩
  intro ok
  have wrong := ok (x := a :: xs) (by exact Function.update_self ..)
  cases wrong.visible

theorem bad_boundary :
    ([1, 4, 2] : List Nat).mergeSort (fun a b => decide (a ≤ b)) ≠
      [1, 4].mergeSort (fun a b => decide (a ≤ b)) ++ [2] := by
  let le := fun a b : Nat => decide (a ≤ b)
  have trans : ∀ a b c, le a b → le b c → le a c := by simp [le]; omega
  have total : ∀ a b, le a b || le b a := by simp [le]; omega
  have stored : [1, 4].mergeSort le = [1] ++ [4] := by simp [List.mergeSort_pair, le]
  change ([1, 4] ++ [2]).mergeSort le ≠ [1, 4].mergeSort le ++ [2]
  rw [stored]
  exact mt (append_iff trans total stored (extra := 2)).mp (by decide)

end Controls

section Lifetime
omit [DecidableEq K]

/-- Every entry is reached by following child edges from an owned
term. A collector may freely change the representation off that set. -/
inductive Resident (view : View K A) (roots : A → Prop) : A → Prop
  | root {x : A} : roots x → Resident view roots x
  | child {x y : A} {k : K} : Resident view roots x → view x = some (k,y) → Resident view roots y

variable {roots : A → Prop} {newView : View K A}

def Covered (view : View K A) (roots : A → Prop) (m : Table K A) :=
  ∀ ⦃x e⦄, m x = some e → Resident view roots x

theorem Covered.insert [DecidableEq A] (old : Covered view roots m)
    (live : Resident view roots x) (entry : Link K A) :
    Covered view roots (Function.update m x (some entry)) := by
  intro z a read
  by_cases eq : z = x
  · exact eq.symm ▸ live
  · rw [Function.update_of_ne eq] at read
    exact old read

theorem Resident.transport {newRoots : A → Prop}
    (keep : ∀ x, roots x → newRoots x)
    (same : ∀ x, Resident view roots x → newView x = view x)
    (h : Resident view roots x) : Resident newView newRoots x := by
  induction h with
  | root h => exact .root (keep _ h)
  | child h edge ih => exact .child ih ((same _ h).trans edge)

/-- Any number of comparisons can use an old partial index after a
collection if all roots are retained and their edges remain stable.
No agreement is needed on unrelated recycled numbers. -/
theorem Good.after_collection {newRoots : A → Prop}
    (ok : Good view m) (covered : Covered view roots m)
    (keep : ∀ x, roots x → newRoots x)
    (same : ∀ x, Resident view roots x → newView x = view x) :
    Good newView m ∧ Covered newView newRoots m := by
  refine ⟨?_,fun _ _ hit => (covered hit).transport keep same⟩
  intro a e hit
  have valid := ok hit
  exact ⟨(same a (covered hit)).trans valid.visible, valid.shorter, valid.jump, valid.next⟩

end Lifetime

end Mettapedia.Machines.Order.Spine
