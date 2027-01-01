module

public import Mettapedia.Machines.Cursor.LetRowInvariant
public import Mettapedia.Algebra.NaturalPolynomialLinearity

/-!
# Transporting a length identity to a different list representation

A word of variables denotes the concatenation of their assigned lists.
The receiver uses its own empty list, constructor, append and measurement.
Four local constructor equations suffice to transport length comparisons on
the image of finite lists. Nothing is assumed about induction on arbitrary
receiver values or agreement on other observations.

The example uses a row certified by the split relation. A permutation of
the pieces is admissible for length, even when it changes the joined list.
A duplicated piece distinguishes two inputs of the same cursor.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.MeTTa.Bridges.SplitMeasure

open Mettapedia.Machines.Cursor
open LetRowInvariant LetMemoization
open Mettapedia.Algebra.NaturalPolynomialLinearity

variable {α β Var : Type}

/-- The equations are obligations of the receiving interpretation. -/
structure Reading (α β : Type) where
  nil : β
  cons : α → β → β
  join : β → β → β
  size : β → Nat
  join_nil : ∀ ys, join nil ys = ys
  join_cons : ∀ a xs ys, join (cons a xs) ys = cons a (join xs ys)
  size_nil : size nil = 0
  size_cons : ∀ a xs, size (cons a xs) = size xs + 1

namespace Reading

variable (R : Reading α β)

def send (xs : List α) : β := xs.foldr R.cons R.nil

theorem send_join (xs ys : List α) :
    R.send (xs ++ ys) = R.join (R.send xs) (R.send ys) := by
  induction xs with
  | nil => exact (R.join_nil _).symm
  | cons a xs ih =>
    change R.cons a (R.send (xs ++ ys)) = R.join (R.cons a (R.send xs)) (R.send ys)
    rw [ih, R.join_cons]

theorem size_send (xs : List α) : R.size (R.send xs) = xs.length := by
  induction xs with
  | nil => exact R.size_nil
  | cons a xs ih =>
    change R.size (R.cons a (R.send xs)) = xs.length + 1
    rw [R.size_cons, ih]

def read (env : Var → β) (word : List Var) : β :=
  word.foldr (fun x ys => R.join (env x) ys) R.nil

theorem read_sent (env : Var → List α) (word : List Var) :
    R.read (R.send ∘ env) word = R.send (word.flatMap env) := by
  induction word with
  | nil => rfl
  | cons x xs ih =>
    change R.join (R.send (env x)) (R.read _ xs) = R.send (env x ++ xs.flatMap env)
    rw [ih, R.send_join]

/-- Reflection matters too. A receiver must not gain equalities of
lengths by identifying two different observations. -/
theorem transport (env : Var → List α) (p q : List Var) :
    R.size (R.read (R.send ∘ env) p) = R.size (R.read (R.send ∘ env) q) ↔
      (p.flatMap env).length = (q.flatMap env).length := by
  rw [R.read_sent, R.read_sent, R.size_send, R.size_send]

end Reading

/-- Move a single element across the cut. The claim is about the
observed operation and makes no syntactic assumption on its program. -/
def Slide (f : Map₂) : Prop := ∀ l r, f (l + 1) r = f l (r + 1)

/-- The local condition characterizes factorization through total length. -/
theorem slide_iff (f : Map₂) :
    Slide f ↔ ∀ l r, f l r = f 0 (l + r) := by
  constructor
  · intro step l
    induction l with
    | zero => intro r; rw [Nat.zero_add]
    | succ l ih =>
      intro r
      rw [step, ih (r + 1), Nat.succ_add, Nat.add_succ]
  · intro total l r
    rw [total (l + 1) r, total l (r + 1), Nat.succ_add, Nat.add_succ]

/-- Any pure measurement with this dependence can be shared. The
producer only needs to preserve total length for the rows it yields.
It can skip rows, repeat them or present different contents. -/
def share {Row V : Type} (l r : Row → Nat) (n : Nat)
    (total : ∀ row, l row + r row = n)
    (f : Map₂) (step : Slide f) (observe : Row → Nat)
    (reading : ∀ row, observe row = f (l row) (r row)) (compute : Nat → V) :
    Hom (memoized (Row := Row) (fun _ => compute (f 0 n)))
      (perRow (fun row => compute (observe row))) :=
  reuse _ _ (fun row => congrArg compute (by rw [reading, (slide_iff f).mp step, total]))

/-- For an affine measurement the intercept is unrestricted. A
nonzero slope is an implementation preference for profitable reuse. -/
theorem affine_iff_slide (line : Line) :
    line.first = line.second ↔ Slide line.eval := by
  constructor
  · intro same l r
    simp only [Line.eval, same, Nat.mul_succ]
    omega
  · intro step
    simpa [Line.eval] using step 0 0

/-- A finite test for the affine case needs the polynomial hypothesis. -/
theorem probe_slide {f : Map₂} (poly : Polynomial f) {line : Line}
    (found : probe f = some line) :
    Slide f ↔ line.first = line.second := by
  have equal : f = line.eval := funext fun l => funext ((probe_iff poly line).mp found l)
  rw [equal, affine_iff_slide]

/-- Equal slopes are only one sufficient route to a shared result.
A nonlinear sum of products needs a stronger argument. -/
theorem quadratic :
    let f := fun l r : Nat => l*l + 2*l*r + r*r
    probe f = none ∧ Slide f := by
  refine ⟨by decide, ?_⟩
  intro l r
  ring

theorem samples_insufficient :
    let f := fun l r : Nat => l + r + (l - 2)
    probe f = some ⟨0, 1, 1⟩ ∧ ¬ Slide f := by
  refine ⟨by decide, fun step => ?_⟩
  have wrong := step 2 0
  contradiction

/-- Difference lists. The receiver implements append by composition. -/
def differences (α : Type) : Reading α (List α → List α) where
  nil := fun tail => tail
  cons a f := fun tail => a :: f tail
  join f g := f ∘ g
  size f := (f []).length
  join_nil := by intro f; rfl
  join_cons := by intro a f g; rfl
  size_nil := rfl
  size_cons := by intro a f; rfl

structure Cut (xs : List α) where
  left : List α
  right : List α
  reconstruct : left ++ right = xs

namespace Cut

variable {xs : List α}

def atIndex (xs : List α) (i : Nat) : Cut xs :=
  ⟨xs.take i, xs.drop i, List.take_append_drop i xs⟩

def parts (r : Cut xs) : Bool → List α
  | false => r.left
  | true => r.right

theorem join_parts (r : Cut xs) : [false, true].flatMap r.parts = xs := by
  simpa [parts] using r.reconstruct

theorem rotate_length (r : Cut xs) :
    ([true, false].flatMap r.parts).length = ([false, true].flatMap r.parts).length := by
  simp [parts, Nat.add_comm]

/-- The two clauses of the split producer. The recursive answer gains
one element at the head of its left part. Every produced row carries
the reconstruction fact needed by the consumer. -/
def prepend (x : α) (r : Cut xs) : Cut (x :: xs) :=
  ⟨x :: r.left, r.right, by simp only [List.cons_append, r.reconstruct]⟩

def rows : (xs : List α) → List (Cut xs)
  | [] => [⟨[], [], rfl⟩]
  | x :: tail => ⟨[], x :: tail, rfl⟩ :: (rows tail).map (prepend x)

theorem rows_complete (r : Cut xs) : r ∈ rows xs := by
  induction xs with
  | nil =>
    rcases r with ⟨l, r, h⟩
    obtain ⟨rfl, rfl⟩ := List.append_eq_nil_iff.mp h
    exact List.mem_singleton_self _
  | cons x tail ih =>
    rcases r with ⟨_ | ⟨y, l⟩, r, h⟩
    · simp only [List.nil_append] at h
      subst r
      exact List.mem_cons_self
    · simp only [List.cons_append, List.cons.injEq] at h
      obtain ⟨rfl, eq⟩ := h
      exact List.mem_cons_of_mem _ (List.mem_map.mpr ⟨⟨l, r, eq⟩, ih _, rfl⟩)

/-- The positions are 0 through length, in order, even when elements
are equal. Reversing the row list reverses the order of the positions. -/
theorem positions (xs : List α) :
    (rows xs).map (fun r => r.left.length) = List.range (xs.length + 1) := by
  induction xs with
  | nil => rfl
  | cons x tail ih =>
    rw [rows, List.map_cons, List.map_map]
    change 0 :: (rows tail).map (Nat.succ ∘ fun r => r.left.length) = _
    rw [← List.map_map, ih, List.length_cons]
    exact List.range_succ_eq_map.symm

variable (R : Reading α β)

/-- Read any binary helper through the receiving list algebra. -/
def observe (helper : β → β → β) (r : Cut xs) : Nat :=
  R.size (helper (R.send r.left) (R.send r.right))

/-- The consumer wants the length of the original input. The quantified
length equation, on generated arguments, is necessary as well as sufficient
for that particular replacement. The forward direction covers any order
and multiplicity. For the converse it suffices to test actual producer rows. -/
theorem permission_iff (helper : β → β → β) :
    (∀ l r, R.size (helper (R.send l) (R.send r)) =
            R.size (R.join (R.send l) (R.send r))) ↔
      ∀ xs : List α, ∀ row ∈ rows xs, observe R helper row = xs.length := by
  constructor
  · intro law xs row _
    rw [observe, law, ← R.send_join, row.reconstruct, R.size_send]
  · intro all l r
    have e := all (l ++ r) ⟨l, r, rfl⟩ (rows_complete _)
    rw [← R.send_join, R.size_send]
    exact e

/-- A proof about the helper suffices for sharing the client's pure
function of its size, even if the helper changes the contents and the
client stops or resumes between two replies. -/
def usePermission (helper : β → β → β)
    (law : ∀ l r, R.size (helper (R.send l) (R.send r)) =
                   R.size (R.join (R.send l) (R.send r)))
    (xs : List α) {V : Type} (compute : Nat → V) :
    Hom (memoized (Row := Cut xs) (fun _ => compute xs.length))
      (perRow (fun r : Cut xs => compute (observe R helper r))) :=
  share (Row := Cut xs) (fun r => r.left.length) (fun r => r.right.length) xs.length
    (fun r => by rw [← List.length_append, r.reconstruct])
    (fun l r => r + l) (fun l r => (Nat.add_succ r l).trans (Nat.succ_add r l).symm)
    (observe R helper) (fun r => by
      rw [observe, law, ← R.send_join, R.size_send, List.length_append, Nat.add_comm]) compute

theorem swapped (l r : List α) :
    R.size (R.join (R.send r) (R.send l)) = R.size (R.join (R.send l) (R.send r)) := by
  rw [← R.send_join, ← R.send_join, R.size_send, R.size_send,
    List.length_append, List.length_append, Nat.add_comm]

/-- Every input has a cut but the consumer can still request none. -/
theorem swapped_measure (r : Cut xs) :
    observe R (fun x y => R.join y x) r = xs.length :=
  (permission_iff R _).mp (swapped R) xs r (rows_complete r)

def measure (word : List Bool) (r : Cut xs) : Nat :=
  R.size (R.read (R.send ∘ r.parts) word)

/-- Each column of this linear form records the multiplicity of a
part in the measured word. The two parts can have different lengths. -/
theorem weighted (word : List Bool) (r : Cut xs) :
    measure R word r =
      word.count false * r.left.length + word.count true * r.right.length := by
  rw [measure, R.read_sent, R.size_send]
  induction word with
  | nil => simp
  | cons side rest ih =>
    cases side <;> simp [parts, List.flatMap_cons, ih, Nat.add_mul] <;> omega

/-- Decide whether one measurement works for every possible split.
A double rotation also qualifies. Its constant is twice the input size.
For an empty input the multiplicities do not matter. -/
def independent (xs : List α) (word : List Bool) : Bool :=
  xs.isEmpty || word.count false == word.count true

theorem independent_iff (xs : List α) (word : List Bool) :
    independent xs word = true ↔ ∃ k, ∀ r : Cut xs, measure R word r = k := by
  simp only [independent, Bool.or_eq_true, List.isEmpty_iff, beq_iff_eq]
  constructor
  · intro test
    refine ⟨word.count false * xs.length, fun r => ?_⟩
    have len : r.left.length + r.right.length = xs.length := by
      rw [← List.length_append, r.reconstruct]
    rw [weighted]
    rcases test with empty | equal
    · have h : xs.length = 0 := by simp [empty]
      have l : r.left.length = 0 := by omega
      have t : r.right.length = 0 := by omega
      simp [l, t, h]
    · rw [equal, ← Nat.mul_add, len]
  · rintro ⟨k, law⟩
    by_cases h : xs = []
    · exact Or.inl h
    right
    have first := law ⟨xs, [], List.append_nil _⟩
    have last := law ⟨[], xs, rfl⟩
    rw [weighted] at first last
    apply Nat.mul_right_cancel (List.length_pos_iff.mpr h)
    simpa using first.trans last.symm

/-- The arithmetic decision characterizes actual cursor refinements,
including all initial queues of valid rows and all duplicate occurrences. -/
theorem admits_iff (xs : List α) (word : List Bool) :
    independent xs word = true ↔
      ∃ (k : Nat) (h : Hom (memoized (Row := Cut xs) (fun _ => k))
              (perRow (measure R word))),
        ∀ rows : List (Cut xs),
          h.map (base := ()) (index := ()) (start (fun _ => k) rows) = rows := by
  rw [independent_iff R]
  exact exists_congr fun k => (reuse_iff (measure R word) (fun _ => k)).symm

/-- Any proof of the word law for the possible rows suffices. -/
theorem invariant {word : List Bool}
    (law : ∀ r : Cut xs, (word.flatMap r.parts).length =
                         ([false, true].flatMap r.parts).length)
    (r : Cut xs) : measure R word r = xs.length := by
  have sent := (R.transport r.parts word [false, true]).mpr (law r)
  rw [R.read_sent r.parts [false, true], r.join_parts, R.size_send] at sent
  exact sent

/-- Build the actual provider refinement for any pure client computation
of the observed length. This preserves order, even for repeated cuts. -/
def rotateReuse (xs : List α) {V : Type} (compute : Nat → V) :
    Hom (memoized (Row := Cut xs) (fun _ => compute xs.length))
      (perRow (fun r : Cut xs => compute (measure R [true, false] r))) :=
  reuse _ _ (fun r => congrArg compute (invariant R rotate_length r))

/-- The caller still measures a concatenation but both operands are the
left half. No constant builder can implement this for a nonempty input. -/
theorem duplicate_refused {a : α} {tail : List α} (build : Unit → Nat) :
    ¬ ∃ h : Hom (memoized (Row := Cut (a :: tail)) build)
        (perRow (measure R [false, false])),
      ∀ rows : List (Cut (a :: tail)),
        h.map (base := ()) (index := ()) (start build rows) = rows := by
  intro allowed
  have same := (reuse_iff _ _).mp allowed
  have clash := (same (atIndex (a :: tail) 0)).trans (same (atIndex (a :: tail) 1)).symm
  simp only [measure, R.read_sent, R.size_send] at clash
  simp [parts, atIndex] at clash

theorem length_does_not_determine_order :
    let r := atIndex [1, 2] 1
    measure (differences Nat) [true, false] r = 2 ∧
      [true, false].flatMap r.parts ≠ [1, 2] := by
  exact ⟨invariant (differences Nat) rotate_length _, by decide⟩

end Cut

end Mettapedia.Languages.MeTTa.Bridges.SplitMeasure
