module

public import Mettapedia.Machines.CollectionDelivery
public import Mettapedia.Machines.SharedPrependCost

/-!
# Ordered sequences read through shared block tails

A position inside a block can be shared by independent prefixes. The
contents of a list, including repeats, are independent of its cuts. A
reader may skip a whole span and only needs the offset in the next span.
The writer makes its current span private until publication.

For mixed collections a prefix of immutable scalar answers can stay
encoded while ordinary records retain local variables and conditions.
Rebuilding that prefix cannot replace an effect of restoring a record.
The cost statements count payload and links, excluding allocator slack.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Machines.TermBlocks

open CollectionDelivery

variable {A Word Row State Error Result : Type*}

structure Slice (A : Type*) where
  data : List A
  offset : Nat
  deriving Repr

abbrev Chain (A : Type*) := List (Slice A)

def expose (b : Slice A) := b.data.drop b.offset

def contents (chain : Chain A) := chain.flatMap expose

theorem contents_join (xs ys : Chain A) :
    contents (xs ++ ys) = contents xs ++ contents ys := by
  simp [contents]

def remaining (b : Slice A) := b.data.length - b.offset

def skip : Chain A → Nat → Chain A
  | [], _ => []
  | b :: rest, n =>
    if n < remaining b then {b with offset := b.offset + n} :: rest
    else skip rest (n - remaining b)

theorem skip_exact (chain : Chain A) (n : Nat) :
    contents (skip chain n) = (contents chain).drop n := by
  induction chain generalizing n with
  | nil => simp [contents, skip]
  | cons b rest ih =>
    have len : (expose b).length = remaining b := by simp [expose, remaining]
    change contents (skip (b :: rest) n) = (expose b ++ contents rest).drop n
    rw [skip, List.drop_append, len]
    split
    · rename_i h
      rw [Nat.sub_eq_zero_of_le h.le, List.drop_zero]
      simp [contents, expose, List.drop_drop]
    · rename_i h
      rw [List.drop_eq_nil_of_le (by simpa only [len] using Nat.le_of_not_gt h),
        List.nil_append, ih]

theorem same_reads (l r : Chain A) (same : contents l = contents r) (n : Nat) :
    contents (skip l n) = contents (skip r n) := by
  rw [skip_exact, skip_exact, same]

def prepend (xs : List A) (tail : Chain A) : Chain A :=
  if xs.isEmpty then tail else ⟨xs, 0⟩ :: tail

theorem prepend_exact (xs : List A) (tail : Chain A) :
    contents (prepend xs tail) = xs ++ contents tail := by
  cases xs <;> simp [prepend, contents, expose]

theorem shared_suffix (xs ys : List A) (tail : Chain A) (n : Nat) :
    contents (skip (prepend xs tail) (xs.length + n)) =
      contents (skip (prepend ys tail) (ys.length + n)) := by
  simp only [skip_exact, prepend_exact, List.drop_length_add_append]

/-- Completed spans are stored newest first and the open span grows in
reverse order. The capacity can change independently at every insertion. -/
structure Writer (A : Type*) where
  completed : Chain A
  current : List A

def Writer.push (w : Writer A) (room : Nat) (x : A) : Writer A :=
  if w.current.length < room then {w with current := x :: w.current}
  else ⟨prepend w.current.reverse w.completed, [x]⟩

def Writer.finish (w : Writer A) (tail : Chain A) : Chain A :=
  w.completed.reverse ++ prepend w.current.reverse tail

theorem Writer.finish_contents (w : Writer A) (tail : Chain A) :
    contents (w.finish tail) =
      contents w.completed.reverse ++ w.current.reverse ++ contents tail := by
  rw [Writer.finish, contents_join, prepend_exact, List.append_assoc]

theorem Writer.push_contents (w : Writer A) (room : Nat) (x : A) :
    contents ((w.push room x).finish []) = contents (w.finish []) ++ [x] := by
  rcases w with ⟨blocks, current⟩
  rw [Writer.finish_contents, Writer.finish_contents]
  simp only [Writer.push]
  split
  · simp [contents]
  · cases current <;> simp [prepend, contents, expose]

def write (w : Writer A) : List (Nat × A) → Writer A
  | [] => w
  | (room, x) :: rest => write (w.push room x) rest

theorem write_contents (w : Writer A) (xs : List (Nat × A)) :
    contents ((write w xs).finish []) = contents (w.finish []) ++ xs.map Prod.snd := by
  induction xs generalizing w with
  | nil => simp [write]
  | cons pair rest ih =>
    obtain ⟨room, x⟩ := pair
    rw [write, ih, Writer.push_contents]
    simp

theorem finish_with_tail (xs : List (Nat × A)) (tail : Chain A) :
    contents ((write ⟨[], []⟩ xs).finish tail) = xs.map Prod.snd ++ contents tail := by
  have written := write_contents (Writer.mk [] []) xs
  rw [Writer.finish_contents] at written ⊢
  rw [Writer.finish_contents] at written
  simp [contents] at written
  simp only [contents, written]

/-- Visit spans from last to first, prepending each decoded span. -/
def materialize (decode : Word → A) (blocks : Chain Word) (tail : List A) :=
  blocks.reverse.foldl (fun out b => (expose b).map decode ++ out) tail

theorem materialize_exact (decode : Word → A) (blocks : Chain Word) (tail : List A) :
    materialize decode blocks tail = (contents blocks).map decode ++ tail := by
  induction blocks with
  | nil => simp [materialize, contents]
  | cons b rest ih =>
    simp only [materialize, List.reverse_cons, List.foldl_append, List.foldl_cons, List.foldl_nil]
    rw [show rest.reverse.foldl (fun out b => (expose b).map decode ++ out) tail =
          (contents rest).map decode ++ tail from ih]
    simp [contents]

def mixed (restore : Restore Row A State Error) (decode : Word → A)
    (s : State) (blocks : Chain Word) (ordinary : List Row) : Except Error (State × List A) := do
  let (t, ys) ← direct restore s ordinary
  return (t, materialize decode blocks ys)

/-- A pure word has no allocation of variable names, wake, or failure of
its own. The remaining records can change state or fail in any order. -/
theorem mixed_exact (restore : Restore Row A State Error)
    (source : Word → Row) (decode : Word → A)
    (stable : ∀ s w, restore s (source w) = .ok (s, decode w)) (s : State)
    (blocks : Chain Word) (ordinary : List Row) :
    mixed restore decode s blocks ordinary =
      direct restore s ((contents blocks).map source ++ ordinary) := by
  simp only [mixed, materialize_exact]
  generalize contents blocks = words
  induction words with
  | nil =>
    simp only [List.map_nil, List.nil_append]
    cases direct restore s ordinary with
    | error => rfl
    | ok pair => rcases pair with ⟨_,_⟩; rfl
  | cons w rest ih =>
    simp only [List.map_cons, List.cons_append]
    rw [direct, ← ih]
    cases h : direct restore s ordinary with
    | error => rfl
    | ok pair =>
      rcases pair with ⟨t, ys⟩
      simp [bind, Except.bind, pure, Except.pure, stable]

theorem mixed_delivery (restore : Restore Row A State Error)
    (source : Word → Row) (decode : Word → A)
    (stable : ∀ s w, restore s (source w) = .ok (s, decode w))
    (s : State) (blocks : Chain Word) (ordinary : List Row)
    (cons : A → Result → Result) (tail : Result) :
    deliver cons tail (mixed restore decode s blocks ordinary) =
      match visit restore s ((contents blocks).map source ++ ordinary).reverse with
      | .error e => .error e
      | .ok (t, zs) => .ok (t, zs.reverse.foldr cons tail) := by
  rw [mixed_exact restore source decode stable, with_tail]
  cases visit restore s ((contents blocks).map source ++ ordinary).reverse <;> rfl

/-- One word per payload and two per block. A singleton does cost an
extra word compared to pairs. -/
def size (lengths : List Nat) := (lengths.map (· + 2)).sum

theorem size_exact (lengths : List Nat) :
    size lengths = lengths.sum + 2 * lengths.length := by
  induction lengths with
  | nil => rfl
  | cons x xs ih =>
    unfold size at ih ⊢
    simp only [List.map_cons, List.sum_cons, List.length_cons, ih]
    omega

theorem compared_pairs (lengths : List Nat) :
    size lengths ≤ 2 * lengths.sum ↔ 2 * lengths.length ≤ lengths.sum := by
  rw [size_exact]
  omega

theorem singleton_penalty : size [1] > 2 ∧ size [2] = 4 := by decide

theorem duplicate_boundary :
    let shared : Chain Nat := [⟨[3,4,4,5], 1⟩]
    contents (skip (prepend [1,4] shared) 1) = [4,4,4,5] ∧
    contents (skip (prepend [9] shared) 1) = [4,4,5] := by decide

theorem freshening_cannot_be_ignored :
    let words : Chain Nat := [⟨[7], 0⟩]
    mixed fresh (fun n => (n, 0)) 0 words [7] ≠ direct fresh 0 [7,7] := by
  simp [mixed, fresh, direct, materialize, expose, bind, Except.bind, pure, Except.pure]

end Mettapedia.Machines.TermBlocks
