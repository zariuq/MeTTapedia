module

public import Mettapedia.GSLT.Memo.Recursion
public import Mettapedia.Computability.CellularAutomata.Hashlife

/-!
# Hashlife on a line, as a memoized recursion

`Hashlife.lean`'s recursion is an instance of `Memo.Recursion`: the input is a level and a block, the body makes
five calls at the level below, and the arguments of the last two are answers of the first three (`recursion`).
Its value is `hashlife` (`eval_eq`), and `hashlifeMemo` is the general recursion with a table keyed by level and
block (`hashlifeMemo_eq_evalWith`).

* **`hashlifeMemo_eq` is an instance** of the general theorem on the domain of blocks of the right length, which
  the recursion's calls never leave (`closed`): `hashlifeMemo_eq_of_sound`.
* **Cost.** Without a table the body is evaluated `(5 ^ (k + 1) - 1) / 4` times at level `k`
  (`four_mul_length_callList_add_one`: 12,207,031 at `k = 10`, a row of `2 ^ 12` cells, the repro's count). With the
  table filled as it runs, the result is the advance, the body is evaluated at most once per block reached, and
  there are at most five lookups per evaluation and one more (`fill_cost`); without repeated blocks there is no
  saving (`fill_no_saving`).
* **The centre-key control is an instance of the forgetful-key theorem** (`centre_key_wrong`): keyed by the
  middle of the block, a table holding the correct advance of one block answers another block with the same middle
  wrongly. `centre_key_unsound` is its witness.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Memo.HashlifeRecursion

open Mettapedia.GSLT.Dynamics.MemoizationObserver
open Mettapedia.Computability.CellularAutomata
open Recursion (Ledger)

universe u

variable {α : Type u} (rule : LocalRule α)

/-- **The body of Hashlife**: at level zero, one tick; at level `k + 1`, three overlapping blocks of level `k`,
then two blocks made of their centres. -/
def body : ℕ × List α → Calls (ℕ × List α) (List α) (List α)
  | (0, block) => .pure (advance rule 1 block)
  | (k + 1, block) =>
      .call (k, block.take (2 * 2 ^ (k + 1))) fun first =>
      .call (k, (block.drop (2 ^ (k + 1))).take (2 * 2 ^ (k + 1))) fun middle =>
      .call (k, block.drop (2 * 2 ^ (k + 1))) fun last =>
      .call (k, first ++ middle) fun left =>
      .call (k, middle ++ last) fun right =>
      .pure (left ++ right)

/-- **Hashlife as a recursion**, by level. -/
def recursion : Recursion (ℕ × List α) (List α) where
  below a b := a.1 < b.1
  wf := InvImage.wf Prod.fst wellFounded_lt
  body := body rule
  decreasing := by
    rintro ⟨_ | k, block⟩
    · exact .pure _
    · exact .call (Nat.lt_succ_self k) fun _ => .call (Nat.lt_succ_self k) fun _ =>
        .call (Nat.lt_succ_self k) fun _ => .call (Nat.lt_succ_self k) fun _ =>
        .call (Nat.lt_succ_self k) fun _ => .pure _

/-- **The recursion's value is `hashlife`.** -/
theorem eval_eq : (recursion rule).eval = fun kb => hashlife rule kb.1 kb.2 := by
  symm
  apply Recursion.eval_unique
  rintro ⟨_ | k, block⟩ <;> rfl

theorem trace_succ (f : ℕ × List α → List α) (k : ℕ) (block : List α) :
    ((recursion rule).body (k + 1, block)).trace f =
      [(k, block.take (2 * 2 ^ (k + 1))), (k, (block.drop (2 ^ (k + 1))).take (2 * 2 ^ (k + 1))),
        (k, block.drop (2 * 2 ^ (k + 1))),
        (k, f (k, block.take (2 * 2 ^ (k + 1))) ++ f (k, (block.drop (2 ^ (k + 1))).take (2 * 2 ^ (k + 1)))),
        (k, f (k, (block.drop (2 ^ (k + 1))).take (2 * 2 ^ (k + 1))) ++ f (k, block.drop (2 * 2 ^ (k + 1))))] :=
  rfl

/-- A table of Hashlife's form, as a table of the general recursion. -/
def hashTable (memo : ℕ → List α → Option (List α)) : Table (ℕ × List α) (List α) := fun kb => memo kb.1 kb.2

/-- **`hashlifeMemo` is the general recursion with a table** keyed by level and block. -/
theorem hashlifeMemo_eq_evalWith (memo : ℕ → List α → Option (List α)) :
    ∀ k block, hashlifeMemo rule memo k block = (recursion rule).evalWith id (hashTable memo) (k, block)
  | 0, block => by rw [Recursion.evalWith_apply]; rfl
  | k + 1, block => by
      rw [Recursion.evalWith_apply, hashlifeMemo]
      simp only [hashlifeMemo_eq_evalWith memo k]
      rfl

/-- The blocks of the right length at each level. -/
def RightLength (kb : ℕ × List α) : Prop := kb.2.length = 2 ^ (kb.1 + 2)

/-- The centre of a block of the right length is half as long. -/
theorem length_hashlife {k : ℕ} {block : List α} (length : block.length = 2 ^ (k + 2)) :
    (hashlife rule k block).length = 2 ^ (k + 1) := by
  rw [hashlife_eq rule k block length, advance_length, length, pow_succ 2 (k + 1), pow_succ 2 k]
  omega

/-- **The recursion's calls never leave the blocks of the right length.** -/
theorem closed : ∀ x, RightLength x → ∀ y, (recursion rule).CallsAt x y → RightLength y := by
  rintro ⟨_ | k, block⟩ length y member
  · exact absurd member (by simp [Recursion.CallsAt, recursion, body, Calls.trace])
  · simp only [Recursion.CallsAt, trace_succ, eval_eq, List.mem_cons, List.not_mem_nil, or_false] at member
    simp only [RightLength] at length ⊢
    have blockLength : block.length = 4 * 2 ^ (k + 1) := by rw [length, pow_succ 2 (k + 2)]; ring_nf
    have twoQ : 2 * 2 ^ (k + 1) = 2 ^ (k + 2) := by rw [pow_succ 2 (k + 1)]; ring
    have firstL : (block.take (2 * 2 ^ (k + 1))).length = 2 ^ (k + 2) := by
      simp only [List.length_take, blockLength]; omega
    have middleL : ((block.drop (2 ^ (k + 1))).take (2 * 2 ^ (k + 1))).length = 2 ^ (k + 2) := by
      simp only [List.length_take, List.length_drop, blockLength]; omega
    have lastL : (block.drop (2 * 2 ^ (k + 1))).length = 2 ^ (k + 2) := by
      simp only [List.length_drop, blockLength]; omega
    rcases member with rfl | rfl | rfl | rfl | rfl
    · exact firstL
    · exact middleL
    · exact lastL
    · simp only [List.length_append, length_hashlife rule firstL, length_hashlife rule middleL]; omega
    · simp only [List.length_append, length_hashlife rule middleL, length_hashlife rule lastL]; omega

/-- **`hashlifeMemo_eq`, as an instance of the general theorem**: a sound table changes no result on blocks of the
right length. -/
theorem hashlifeMemo_eq_of_sound {memo : ℕ → List α → Option (List α)} (sound : SoundMemo rule memo) (k : ℕ)
    (block : List α) (length : block.length = 2 ^ (k + 2)) :
    hashlifeMemo rule memo k block = hashlife rule k block := by
  rw [hashlifeMemo_eq_evalWith]
  have coherent : Coherent (fun y : Subtype (RightLength (α := α)) => id y.1)
      (fun y => (recursion rule).eval y.1) (hashTable memo) := by
    intro kb o found y same
    obtain ⟨⟨k', block'⟩, length'⟩ := y
    simp only [id] at same
    subst same
    show (recursion rule).eval (k', block') = o
    rw [eval_eq]
    exact (hashlife_eq rule k' block' length').trans (sound k' block' o found).symm
  rw [(recursion rule).evalWith_eq_on RightLength (closed rule) coherent (k, block) length, eval_eq]

/-! ## Cost -/

theorem callList_succ_length (k : ℕ) (block : List α) :
    ((recursion rule).callList (k + 1, block)).length =
      1 + ((((recursion rule).body (k + 1, block)).trace (recursion rule).eval).map
        fun y => ((recursion rule).callList y).length).sum :=
  (recursion rule).length_callList (k + 1, block)

/-- **Without a table** the body is evaluated `(5 ^ (k + 1) - 1) / 4` times at level `k`, whatever the block. -/
theorem four_mul_length_callList_add_one (k : ℕ) (block : List α) :
    4 * ((recursion rule).callList (k, block)).length + 1 = 5 ^ (k + 1) := by
  induction k generalizing block with
  | zero =>
      rw [Recursion.length_callList]
      rfl
  | succ k ih =>
      have same : ∀ b : List α, ((recursion rule).callList (k, b)).length = (5 ^ (k + 1) - 1) / 4 := by
        intro b; have := ih b; omega
      rw [callList_succ_length, trace_succ]
      simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, same]
      have := ih block
      rw [same block] at this
      rw [pow_succ]
      omega

/-- Every body of Hashlife makes at most five calls. -/
theorem body_atMost (kb : ℕ × List α) : ((recursion rule).body kb).AtMost 5 := by
  obtain ⟨_ | k, block⟩ := kb
  · exact .pure 5 _
  · exact .call fun _ => .call fun _ => .call fun _ => .call fun _ => .call fun _ => .pure 0 _

theorem soundKey_id :
    SoundKey (fun y : Subtype (RightLength (α := α)) => id y.1) (fun y => (recursion rule).eval y.1) :=
  fun _ _ same => congrArg (fun y : Subtype (RightLength (α := α)) => (recursion rule).eval y.1) (Subtype.ext same)

/-- **Hashlife with the table filled as it runs**, keyed by level and block: the result is the advance, the body is
evaluated at most once per block reached, and there are at most five lookups per evaluation and one more. -/
theorem fill_cost [DecidableEq α] (k : ℕ) (block : List α) (length : block.length = 2 ^ (k + 2))
    (B : Finset (ℕ × List α)) (bound : ∀ y, (recursion rule).Reaches (k, block) y → y ∈ B) :
    ((recursion rule).fill id (k, block) Ledger.empty).1 = advance rule (2 ^ k) block ∧
      ((recursion rule).fill id (k, block) Ledger.empty).2.missed.length ≤ B.card ∧
      ((recursion rule).fill id (k, block) Ledger.empty).2.lookups ≤
        1 + 5 * ((recursion rule).fill id (k, block) Ledger.empty).2.missed.length := by
  obtain ⟨value, -⟩ := (recursion rule).fill_spec id RightLength (closed rule) (soundKey_id rule) (k, block) length
    Ledger.empty ((recursion rule).good_empty id _)
  refine ⟨?_, (recursion rule).fill_misses_le id RightLength (closed rule) (soundKey_id rule) (x := (k, block))
    length B bound, (recursion rule).fill_lookups_le id RightLength (closed rule) (soundKey_id rule)
    (x := (k, block)) length 5 (body_atMost rule)⟩
  rw [value, eval_eq]
  exact hashlife_eq rule k block length

/-- **Without repeated blocks there is no saving**: the table evaluates the body at every node of the call tree,
`(5 ^ (k + 1) - 1) / 4` of them, and looks up once per node. -/
theorem fill_no_saving [DecidableEq α] (k : ℕ) (block : List α)
    (nodup : (((recursion rule).callList (k, block)).map id).Nodup) :
    4 * ((recursion rule).fill id (k, block) Ledger.empty).2.missed.length + 1 = 5 ^ (k + 1) ∧
      ((recursion rule).fill id (k, block) Ledger.empty).2.lookups =
        ((recursion rule).fill id (k, block) Ledger.empty).2.missed.length := by
  obtain ⟨count, hits, -⟩ := (recursion rule).fill_cost_no_repeats id (k, block) nodup 0 0 0
  exact ⟨by rw [count]; exact four_mul_length_callList_add_one rule k block, hits⟩

/-! ## The centre key -/

/-- **The key of a block's middle**, its cells `2 ^ k` from either end. -/
def centreKey (kb : ℕ × List α) : ℕ × List α := (kb.1, (kb.2.drop (2 ^ kb.1)).take (2 ^ (kb.1 + 1)))

/-- **`centre_key_unsound` as an instance of the forgetful-key theorem**: keyed by the middle, a table holding the
correct advance of `[false, false, false, false]` answers `[false, false, false, true]`, which has the same middle
and another advance, wrongly. -/
theorem centre_key_wrong :
    (recursion rule110).evalWith centreKey
        (store centreKey (recursion rule110).eval Table.empty (0, [false, false, false, false]))
        (0, [false, false, false, true]) ≠ (recursion rule110).eval (0, [false, false, false, true]) := by
  refine ((recursion rule110).evalWith_forgetful centreKey (x := (0, [false, false, false, false]))
    (y := (0, [false, false, false, true])) (by decide) ?_).2
  rw [eval_eq]
  exact (centre_key_unsound).2

#print axioms eval_eq
#print axioms hashlifeMemo_eq_evalWith
#print axioms closed
#print axioms hashlifeMemo_eq_of_sound
#print axioms four_mul_length_callList_add_one
#print axioms fill_cost
#print axioms fill_no_saving
#print axioms centre_key_wrong

end Mettapedia.GSLT.Memo.HashlifeRecursion
