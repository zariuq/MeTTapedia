module

public import Mettapedia.Machines.OccupancyWord

/-!
# Disjoint support tests with colliding lanes

A summary records the possible presence of keys. Lane assignment
is arbitrary and need not be injective. A clear intersection proves
disjointness. A nonzero intersection sends the comparison to its
exact decision procedure.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Machines.SupportWord

open SparseOccupancy

abbrev Lane (K : Type*) := K → Fin 64

def bit (i : Fin 64) : Word := Word.change 0 i.val true
def separated (x y : Word) : Bool := decide (x &&& y = 0)

def Covers {K : Type*} (lane : Lane K) (P : K → Prop) (w : Word) : Prop :=
  ∀ k, P k → w.getLsbD (lane k).val

variable {K : Type*} {lane : Lane K} {P Q : K → Prop}
    {x y z : Word} {k : K}

theorem bit_own (i : Fin 64) : (bit i).getLsbD i.val := by
  rw [bit,Word.test_change _ _ _ _ i.isLt,ite_eq_left rfl]

theorem separated_iff : separated x y = true ↔
    ∀ i : Fin 64, x.getLsbD i.val = true → y.getLsbD i.val = false := by
  rw [separated,decide_eq_true_eq]
  constructor
  · intro yes i hit
    have same := congrArg (fun w : Word => w.getLsbD i.val) yes
    simp only [BitVec.getLsbD_and,hit,Bool.true_and] at same
    simpa using same
  · intro clear
    apply BitVec.eq_of_getLsbD_eq
    intro i lt
    cases h : x.getLsbD i with
    | false => simp only [BitVec.getLsbD_and,h,Bool.false_and]; simp
    | true =>
      have miss := clear ⟨i,lt⟩ h
      simp only [BitVec.getLsbD_and,h,Bool.true_and,miss]
      simp

theorem flip (yes : separated x y) : separated y x := by
  rw [separated,BitVec.and_comm]
  exact yes

theorem left (u : separated (x ||| y) z) : separated x z :=
  separated_iff.mpr fun i h => separated_iff.mp u i (by rw [BitVec.getLsbD_or,h];rfl)

theorem right (u : separated (x ||| y) z) : separated y z :=
  separated_iff.mpr fun i h => separated_iff.mp u i (by rw [BitVec.getLsbD_or,h];simp)

theorem combine (a : separated x z) (b : separated y z) : separated (x ||| y) z := by
  apply separated_iff.mpr
  intro i hit
  rw [BitVec.getLsbD_or,Bool.or_eq_true] at hit
  exact hit.elim (separated_iff.mp a i) (separated_iff.mp b i)

theorem none_left (x : Word) : separated 0 x := by simp [separated]

theorem collision (i : Fin 64) : separated (bit i) (bit i) = false := by
  apply Bool.eq_false_iff.mpr
  intro bad
  exact Bool.false_ne_true ((separated_iff.mp bad i (bit_own i)).symm.trans (bit_own i))

theorem Covers.singleton (lane : Lane K) (k : K) :
    Covers lane (· = k) (bit (lane k)) := by
  rintro _ rfl
  exact bit_own _

theorem Covers.union (a : Covers lane P x) (b : Covers lane Q y) :
    Covers lane (fun k => P k ∨ Q k) (x ||| y) := by
  intro k hit
  rw [BitVec.getLsbD_or,Bool.or_eq_true]
  exact hit.imp (a k) (b k)

theorem disjoint (a : Covers lane P x) (b : Covers lane Q y) (clear : separated x y) :
    ∀ k, P k → ¬ Q k := by
  intro k h j
  exact Bool.false_ne_true ((separated_iff.mp clear (lane k) (a k h)).symm.trans (b k j))

def summarize (lane : Lane K) : List K → Word
  | [] => 0
  | i :: more => bit (lane i) ||| summarize lane more

theorem covers (lane : Lane K) (xs : List K) :
    Covers lane (· ∈ xs) (summarize lane xs) := by
  induction xs with
  | nil => exact fun _ h => nomatch h
  | cons i xs ih =>
    intro k hit
    exact (Covers.singleton lane i).union ih k (List.mem_cons.mp hit)

def overlap [DecidableEq K] (lane : Lane K) (xs ys : List K) : Bool :=
  if separated (summarize lane xs) (summarize lane ys) then false
  else xs.any fun i => ys.contains i

theorem overlap_iff [DecidableEq K] (lane : Lane K) (xs ys : List K) :
    overlap lane xs ys = true ↔ ∃ k ∈ xs, k ∈ ys := by
  unfold overlap
  split
  · rename_i clear
    exact ⟨nofun,fun ⟨i,h,j⟩ => (disjoint (covers lane xs) (covers lane ys) clear i h j).elim⟩
  · simp [List.any_eq_true]

theorem collision_needs_lookup :
    let lane : Lane Nat := fun _ => 0
    separated (summarize lane [1]) (summarize lane [2]) = false ∧
    overlap lane [1] [2] = false ∧ overlap lane [1,2] [2] = true := by decide +kernel

end Mettapedia.Machines.SupportWord
