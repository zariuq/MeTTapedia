module

public import Mettapedia.Machines.Places.DerivationSupport

/-!
# Grouping the local reads of a derivation

An absent group denotes thirty-two clear positions. Discharging binders
shifts each group towards the preceding one. Sorting and storage can be
chosen independently of this operation. The observation bit has no
de Bruijn index and does not participate in the shift.

The specification is a path through the original premises. In particular
two occurrences of the same proof at different depths cannot be merged
before their own shifts have been applied.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Machines.Places.DerivationWords

open DerivationSupport DemandSummary

abbrev Word := BitVec 32

/-- Extensional reading of the occupied groups of a finite table. -/
structure Blocks where
  word : Nat → Word
  observed : Bool

structure Represents (b : Blocks) (s : Support) : Prop where
  bits : ∀ j i, i < 32 → ((b.word j).getLsbD i ↔ 32*j + i ∈ s.indices)
  flag : b.observed = s.observed

def Blocks.has (b : Blocks) : Event → Prop
  | .read i => (b.word (i / 32)).getLsbD (i % 32)
  | .observe => b.observed

variable {b c : Blocks} {s t : Support}

theorem Represents.exact (h : Represents b s) (e : Event) : b.has e ↔ s.has e := by
  cases e with
  | observe => simp [Blocks.has, Support.has, h.flag]
  | read i =>
    simpa only [Nat.div_add_mod, Blocks.has, Support.has] using h.bits (i/32) (i%32) (Nat.mod_lt i (by decide))

def block (j : Nat) (s : Support) : Word :=
  encode 32 (((s.indices.filter (32*j ≤ ·)).sort (· ≤ ·)).map (· - 32*j))

def pack (s : Support) : Blocks := ⟨fun j => block j s, s.observed⟩

theorem packed (s : Support) : Represents (pack s) s := by
  refine ⟨fun j i small => ?_, rfl⟩
  simp only [pack, block, test_encode, small, true_and, List.mem_map, Finset.mem_sort,
    Finset.mem_filter]
  constructor
  · rintro ⟨p, ⟨mem, bound⟩, eq⟩
    rwa [show 32*j + i = p by omega]
  · exact fun mem => ⟨_, ⟨mem, by omega⟩, by omega⟩

theorem Represents.unique (left : Represents b s) (right : Represents c s) : b = c := by
  have same : b.word = c.word := funext fun j => BitVec.eq_of_getLsbD_eq_iff.mpr
    fun i lt => Bool.eq_iff_iff.mpr ((left.bits j i lt).trans (right.bits j i lt).symm)
  have flag := left.flag.trans right.flag.symm
  cases b; cases c
  simp_all

def merge (b c : Blocks) : Blocks :=
  ⟨fun j => b.word j ||| c.word j, b.observed || c.observed⟩

theorem Represents.merge (left : Represents b s) (right : Represents c t) :
    Represents (merge b c) (join s t) := by
  refine ⟨fun j i lt => ?_, ?_⟩
  · simp only [DerivationWords.merge, BitVec.getLsbD_or, Bool.or_eq_true, left.bits j i lt,
      right.bits j i lt, join, Finset.mem_union]
  · simp only [DerivationWords.merge, join, left.flag, right.flag]

/-- The lower half is the carry to the previous group, discarded at
the bottom. The upper half remains at the group's own base. -/
def splitWord (x : Word) (d : Nat) : BitVec 64 :=
  x.setWidth 64 <<< (32 - d)

theorem low (x : Word) (d : Nat) :
    (splitWord x d).extractLsb' 0 32 = x <<< (32 - d) := by
  apply BitVec.eq_of_getLsbD_eq_iff.mpr
  intro i lt
  simp only [splitWord, BitVec.getLsbD_extractLsb', Nat.zero_add,
    BitVec.getLsbD_shiftLeft, BitVec.getLsbD_setWidth, lt, show i < 64 by omega,
    show i - (32-d) < 64 by omega, decide_true, Bool.true_and]

theorem high (x : Word) {d : Nat} (small : d ≤ 32) :
    (splitWord x d).extractLsb' 32 32 = x >>> d := by
  apply BitVec.eq_of_getLsbD_eq_iff.mpr
  intro i lt
  have below : 32 + i < 64 := by omega
  have cut : ¬32 + i < 32-d := by omega
  have pos : 32 + i - (32-d) = d + i := by omega
  simp [splitWord, lt, below, cut, pos]

/-- Whole groups move before the two neighboring contributions meet. -/
def lower (b : Blocks) (d : Nat) : Blocks where
  word j :=
    let a := j + d/32
    let r := d%32
    (splitWord (b.word a) r).extractLsb' 32 32 |||
    (splitWord (b.word (a+1)) r).extractLsb' 0 32
  observed := b.observed

theorem Represents.lower (h : Represents b s) (d : Nat) :
    Represents (lower b d) (discharge s d) := by
  refine ⟨fun j i lt => ?_, h.flag⟩
  have small := Nat.mod_lt d (by decide : 0 < 32)
  have eq := Nat.div_add_mod d 32
  have reduced : 32*j + i ∈ (discharge s d).indices ↔ 32*j + i + d ∈ s.indices :=
    discharge_has s d (.read (32*j+i))
  dsimp only [DerivationWords.lower]
  rw [high _ (Nat.le_of_lt small), low, BitVec.getLsbD_or, Bool.or_eq_true,
      BitVec.getLsbD_ushiftRight, BitVec.getLsbD_shiftLeft, reduced]
  by_cases near : d%32 + i < 32
  · have cut : i < 32 - d%32 := by omega
    rw [h.bits _ _ near, show 32*(j + d/32) + (d%32 + i) = 32*j + i + d by omega]
    simp [cut]
  · have cut : ¬ i < 32 - d%32 := by omega
    rw [BitVec.getLsbD_of_ge _ _ (by omega)]
    simp only [lt, cut, decide_true, decide_false, Bool.not_false, Bool.true_and,
      Bool.false_eq_true, false_or]
    rw [h.bits _ _ (by omega), show 32*(j + d/32 + 1) + (i - (32 - d%32)) = 32*j+i+d by omega]

def gather (l : Label) (premises : List Blocks) : Blocks :=
  premises.zipIdx.foldr
    (fun p tail => merge (lower p.1 (l.binders p.2)) tail) (pack (single l.own))

private theorem folded {α : Type} (l : Label) (bs : α → Blocks) (ss : α → Support)
    (xs : List α) (h : ∀ x ∈ xs, Represents (bs x) (ss x)) (start : Nat) :
    Represents (((xs.map bs).zipIdx start).foldr
      (fun p tail => merge (lower p.1 (l.binders p.2)) tail) (pack (single l.own)))
      (((xs.map ss).zipIdx start).foldr
        (fun p tail => join (discharge p.1 (l.binders p.2)) tail) (single l.own)) := by
  induction xs generalizing start with
  | nil => exact packed _
  | cons x xs ih =>
    simp only [List.map_cons, List.zipIdx_cons, List.foldr_cons]
    exact ((h x (by simp)).lower _).merge (ih (fun p hp => h p (by simp [hp])) _)

theorem gather_eq {α : Type} (l : Label) (bs : α → Blocks) (ss : α → Support)
    (xs : List α) (h : ∀ x ∈ xs, Represents (bs x) (ss x)) :
    Represents (gather l (xs.map bs)) (combine l (xs.map ss)) :=
  folded l bs ss xs h 0

variable (g : Graph Label)

theorem gathers (i : Nat) :
    Represents (eager g gather i) (eager g combine i) := by
  induction i using Nat.strong_induction_on with
  | ind i ih =>
    rw [eager, eager]
    exact gather_eq _ (fun j : Fin i => eager g gather j.val)
      (fun j : Fin i => eager g combine j.val) (g.children i) (fun j _ => ih _ j.isLt)

theorem from_paths (i : Nat) (e : Event) :
    (eager g gather i).has e ↔ Along g i e :=
  ((gathers g i).exact e).trans (exact_paths g i e)

def Allows {A B : Type} (src dst : Context A B) (b : Blocks) (fixed : Bool) : Prop :=
  src.length ≤ dst.length ∧
  (∀ j, b.has (.read j) → src[j]? = dst[j]?) ∧
  (fixed ∨ b.has .observe → SameDefinitions src dst)

theorem reuse_iff {A B : Type} (src dst : Context A B) (i : Nat) (fixed : Bool)
    (cache : Cache Blocks) (valid : Sound g gather cache) :
    Allows src dst (demand g gather i cache).value fixed ↔ SourceAllows src dst g i fixed := by
  rw [demand_exact g gather i cache valid]
  simp only [Allows, SourceAllows, from_paths]

end Mettapedia.Machines.Places.DerivationWords
