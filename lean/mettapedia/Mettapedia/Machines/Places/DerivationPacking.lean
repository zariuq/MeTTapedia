module

public import Mettapedia.Machines.Places.DerivationStream

/-!
# Exact reads from a sparse merge of proof premises

The input gives every premise its own binder count. At each occupied
group we first shift individual contributions, then combine the
resulting double words and feed them to a streaming merge. The output
contains exactly the local reads witnessed by paths from the conclusion.
The semantic statement also covers local observations which discharge
all indices and must still block reuse after a change of definitions.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Machines.Places.DerivationWords

open DemandSummary DerivationSupport
open Mettapedia.Machines.Places.DerivationWords.Stream

def joined (f g : Pairs) : Pairs := fun j => f j ||| g j
def split (b : Blocks) (d : Nat) : Pairs := fun j => splitWord (b.word j) d
def delivered (f : Pairs) (j : Nat) : Word := highAt f j ||| lowAt f (j+1)

theorem delivered_joined (f g : Pairs) (j : Nat) :
    delivered (joined f g) j = delivered f j ||| delivered g j := by
  apply BitVec.eq_of_getLsbD_eq_iff.mpr
  intro i lt
  simp only [delivered, joined, highAt, lowAt, BitVec.getLsbD_or, BitVec.getLsbD_extractLsb',
    lt, decide_true, Bool.true_and]
  grind

theorem delivered_split (b : Blocks) {d : Nat} (small : d ≤ 32) (j : Nat) :
    delivered (split b d) j = (lower b d).word j := by
  rcases Nat.eq_or_lt_of_le small with rfl | lt
  · apply BitVec.eq_of_getLsbD_eq_iff.mpr
    intro i hi
    simp [delivered, highAt, lowAt, split, lower, high, low, hi]
  · simp only [delivered, split, lowAt, highAt, lower, Nat.div_eq_of_lt lt,
      Nat.mod_eq_of_lt lt, Nat.add_zero]

theorem delivered_base (b : Blocks) (j : Nat) : delivered (split b 0) j = b.word j := by
  rw [delivered, highAt, lowAt, split, split, high _ (by decide), low]
  apply BitVec.eq_of_getLsbD_eq_iff.mpr
  intro i lt
  simp [lt]

/-- At each input key in the union, perform one OR after each shift.
The observation flag is kept outside the shiftable word. -/
def contributions (l : Label) (ps : List (Blocks × Nat)) : Pairs :=
  ps.foldr (fun p tail => joined (split p.1 (l.binders p.2)) tail)
    (split (pack (single l.own)) 0)

def observes (l : Label) (xs : List Blocks) :=
  xs.foldr (fun b flag => b.observed || flag) (single l.own).observed

def Small (l : Label) := ∀ j, l.binders j ≤ 32

private theorem deliver_fold {l : Label} (small : Small l) (ps : List (Blocks × Nat)) (j : Nat) :
    delivered (contributions l ps) j =
      (ps.foldr (fun p tail => merge (lower p.1 (l.binders p.2)) tail)
        (pack (single l.own))).word j := by
  induction ps with
  | nil => exact delivered_base _ _
  | cons p ps ih =>
    rw [contributions] at ih
    rw [contributions, List.foldr_cons, List.foldr_cons, delivered_joined,
      delivered_split p.1 (small _), ih]
    rfl

theorem deliver_gather {l : Label} (small : Small l) (xs : List Blocks) (j : Nat) :
    delivered (contributions l xs.zipIdx) j = (gather l xs).word j :=
  deliver_fold small _ j

theorem gather_observes (l : Label) (xs : List Blocks) :
    (gather l xs).observed = observes l xs := by
  suffices ∀ start,
      ((xs.zipIdx start).foldr (fun p tail => merge (lower p.1 (l.binders p.2)) tail)
        (pack (single l.own))).observed = observes l xs from this 0
  intro start
  induction xs generalizing start with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.zipIdx_cons, List.foldr_cons]
    exact congrArg (fun z => x.observed || z) (ih _)

def output (l : Label) (xs : List Blocks) (js : List Nat) : List Row :=
  produce (contributions l xs.zipIdx) none js

def reads (l : Label) (xs : List Blocks) (js : List Nat) : Event → Prop
  | .read i => Has (output l xs js) (i/32) (i%32)
  | .observe => observes l xs

theorem reads_iff {l : Label} (small : Small l) (xs : List Blocks) {js : List Nat}
    (all : Covers (contributions l xs.zipIdx) js) (e : Event) :
    reads l xs js e ↔ (gather l xs).has e := by
  cases e with
  | observe => simp only [reads, Blocks.has, gather_observes]
  | read i =>
    simp only [reads, output, Stream.exact _ _ all, Blocks.has, ← deliver_gather small xs,
      delivered, BitVec.getLsbD_or, Bool.or_eq_true]

/-- Enumeration requires only keys present in the input, without any
information about the shifted result. -/
def keys (s : Support) := s.indices.image (· / 32)

theorem key_of_word {b : Blocks} {s : Support} (h : Represents b s) {j : Nat}
    (nz : b.word j ≠ 0) : j ∈ keys s := by
  by_contra miss
  refine nz (BitVec.eq_of_getLsbD_eq_iff.mpr fun i hi => ?_)
  apply Bool.eq_iff_iff.mpr
  simp only [h.bits j i hi]
  have no : 32*j + i ∉ s.indices := by
    intro hit
    exact miss (Finset.mem_image.mpr ⟨_, hit, by omega⟩)
  simp [no]

/-- A proof graph need retain only the occupied words of the immediate
premises, plus the independent observation bit. -/
structure Sparse where
  rows : List Row
  observed : Bool

def Sparse.keys (s : Sparse) := (s.rows.map Prod.fst).toFinset

/-- This lookup also makes sense before establishing that the rows are
strictly ordered. With ordering, at most one row can supply the key. -/
def wordAt (rs : List Row) (j : Nat) : Word :=
  rs.foldr (fun r acc => if r.1 = j then r.2 ||| acc else acc) 0

def Sparse.decode (s : Sparse) : Blocks := ⟨wordAt s.rows, s.observed⟩

theorem bit_wordAt (rs : List Row) (j i : Nat) :
    (wordAt rs j).getLsbD i ↔ Has rs j i := by
  induction rs with
  | nil => simp [wordAt, Has]
  | cons r rs ih =>
    rw [wordAt] at ih
    simp only [wordAt, List.foldr_cons]
    have heads : Has (r :: rs) j i ↔ (r.1 = j ∧ r.2.getLsbD i) ∨ Has rs j i := by
      simp only [Has, List.mem_cons]
      grind
    rw [heads]
    by_cases h : r.1 = j
    · rw [ite_eq_left h, BitVec.getLsbD_or, Bool.or_eq_true, ih]; simp [h]
    · rw [ite_eq_right h, ih]; simp [h]

theorem Sparse.key {s : Sparse} {j : Nat} (nz : s.decode.word j ≠ 0) : j ∈ s.keys := by
  by_contra absent
  refine nz (BitVec.eq_of_getLsbD_eq_iff.mpr fun i _ => Bool.eq_iff_iff.mpr ?_)
  have no : ¬ Has s.rows j i := by
    rintro ⟨r, mem, eq, _⟩
    exact absent (List.mem_toFinset.mpr (List.mem_map.mpr ⟨r,mem,eq⟩))
  simp [decode, bit_wordAt, no]

def requests (l : Label) (xs : List Sparse) : Finset Nat :=
  xs.foldr (fun s rest => s.keys ∪ rest) (keys (single l.own))

private theorem key_of_join {f g : Pairs} {j : Nat} (nz : joined f g j ≠ 0) :
    f j ≠ 0 ∨ g j ≠ 0 := by
  by_cases a : f j = 0
  · right
    intro b
    exact nz (by simp [joined, a, b])
  · exact .inl a

private theorem key_of_split {b : Blocks} {d j : Nat}
    (nz : split b d j ≠ 0) : b.word j ≠ 0 :=
  fun z => nz (by simp [split, splitWord, z])

theorem input_covers (l : Label) (xs : List Sparse) :
    Covers (contributions l (xs.map Sparse.decode).zipIdx) (requests l xs).sort := by
  suffices ∀ start j, contributions l ((xs.map Sparse.decode).zipIdx start) j ≠ 0 →
      j ∈ requests l xs by
    exact fun j nz => by simpa only [Finset.mem_sort] using this 0 j nz
  intro start j
  induction xs generalizing start with
  | nil => exact fun nz => key_of_word (packed _) (key_of_split nz)
  | cons a xs ih =>
    simp only [List.map_cons, List.zipIdx_cons, contributions, List.foldr_cons, requests,
      Finset.mem_union]
    intro nz
    rcases key_of_join nz with first | rest
    · exact .inl (Sparse.key (key_of_split first))
    · exact .inr (ih _ rest)

/-- Construction from sparse inputs alone. There is no request for
a proof tree or an independent uncompressed summary. -/
def fuse (l : Label) (xs : List Sparse) : Sparse :=
  let bs := xs.map Sparse.decode
  ⟨output l bs (requests l xs).sort, observes l bs⟩

theorem fuse_ordered (l : Label) (xs : List Sparse) : Ordered (fuse l xs).rows :=
  canonical _ _ (Finset.sortedLT_sort _).pairwise

theorem decode_fuse {l : Label} (small : Small l) (xs : List Sparse) :
    (fuse l xs).decode = gather l (xs.map Sparse.decode) := by
  have words : (fuse l xs).decode.word = (gather l (xs.map Sparse.decode)).word := by
    funext j
    apply BitVec.eq_of_getLsbD_eq_iff.mpr
    intro i _
    apply Bool.eq_iff_iff.mpr
    simp only [Sparse.decode, fuse, output, bit_wordAt, Stream.exact _ _ (input_covers l xs)]
    rw [← deliver_gather small, delivered, BitVec.getLsbD_or, Bool.or_eq_true]
  have flag : (fuse l xs).decode.observed = (gather l (xs.map Sparse.decode)).observed :=
    (gather_observes _ _).symm
  generalize (fuse l xs).decode = b at *
  generalize gather l (xs.map Sparse.decode) = c at *
  cases b; cases c
  simp_all

variable (g : Graph Label) (small : ∀ i, Small (g.label i))

include small in
theorem decode_eager (i : Nat) :
    (eager g fuse i).decode = eager g gather i := by
  induction i using Nat.strong_induction_on with
  | ind i ih =>
    rw [eager, eager, decode_fuse (small i), List.map_map]
    congr 1
    exact List.map_congr_left (fun x _ => ih _ x.isLt)

include small in
theorem cached_paths (i : Nat) (cache : Cache Sparse) (valid : Sound g fuse cache) :
    let s := (demand g fuse i cache).value
    Ordered s.rows ∧ ∀ e, s.decode.has e ↔ Along g i e := by
  rw [demand_exact g fuse i cache valid]
  dsimp only
  constructor
  · rw [eager]
    exact fuse_ordered _ _
  · rw [decode_eager g small]
    exact from_paths g i

include small in
theorem reuse_sparse {A B : Type} (src dst : Context A B) (i : Nat) (fixed : Bool)
    (cache : Cache Sparse) (valid : Sound g fuse cache) :
    Allows src dst (demand g fuse i cache).value.decode fixed ↔ SourceAllows src dst g i fixed := by
  simp only [Allows, SourceAllows, (cached_paths g small i cache valid).2]

end Mettapedia.Machines.Places.DerivationWords
