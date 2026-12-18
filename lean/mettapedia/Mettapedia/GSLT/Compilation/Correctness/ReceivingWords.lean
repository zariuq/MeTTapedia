module

public import Mettapedia.GSLT.Compilation.Correctness.ReceivingEvidenceInd

/-!
# Receiving words of collection steps, decided on the actual readings

A collection step reads a proof word over the sorted positions of its receiving pool
(`Packing.receives`). Interpreting the source carries each source-order split of the members
along the contributions of the members (`expand`), giving `Packing.pieces`. The placement then
moves the contributions to their sorted positions. The step receives a word when the word reads
exactly the moved partition (`CarriesWord`). This word is unique (`carried_word_unique`), and it
is the word `Packing.address` emitted from the contributions (`carries_word_iff`).

The cases below take their contributions and sorted order as stated assumptions; they are inputs
to the theorems, not consequences of them. The words computed from the declarations themselves
are in `ReceivingOrigins.Cases`.
* A nested reading of a congruence (`cut_two_selections`): a target that keeps a nested bag
  `Bag(Bag(B,A),C)`, with the congruence read as an outer step with a step premise, each making
  its own selection. The outer word `[1,0,1]` picks the inner bag; the premise word `[0,1,1]` picks
  `B`. The declarations of `bag_inP0_cut` do not give this target: they flatten it, and its words
  are `[1,1,0,1]` and `[0,1,1]` (`ReceivingOrigins.Cases.cut_words`).
* `bag_typed_PBZ_A`. Assumed: the contributions `unitOrigin`, in which the unit `Z` leaves no
  live occurrence, and `A` sorting before `B`. The word `[0,1,1]` then reads `{B} | {A}`.
* `vec_typed_PAB_C`. Assumed: the contributions `flatOrigin`, in which flattening gives three
  ordered occurrences. The word `[2,1]` reads the prefix `{A,B}` and then `{C}`. The bare word
  `[1,2]` reads the prefix `{A}`.

A spliced match transfers along position maps exactly when every contribution of every member
does (`transfers_splice_iff`). A member contributes the positions in its fibre: none, one or
several.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.ReceivingWords

open Mettapedia.OSLF.MeTTaIL.Syntax (CollType)
open Mettapedia.GSLT.Compilation.Correctness.CollectionSelections
open Mettapedia.GSLT.Compilation.Correctness.CollectionSelections.Reindex
open Mettapedia.GSLT.Compilation.Correctness.CollectionSelections.Reindex.Contributions
open Mettapedia.GSLT.Compilation.Correctness.CollectionSelections.Packing

/-! ## The receiving word of a collection step -/

/-- A word received by a collection step: it reads the partition of the contributions of the
source-order splits, moved to their receiving positions. -/
def CarriesWord (k : CollType) (gs : List Field) (m : Placement) (w : Pool) (origin : ℕ → ℕ)
    (slots : List ℕ) (ds : Word) : Prop :=
  receives k gs (m.pool (Contributions.over w origin slots.toFinset)) ds =
    some (partition m w origin slots)

/-- The partition read by a carried word is the carried source-order splits, moved. -/
theorem partition_carried (m : Placement) (w : Pool) (origin : ℕ → ℕ) {slots : List ℕ}
    (nd : slots.Nodup) :
    partition m w origin slots =
      (((visits slots.toFinset slots).map (expand w origin)).map m.move).map Split.picked :=
  (picked w origin m nd).symm

/-- At most one word is received. -/
theorem carried_word_unique {k : CollType} {gs : List Field} {m : Placement} {w : Pool}
    {origin : ℕ → ℕ} {slots : List ℕ} {ds es : Word}
    (h : CarriesWord k gs m w origin slots ds) (g : CarriesWord k gs m w origin slots es) :
    ds = es := by
  unfold CarriesWord at h g
  exact ReceivingEvidence.Ind.receives_word_unique h g

/-- **From source-order splits to pool words.** The received word is the address emitted from
the contributions, and it exists exactly when each single-member field has one receiving
position. -/
theorem carries_word_iff {k : CollType} {gs : List Field} {m : Placement} {w : Pool}
    {origin : ℕ → ℕ} {slots order : List ℕ} {ds : Word}
    (sorted : slots.Pairwise (· < ·)) (ord : Ordered w origin k)
    (ranks : k ≠ .vec → Order m (Contributions.over w origin slots.toFinset) order)
    (fit : m.Fits k true (Contributions.over w origin slots.toFinset)) :
    CarriesWord k gs m w origin slots ds ↔
      List.Forall₂ (fun f (group : Pool) => f = .member → group.card = 1) gs
          (partition m w origin slots) ∧ ds = address k m w origin slots order gs :=
  receives_iff sorted ord ranks fit

/-! ## The three cases -/

/-- The two fields of a binary operation read as a collection. -/
abbrev binary : List Field := [.group, .group]

/-- Members already in sorted order. Its use in a case is an assumption about the sorted order of
the target pool, read from the pilot output. -/
def keepOrder : Placement := ⟨id, ∅⟩

/-- `A` sorts before `B`: the occurrence of `B` (first) moves to position `1`. Its use is an
assumption about the sorted order of the target pool, read from the pilot output. -/
def sortBA : Placement := ⟨fun i => if i = 0 then 1 else 0, ∅⟩

theorem bag_word_101 : receives .hashBag binary {0, 1} [1, 0, 1] = some [{0}, {1}] :=
  two_copies.2.1

theorem bag_word_011 : receives .hashBag binary {0, 1} [0, 1, 1] = some [{1}, {0}] :=
  two_copies.2.2.1

/-- **Two independent selections, under a nested reading.** This is a statement about a target
that keeps a nested bag `Bag(Bag(B,A),C)`, with the inner bag first among the outer members
(`keepOrder`) and `A` before `B` inside it (`sortBA`), the congruence read as an outer step with a
step premise. The declarations of `bag_inP0_cut` do not give this target: they flatten it to
`Bag(A,B,C)`, whose words, computed from the declarations, are `[1,1,0,1]` outside and `[0,1,1]`
in the premise (`ReceivingOrigins.Cases.cut_words`). Under the nested reading the inner bag is
selected at the outer step, `[1,0,1]`, and `B` at the premise, `[0,1,1]`; each word is the only
word its step receives, and the premise's word read at the outer step selects `C`. -/
theorem cut_two_selections :
    CarriesWord .hashBag binary keepOrder {0, 1} id [0, 1] [1, 0, 1] ∧
      CarriesWord .hashBag binary sortBA {0, 1} id [0, 1] [0, 1, 1] ∧
      (∀ ds, CarriesWord .hashBag binary keepOrder {0, 1} id [0, 1] ds → ds = [1, 0, 1]) ∧
      (∀ ds, CarriesWord .hashBag binary sortBA {0, 1} id [0, 1] ds → ds = [0, 1, 1]) ∧
      receives .hashBag binary {0, 1} [0, 1, 1] ≠ some (partition keepOrder {0, 1} id [0, 1]) := by
  have outerPool :
      keepOrder.pool (Contributions.over {0, 1} id ([0, 1] : List ℕ).toFinset) = {0, 1} := by
    decide
  have innerPool :
      sortBA.pool (Contributions.over {0, 1} id ([0, 1] : List ℕ).toFinset) = {0, 1} := by
    decide
  have outer : partition keepOrder {0, 1} id [0, 1] = [{0}, {1}] := by decide
  have inner : partition sortBA {0, 1} id [0, 1] = [{1}, {0}] := by decide
  have first : CarriesWord .hashBag binary keepOrder {0, 1} id [0, 1] [1, 0, 1] := by
    unfold CarriesWord
    rw [outerPool, outer]
    exact bag_word_101
  have second : CarriesWord .hashBag binary sortBA {0, 1} id [0, 1] [0, 1, 1] := by
    unfold CarriesWord
    rw [innerPool, inner]
    exact bag_word_011
  refine ⟨first, second, fun ds h => carried_word_unique h first,
    fun ds h => carried_word_unique h second, ?_⟩
  rw [outer, bag_word_011]
  decide

/-- The live occurrences of `P(P(B,Z),A)` after removing the unit: `B` at `0` and `A` at `2`.
The occurrence `1` of `Z` is not live. These contributions are an assumption about the target,
read from the pilot output. -/
def unitOrigin (i : ℕ) : ℕ := if i = 2 then 1 else 0

/-- **`bag_typed_PBZ_A`.** Assumptions, read from the pilot output: the contributions
`unitOrigin`, in which the unit leaves no live occurrence, and `A` sorting before `B`
(`sortBA`). Under them the word `[0,1,1]` reads `{B}` for the first argument and `{A}` for the
second. The bare word `[1,0,1]` reads the reverse assignment. -/
theorem unit_word :
    partition sortBA {0, 2} unitOrigin [0, 1] = [{1}, {0}] ∧
      CarriesWord .hashBag binary sortBA {0, 2} unitOrigin [0, 1] [0, 1, 1] ∧
      (∀ ds, CarriesWord .hashBag binary sortBA {0, 2} unitOrigin [0, 1] ds → ds = [0, 1, 1]) ∧
      receives .hashBag binary {0, 1} [1, 0, 1] ≠
        some (partition sortBA {0, 2} unitOrigin [0, 1]) := by
  have pool :
      sortBA.pool (Contributions.over {0, 2} unitOrigin ([0, 1] : List ℕ).toFinset) = {0, 1} := by
    decide
  have parts : partition sortBA {0, 2} unitOrigin [0, 1] = [{1}, {0}] := by decide
  have carried : CarriesWord .hashBag binary sortBA {0, 2} unitOrigin [0, 1] [0, 1, 1] := by
    unfold CarriesWord
    rw [pool, parts]
    exact bag_word_011
  refine ⟨parts, carried, fun ds h => carried_word_unique h carried, ?_⟩
  rw [parts, bag_word_101]
  decide

/-- The flattened occurrences of `P(P(A,B),C)`: `A` and `B` from the first member, `C` from the
second. These contributions are an assumption about the target, read from the pilot output. -/
def flatOrigin (i : ℕ) : ℕ := if i < 2 then 0 else 1

theorem first_three : positions {0, 1, 2} = [0, 1, 2] := by
  have three : ([0, 1, 2] : List ℕ).toFinset = {0, 1, 2} := by simp
  unfold positions
  rw [← three]
  exact (List.toFinset_sort _ (by decide : ([0, 1, 2] : List ℕ).Nodup)).mpr (by decide)

theorem vector_word_21 : receives .vec binary {0, 1, 2} [2, 1] = some [{0, 1}, {2}] := by
  have single (x : ℕ) : positions {x} = [x] := by simp [positions]
  simp [receives, Search.finish, align, Search.cons, Search.followedBy, Search.stop, atField,
    field, allGroups, segments, CollectionSelections.segment, Search.index, first_three, single]

theorem vector_word_12 : receives .vec binary {0, 1, 2} [1, 2] = some [{0}, {1, 2}] := by
  have pair : positions {1, 2} = [1, 2] := by
    have two : ([1, 2] : List ℕ).toFinset = {1, 2} := by simp
    unfold positions
    rw [← two]
    exact (List.toFinset_sort _ (by decide : ([1, 2] : List ℕ).Nodup)).mpr (by decide)
  simp [receives, Search.finish, align, Search.cons, Search.followedBy, Search.stop, atField,
    field, allGroups, segments, CollectionSelections.segment, Search.index, first_three, pair]

/-- **`vec_typed_PAB_C`.** Assumptions, read from the pilot output: the contributions
`flatOrigin` and the members kept in order (`keepOrder`). Under them the word `[2,1]` reads the
prefix `{A,B}` and then `{C}`, the carried partition. The bare word `[1,2]` reads the prefix
`{A}`. -/
theorem vector_word :
    partition keepOrder {0, 1, 2} flatOrigin [0, 1] = [{0, 1}, {2}] ∧
      CarriesWord .vec binary keepOrder {0, 1, 2} flatOrigin [0, 1] [2, 1] ∧
      (∀ ds, CarriesWord .vec binary keepOrder {0, 1, 2} flatOrigin [0, 1] ds → ds = [2, 1]) ∧
      receives .vec binary {0, 1, 2} [1, 2] ≠
        some (partition keepOrder {0, 1, 2} flatOrigin [0, 1]) := by
  have pool : keepOrder.pool (Contributions.over {0, 1, 2} flatOrigin ([0, 1] : List ℕ).toFinset) =
      {0, 1, 2} := by
    decide
  have parts : partition keepOrder {0, 1, 2} flatOrigin [0, 1] = [{0, 1}, {2}] := by decide
  have carried : CarriesWord .vec binary keepOrder {0, 1, 2} flatOrigin [0, 1] [2, 1] := by
    unfold CarriesWord
    rw [pool, parts]
    exact vector_word_21
  refine ⟨parts, carried, fun ds h => carried_word_unique h carried, ?_⟩
  rw [parts, vector_word_12]
  decide

/-! ## Splicing contributions -/

section Splice

open CollectionSelections.Descent

/-- **Splicing contributions.** A spliced match transfers along position maps, with admissible
images of the evidence below each position, exactly when every contribution of every member
does: each member constrains the positions of its own fibre, so an empty fibre constrains nothing
and a fibre with several positions is constrained at each of them. -/
theorem transfers_splice_iff {A B I J E F : Type} {P : A → Type} {Q : B → Type}
    (parent : A ≃ B) (parts : (i : A) → Matching (P i) (Q (parent i)) E)
    (u : Sigma P → I) (v : Sigma Q → J) (f : Sigma P → E → F → Prop) (b : Matching I J F) :
    (Matching.splice parent parts).Transfers u v f b ↔
      ∀ i k, b.position (u ⟨i, k⟩) = v ⟨parent i, (parts i).position k⟩ ∧
        f ⟨i, k⟩ ((parts i).child k) (b.child (u ⟨i, k⟩)) :=
  ⟨fun h i k => h ⟨i, k⟩, fun h s => h s.1 s.2⟩

/-- The positions of a splice lie over the parent along the fibre projections. -/
theorem splice_over {A B E : Type} {P : A → Type} {Q : B → Type} (parent : A ≃ B)
    (parts : (i : A) → Matching (P i) (Q (parent i)) E) (s : Sigma P) :
    ((Matching.splice parent parts).position s).1 = parent s.1 := rfl

/-- A member with an empty fibre imposes no condition on a transfer of the splice. -/
theorem transfers_splice_erase {A B I J E F : Type} {P : A → Type} {Q : B → Type}
    (parent : A ≃ B) (parts : (i : A) → Matching (P i) (Q (parent i)) E)
    (u : Sigma P → I) (v : Sigma Q → J) (f : Sigma P → E → F → Prop) (b : Matching I J F)
    (i₀ : A) [IsEmpty (P i₀)] :
    (Matching.splice parent parts).Transfers u v f b ↔
      ∀ i, i ≠ i₀ → ∀ k, b.position (u ⟨i, k⟩) = v ⟨parent i, (parts i).position k⟩ ∧
        f ⟨i, k⟩ ((parts i).child k) (b.child (u ⟨i, k⟩)) := by
  rw [transfers_splice_iff]
  constructor
  · exact fun h i _ k => h i k
  · intro h i k
    by_cases e : i = i₀
    · subst e
      exact isEmptyElim k
    · exact h i e k

end Splice

end Mettapedia.GSLT.Compilation.Correctness.ReceivingWords
