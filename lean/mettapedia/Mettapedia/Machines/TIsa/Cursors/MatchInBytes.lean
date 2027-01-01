module

public import Mettapedia.Languages.ProcessCalculi.MeTTaCalculus.OccurrenceCommits.JoinedReads
public import Mettapedia.Machines.TIsa.Cursors.BagJoinInBytes

/-!
# A match of the calculus, handed over by bytes

The match with two patterns, as in `(match &self (, (r $x $y) (s $y $z)) ($x $z))`, has its
meaning in the calculus: it is the transform `matchBoth p q [t]`, and its answers on a store are
the bag `Lanes.answers`, what the rows of the transform make, one row for each pair of
occurrences. `match_in_bytes` says that the 662 bytes of `emitJoinLoop` hand over this bag, each
answer as often as the calculus has it, and then leave.

**What is assumed about memory** is `SortedIndex`, once for each pattern: a window of keys and a
column of values beside it list what the pattern alone finds in the store. Every occurrence is
listed once, so an atom that is stored twice is listed twice, and the keys ascend. The bytes do
not build such an index and do not check it, and on another one they may miss answers or never
end. A store that keeps such an index can prove this structure and use the theorem as it stands.

**What is assumed about the two numbers and the words** is `Encoding`: two rows have the same key
exactly if they agree on the variables that the patterns share, and the two values of a pair
determine the atom that the template makes. For the match above the key is a number for the value
of `$y`, and the values are words for `$x` and `$z`.

**Up to the theory.** The calculus has a theory of equal values as a parameter. If it is equality,
the two bags are equal (`match_in_bytes_eq`). If it is not, every class of equal atoms comes as
often in the one bag as in the other (`match_in_bytes_classes`): no answer is lost or doubled, and
only which of several equal atoms stands for its class may differ.

**What it costs**: `match_cost_le`. A logarithm of the longer window for each change of side
between the two indexes, and a constant for each answer.

**What is not said.** The store is one state of the space. What a template does to the space when
its answers are used is outside: the rows are those of the state in which the match began. The
theorem speaks about the ends of the searches, where the pairs are handed over, and not about the
time between them.

Positive example: `MatchExamples.hands_over_the_match`, a space with a repeated atom on each side.
Negative examples: `MatchExamples.unsorted_index_misses`, an index that lists every occurrence but
not in the order of the keys, and `MatchExamples.unsorted_first_never_ends`.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Machines.TIsa.Cursors

open _root_.X86Registers X86Execution X86RegisterRefinement
open X86PlacedInstruction (At)
open X86FuelPrefix (fetches)
open StoreInstructions
open MemoryBinding (Native)
open Step (Bound Seeker)
open Mettapedia.Languages.ProcessCalculi.MeTTaCalculus.OccurrenceCommits.Sources
open Mettapedia.Languages.ProcessCalculi.MeTTaCalculus.OccurrenceCommits.Equivalence.Lanes (answers instBag)
attribute [local instance] X86Memory.ordinary

universe uO uV uT uP

variable {O : Type uO} {V : Type uV} {T : Type uT} {P : Type uP} [DecidableEq O]

/-- **The assumption about memory.** The window `w` and its column `c` are an index of the pattern
`p` on the store `S`, sorted by `key`:

* `once`: `rows` are the answers to `p` alone, each occurrence of the store once for each answer
  that it gives;
* `keys`, `values`: entry `i` of the window is the key of row `i`, and its value in the column is
  the word for this row;
* `ascends`: the keys ascend. Equal keys stand side by side. -/
structure SortedIndex (m : Matcher V T P) (label : O → T) (S : Finset O) (p : P) (key : Subst V T → ℕ)
    (value : Subst V T → Word) {w : Place} (c : Column w) where
  rows : List (Subst V T)
  once : (rows : Multiset (Subst V T)) = found m label S p
  keys : ordinals w.window = rows.map key
  values : ∀ i τ, rows[i]? = some τ → c.values i = value τ
  ascends : (ordinals w.window).Pairwise (· ≤ ·)

/-- **What the keys and the values stand for.** Two rows have the same key exactly if they agree on
the variables that the two patterns share. And the values of a pair that agrees determine the
atom that the template `t` makes for it, up to the theory. -/
structure Encoding (L : TermLayer V T P) [DecidableEq V] (m : Matcher V T P) (label : O → T) (S : Finset O) (p q t : P)
    (key key' : Subst V T → ℕ) (value value' : Subst V T → Word) (atom : Word × Word → T) : Prop where
  decides : ∀ τ ∈ found m label S p, ∀ ρ ∈ found m label S q, key τ = key' ρ ↔ Agree L p q τ ρ
  makes : ∀ τ ∈ found m label S p, ∀ ρ ∈ found m label S q, Agree L p q τ ρ →
    ∃ made, L.inst (L.onVars p ρ τ) t = some made ∧ L.E (atom (value τ, value' ρ)) made

variable [DecidableEq V] {L : TermLayer V T P} {m : Matcher V T P} {label : O → T} {S : Finset O} {p q t : P}
  {key key' : Subst V T → ℕ} {value value' : Subst V T → Word} {atom : Word × Word → T}
  {x y : Place} {cx : Column x} {cy : Column y}

/-- The pairs of words that the join of two windows with their columns has, in the order in which
the bytes hand them over. -/
def handedOver (cx : Column x) (cy : Column y) : List (Word × Word) := (answersFrom x y .all).map (valuesOf cx cy)

omit [DecidableEq V] in
/-- They are the nested loop over the rows of the two indexes. -/
theorem handedOver_perm (first : SortedIndex m label S p key value cx) (second : SortedIndex m label S q key' value' cy) :
    (handedOver cx cy).Perm (first.rows.flatMap fun τ =>
      (second.rows.filter fun ρ => decide (key τ = key' ρ)).map fun ρ => (value τ, value' ρ)) := by
  have join := bagJoin_perm first.rows second.rows key key' fun τ ρ => (value τ, value' ρ)
  rw [← first.keys, ← second.keys] at join
  refine List.Perm.trans (List.Perm.of_eq ?_) join
  rw [handedOver, ← List.filterMap_eq_map]
  refine List.filterMap_congr fun a member => ?_
  obtain ⟨⟨k, r⟩, rfl⟩ := toLex.surjective a
  obtain ⟨⟨i, j⟩, rfl⟩ := toLex.surjective r
  obtain ⟨here, there⟩ := mem_bagJoin.mp ((Seeker.mem_drain _ _ _).mp member).1
  rw [first.keys, List.getElem?_map] at here
  rw [second.keys, List.getElem?_map] at there
  obtain ⟨τ, one, _⟩ := Option.map_eq_some_iff.mp here
  obtain ⟨ρ, two, _⟩ := Option.map_eq_some_iff.mp there
  simp [valuesOf, positions, one, two, first.values i τ one, second.values j ρ two]

/-- **The pairs of words stand for the answers of the match in the calculus**, each as often as the
calculus has it. -/
theorem handedOver_answers (sound : Matcher.Sound L m) (complete : Matcher.Complete L m) (minimal : Matcher.Minimal L m)
    (encoding : Encoding L m label S p q t key key' value value' atom) (first : SortedIndex m label S p key value cx)
    (second : SortedIndex m label S q key' value' cy) :
    Multiset.Rel L.E ((handedOver cx cy).map atom : Multiset T) (answers L m label (matchBoth p q [t]) S) := by
  classical
  have loops : (((handedOver cx cy).map atom : List T) : Multiset T) =
      (first.rows : Multiset (Subst V T)).bind fun τ =>
        ((second.rows : Multiset (Subst V T)).filter fun ρ => key τ = key' ρ).bind fun ρ => {atom (value τ, value' ρ)} := by
    rw [Multiset.coe_eq_coe.mpr ((handedOver_perm first second).map atom), List.map_flatMap, ← Multiset.coe_bind]
    refine Multiset.bind_congr fun τ _ => ?_
    rw [Multiset.bind_singleton, Multiset.filter_coe, Multiset.map_coe, List.map_map]
    rfl
  refine multisetRel_symm (multisetRel_trans (answers_matchBoth sound complete minimal p q [t]) ?_)
  rw [loops, ← first.once, ← second.once]
  refine Multiset.rel_bind (r := fun τ τ' => τ = τ' ∧ τ ∈ first.rows) ?_
    (Multiset.rel_refl_of_refl_on fun τ member => ⟨rfl, member⟩)
  rintro τ _ ⟨rfl, inFirst⟩
  have firstFound : τ ∈ found m label S p := by rw [← first.once]; exact inFirst
  have same : (second.rows : Multiset (Subst V T)).filter (fun ρ => key τ = key' ρ) =
      (second.rows : Multiset (Subst V T)).filter (Agree L p q τ) :=
    Multiset.filter_congr fun ρ member => encoding.decides τ firstFound ρ (by rw [← second.once]; exact member)
  dsimp only
  rw [same]
  refine Multiset.rel_bind (r := fun ρ ρ' => ρ = ρ' ∧ ρ ∈ found m label S q ∧ Agree L p q τ ρ) ?_
    (Multiset.rel_refl_of_refl_on fun ρ member => ⟨rfl, ?_⟩)
  · rintro ρ _ ⟨rfl, secondFound, agree⟩
    obtain ⟨made, inst, equal⟩ := encoding.makes τ firstFound ρ secondFound agree
    have one : instBag L [t] (L.onVars p ρ τ) = {made} := by
      simp [instBag, instTemplate, inst]
    dsimp only
    rw [one]
    exact Multiset.Rel.cons (L.equivalence.symm equal) Multiset.Rel.zero
  · obtain ⟨inSecond, agree⟩ := Multiset.mem_filter.mp member
    exact ⟨by rw [← second.once]; exact inSecond, agree⟩

section Bytes

variable (other : OtherOpcodeHandlers) (extra : OtherTwoByteHandlers) (vector : VectorOpcodeHandlers)
  {image : NativeImage.View} {base : BitVec 48} {condition : Comparison} {start finished : ℕ}

/-- After `count` instructions control is at `finished`. -/
def LeavesAfter (image : NativeImage.View) (base : BitVec 48) (finished count : ℕ) (before : Native) : Prop :=
  letI : OtherOpcodeHandlers := searchHandlers other extra
  letI : VectorOpcodeHandlers := vector
  ∃ state, (fetches count).run before = .ok () state ∧ Nonempty (At image state base finished)

/-- **These bytes hand over exactly the answers of this match, each as often as the calculus has
it.** Let two indexes, sorted by the shared variables, list what `p` alone and what `q` alone find
in the store. Then the run of the loop, called at the front,

* is at the exit for answers at the end of each search, with pair number `n` of `handedOver` in
  `r8` and `r9` after `joinClock n` instructions, and with nothing there else;
* leaves for `finished` at the end of the search after the last pair;
* and the atoms for which these pairs stand are the answers of the match `matchBoth p q [t]` in
  the calculus, as bags, up to its theory of equal values. -/
theorem match_in_bytes (code : JoinLoop image condition start finished) (beside : ColumnsBeside image base cx cy)
    (sound : Matcher.Sound L m) (complete : Matcher.Complete L m) (minimal : Matcher.Minimal L m)
    (encoding : Encoding L m label S p q t key key' value value' atom) (first : SortedIndex m label S p key value cx)
    (second : SortedIndex m label S q key' value' cy) {before : Native}
    (called : JoinCalled image base condition start cx cy .all before) :
    (∀ n ≤ (handedOver cx cy).length, ∀ pair,
      HandsPair other extra vector image base start (joinClock first.ascends second.ascends .all n) before pair ↔
        (handedOver cx cy)[n]? = some pair) ∧
    LeavesAfter other extra vector image base finished (joinClock first.ascends second.ascends .all (handedOver cx cy).length)
      before ∧
    Multiset.Rel L.E ((handedOver cx cy).map atom : Multiset T) (answers L m label (matchBoth p q [t]) S) := by
  have length : (handedOver cx cy).length = (answersFrom x y .all).length := List.length_map _
  refine ⟨fun n within pair => ?_, ?_, handedOver_answers sound complete minimal encoding first second⟩
  · exact handsPair_iff first.ascends second.ascends other extra vector code beside called (length ▸ within) pair
  · obtain ⟨state, ran, _, outcome⟩ := join_drains first.ascends second.ascends other extra vector code beside called
      (n := (answersFrom x y .all).length) le_rfl
    rw [List.getElem?_eq_none le_rfl] at outcome
    exact ⟨state, length ▸ ran, outcome⟩

end Bytes

/-- **With equality as the theory the bags are equal.** -/
theorem match_in_bytes_eq (sound : Matcher.Sound L m) (complete : Matcher.Complete L m) (minimal : Matcher.Minimal L m)
    (syntactic : ∀ s t, L.E s t → s = t) (encoding : Encoding L m label S p q t key key' value value' atom)
    (first : SortedIndex m label S p key value cx) (second : SortedIndex m label S q key' value' cy) :
    ((handedOver cx cy).map atom : Multiset T) = answers L m label (matchBoth p q [t]) S :=
  Multiset.rel_eq.mp ((handedOver_answers sound complete minimal encoding first second).mono fun s _ t _ equal =>
    syntactic s t equal)

/-- **With another theory every class of equal atoms comes as often in both bags**, and they have
the same number of answers. -/
theorem match_in_bytes_classes (sound : Matcher.Sound L m) (complete : Matcher.Complete L m) (minimal : Matcher.Minimal L m)
    (encoding : Encoding L m label S p q t key key' value value' atom) (first : SortedIndex m label S p key value cx)
    (second : SortedIndex m label S q key' value' cy) :
    ((handedOver cx cy).map atom : Multiset T).map (Quotient.mk ⟨L.E, L.equivalence⟩) =
        (answers L m label (matchBoth p q [t]) S).map (Quotient.mk ⟨L.E, L.equivalence⟩) ∧
      (handedOver cx cy).length = (answers L m label (matchBoth p q [t]) S).card := by
  have related := handedOver_answers sound complete minimal encoding first second
  refine ⟨(rel_iff_classes L.equivalence).mp related, ?_⟩
  simpa using Multiset.card_eq_card_of_rel related

/-- **What the match costs** up to the end: at most one price for each change of side between the
two indexes and one more, and 47 instructions for each answer that the match has in the calculus.
There are at most `2 d` changes of side if the first index has `d` different keys; with a cut of
the keys into blocks, `joinClock_le_of_cut` says more. -/
theorem match_cost_le (sound : Matcher.Sound L m) (complete : Matcher.Complete L m) (minimal : Matcher.Minimal L m)
    (encoding : Encoding L m label S p q t key key' value value' atom) (first : SortedIndex m label S p key value cx)
    (second : SortedIndex m label S q key' value' cy) :
    joinClock first.ascends second.ascends .all (handedOver cx cy).length ≤
      (2 * (ordinals x.window).toFinset.card + 1) * turnPrice x y +
        47 * (answers L m label (matchBoth p q [t]) S).card + 10 := by
  have whole := joinClock_le_of_keys first.ascends second.ascends .all
  have length : (handedOver cx cy).length = (answersFrom x y .all).length := List.length_map _
  rw [← (match_in_bytes_classes sound complete minimal encoding first second).2, length]
  simpa using whole

end Mettapedia.Machines.TIsa.Cursors
