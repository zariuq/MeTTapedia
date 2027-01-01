module

public import Mettapedia.Languages.ProcessCalculi.MeTTaCalculus.OccurrenceCommits.CommutativeMatching
public import Mettapedia.Machines.TIsa.Cursors.MatchInBytes
public import Mettapedia.Machines.TIsa.Cursors.PostingIntersectionExamples

/-!
# A match on a small space, in bytes

The match is `(match &self (, (r $x $y) (s $y $z)) ($x $z))`. The machine has a stub of five
bytes at 32768, which jumps to the second entry of the loop, and the loop behind it. The headers
are at 4096 and 4128, four words each, the keys from 8192 on and the values from 12296 and 12328
on. The position words may be any numbers.

**Positive.** The space holds `(r a k)` twice, `(r b l)`, `(s k d)` twice, and `(s l e)`.
`match_answers` computes the answers of the calculus: `(a d)` four times and `(b e)` once.
`indexP` and `indexQ` are its two indexes, and the assumption about memory holds of them.
`hands_over_the_match`: the pair of words for `(a d)` is handed over after 92, 114, 151 and 173
instructions, the pair for `(b e)` after 253, and after 266 the loop has left. This is an instance
of `match_in_bytes` with the exact counts of `counts`.

**Negative.** The space holds `(r a k)`, `(s h e)` and `(s k d)`, and the second index lists `h`
before `k`, although `k` has the smaller number. Everything else that is asked of an index holds
(`listed_but_not_sorted`). The match has the answer `(a d)` (`other_answers`), and the loop leaves
after 96 instructions without it (`unsorted_index_misses`). It can be worse. With the keys
`[1, 4, 3]` in the first window and 4 in the second one the search for 4 leads back, and the loop
hands over the same pair after every 104 instructions and never leaves
(`unsorted_first_never_ends`).
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Machines.TIsa.Cursors.MatchExamples

open _root_.X86Registers X86Execution X86RegisterRefinement
open X86PlacedInstruction (At)
open X86PlacedMemory (footprint)
open X86PlacedScalar (Jump jumpDelta)
open X86FuelPrefix (fetches)
open StoreInstructions
open StoreInstructions.ChoiceCutMemory.Examples (mapped)
open NativeArenaGeometry (Region)
open MemoryBinding (Native)
open Step (Bound Seeker)
open PairExamples (Small headerX headerY)
open Mettapedia.Languages.ProcessCalculi.MeTTaCalculus.OccurrenceCommits.Sources
open Mettapedia.Languages.ProcessCalculi.MeTTaCalculus.OccurrenceCommits.Sources.Commutative (termLayer cmatch)
open Mettapedia.Languages.ProcessCalculi.MeTTaCalculus.OccurrenceCommits.Equivalence.Lanes (answers)
attribute [local instance] X86Memory.ordinary

/-! ## The bytes -/

/-- Five bytes that jump to the second entry of the loop, the loop, and the place where it
leaves. -/
def bytes : Array (BitVec 8) :=
  ((X86UnconditionalJump.Block.code (jumpDelta 0 149) ++ (emitJoinLoop .lessUnsigned 5 667 ++ [0x90])).map
    (BitVec.ofNat 8)).toArray

theorem bytes_size : bytes.size = 668 := by
  have stub : (X86UnconditionalJump.Block.code (jumpDelta 0 149)).length = 5 := rfl
  simp [bytes, emitJoinLoop_size, stub]

theorem bytes_short : 32768 + bytes.size < 2 ^ 47 := by rw [bytes_size]; decide

theorem enters : Jump (.ofArray bytes) 0 149 := by
  have size : (NativeImage.View.ofArray bytes).size = 668 := bytes_size
  exact jumpPlaced_of_emitted (by omega) (by omega) (by omega)
    (code_in_list [] (X86UnconditionalJump.Block.code (jumpDelta 0 149)) (emitJoinLoop .lessUnsigned 5 667 ++ [0x90]))

theorem loop_placed : JoinLoop (.ofArray bytes) .lessUnsigned 5 667 := by
  have size : (NativeImage.View.ofArray bytes).size = 668 := bytes_size
  exact joinLoop_of_emitted _ _ 5 667 (by omega) (by omega) (.inr le_rfl) (by omega)
    (code_in_list (X86UnconditionalJump.Block.code (jumpDelta 0 149)) (emitJoinLoop .lessUnsigned 5 667) [0x90])

/-! ## The memory: two lists of keys with their values -/

section Memory

variable (xs ys : List (Word × Word)) (small : Small (xs.map Prod.fst) (ys.map Prod.fst))

abbrev first : Place := PairExamples.x (xs.map Prod.fst) (ys.map Prod.fst) small
abbrev second : Place := PairExamples.y (xs.map Prod.fst) (ys.map Prod.fst) small

theorem first_count : (first xs ys small).window.count = xs.length := by
  rw [← ordinals_length, show ordinals (first xs ys small).window = _ from PairExamples.ordinalsX _ _ small]
  simp

theorem second_count : (second xs ys small).window.count = ys.length := by
  rw [← ordinals_length, show ordinals (second xs ys small).window = _ from PairExamples.ordinalsY _ _ small]
  simp

def wideX : WordRegion.Region 4 := ⟨4096, by decide, X86CanonicalSpan.area_low _ _ (by decide), by decide⟩
def wideY : WordRegion.Region 4 := ⟨4128, by decide, X86CanonicalSpan.area_low _ _ (by decide), by decide⟩
def valueRegion : Region 8 := ⟨12288, by decide, X86CanonicalSpan.area_low _ _ (by decide)⟩

/-- The values of the first list stand from 12296 on, behind one word that says nothing. -/
def columnX : Column (first xs ys small) where
  region := valueRegion
  front := 0
  room := by
    have := small.first
    rw [first_count]
    rw [List.length_map] at this
    omega
  slot := wideX.cell 3
  values i := (xs.map Prod.snd).getD i 0

/-- The values of the second list stand from 12328 on. -/
def columnY : Column (second xs ys small) where
  region := valueRegion
  front := 4
  room := by
    have := small.second
    rw [second_count]
    rw [List.length_map] at this
    omega
  slot := wideY.cell 3
  values i := (ys.map Prod.snd).getD i 0

/-- The fourth words of the two headers and the two columns. -/
def columnWords : List (ℕ × Word) :=
  [(4120, 12288), (4152, 12320)] ++ ((List.ofFn fun i : Fin xs.length => (12296 + 8 * i.val, (xs[i]).2)) ++
    List.ofFn fun j : Fin ys.length => (12328 + 8 * j.val, (ys[j]).2))

def words (px py : ℕ) : List (ℕ × Word) :=
  PairExamples.words (xs.map Prod.fst) (ys.map Prod.fst) px py ++ columnWords xs ys

/-- The machine at the stub. The two position words are any numbers. -/
def machine (px py : ℕ) : Native := mapped bytes (words xs ys px py) [(3, 4096), (14, 4128), (13, 1), (9, 0)]

include small in
private theorem columns_where {w : ℕ × Word} (member : w ∈ columnWords xs ys) :
    w.1 = 4120 ∨ w.1 = 4152 ∨ 12296 ≤ w.1 ∧ w.1 + 8 ≤ 12352 := by
  have one := small.first
  have two := small.second
  rw [List.length_map] at one two
  rcases List.mem_append.mp member with front | values
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at front
    rcases front with rfl | rfl <;> simp
  · rcases List.mem_append.mp values with here | there
    · obtain ⟨i, rfl⟩ := List.mem_ofFn.mp here
      have := i.isLt
      dsimp only
      omega
    · obtain ⟨i, rfl⟩ := List.mem_ofFn.mp there
      have := i.isLt
      dsimp only
      omega

include small in
private theorem columns_apart : (columnWords xs ys).Pairwise fun v w => v.1 + 8 ≤ w.1 ∨ w.1 + 8 ≤ v.1 := by
  have one := small.first
  rw [List.length_map] at one
  refine List.pairwise_append.mpr ⟨by simp, List.pairwise_append.mpr ⟨List.pairwise_ofFn.mpr fun i j earlier => ?_,
    List.pairwise_ofFn.mpr fun i j earlier => ?_, fun v here w there => ?_⟩, fun v front w values => ?_⟩
  · have : i.val < j.val := earlier
    dsimp only
    omega
  · have : i.val < j.val := earlier
    dsimp only
    omega
  · obtain ⟨i, rfl⟩ := List.mem_ofFn.mp here
    obtain ⟨j, rfl⟩ := List.mem_ofFn.mp there
    have := i.isLt
    dsimp only
    omega
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at front
    rcases List.mem_append.mp values with here | there
    · obtain ⟨i, rfl⟩ := List.mem_ofFn.mp here
      rcases front with rfl | rfl <;> dsimp only <;> omega
    · obtain ⟨i, rfl⟩ := List.mem_ofFn.mp there
      rcases front with rfl | rfl <;> dsimp only <;> omega

include small in
theorem separate (px py : ℕ) : Distinct bytes (words xs ys px py) := by
  refine distinct_of_words _ _ (fun w member => ?_) (List.pairwise_append.mpr
    ⟨PairExamples.words_apart _ _ px py, columns_apart xs ys small, fun v front w back => ?_⟩)
  · rcases List.mem_append.mp member with front | back
    · have := PairExamples.words_where _ _ small front
      omega
    · have := columns_where xs ys small back
      omega
  · have := PairExamples.words_where _ _ small front
    have := columns_where xs ys small back
    omega

private theorem slotX_places : ∀ j : Fin 8, X86WriteWords.physicalAddress (wideX.cell 3).address j.val = 4120 + j.val := by
  decide +kernel

private theorem slotY_places : ∀ j : Fin 8, X86WriteWords.physicalAddress (wideY.cell 3).address j.val = 4152 + j.val := by
  decide +kernel

private theorem value_places : ∀ (i : Fin 8) (j : Fin 8),
    X86WriteWords.physicalAddress ((valueRegion.wordCell i).cell 0).address j.val = 12288 + 8 * i.val + j.val := by
  decide +kernel

/-- Both columns are in memory. -/
theorem columns_installed (registers : List (Fin 16 × Word)) (px py : ℕ) :
    (columnX xs ys small).Holds (mapped bytes (words xs ys px py) registers) ∧
      (columnY xs ys small).Holds (mapped bytes (words xs ys px py) registers) := by
  have apart := separate xs ys small px py
  have listed {w : ℕ × Word} (member : w ∈ columnWords xs ys) : w ∈ words xs ys px py := List.mem_append_right _ member
  refine ⟨⟨?_, fun i within => ?_⟩, ⟨?_, fun i within => ?_⟩⟩
  · have address : valueRegion.atWord 0 = 12288 := by decide +kernel
    exact address.symm ▸ mapped_reads bytes _ _ apart (listed (List.mem_append_left _ (.head _))) slotX_places
  · rw [first_count] at within
    have value : (xs.map Prod.snd).getD i 0 = (xs[i]).2 := by simp [List.getD_eq_getElem?_getD, within]
    change X86PlacedMemory.Reads _ _ ((xs.map Prod.snd).getD i 0)
    rw [value]
    refine mapped_reads bytes _ _ apart (location := 12296 + 8 * i) (listed (List.mem_append_right _ (List.mem_append_left _
      (List.mem_ofFn.mpr ⟨⟨i, within⟩, rfl⟩)))) fun j => (value_places _ j).trans ?_
    change 12288 + 8 * (0 + (i + 1)) + j.val = _
    omega
  · have address : valueRegion.atWord 4 = 12320 := by decide +kernel
    exact address.symm ▸ mapped_reads bytes _ _ apart (listed (List.mem_append_left _ (.tail _ (.head _)))) slotY_places
  · rw [second_count] at within
    have value : (ys.map Prod.snd).getD i 0 = (ys[i]).2 := by simp [List.getD_eq_getElem?_getD, within]
    change X86PlacedMemory.Reads _ _ ((ys.map Prod.snd).getD i 0)
    rw [value]
    refine mapped_reads bytes _ _ apart (location := 12328 + 8 * i) (listed (List.mem_append_right _ (List.mem_append_right _
      (List.mem_ofFn.mpr ⟨⟨i, within⟩, rfl⟩)))) fun j => (value_places _ j).trans ?_
    change 12288 + 8 * (4 + (i + 1)) + j.val = _
    omega

theorem beside : ColumnsBeside (.ofArray bytes) codeBase (columnX xs ys small) (columnY xs ys small) where
  windows := PairExamples.beside _ _ small bytes bytes_short
  first := ⟨(by decide +kernel : Disjoint (footprint (wideX.cell 3).address)
      (NativePostingCursor.positionBytes headerX ∪ NativePostingCursor.positionBytes headerY)),
    (by decide +kernel : ∀ i : Fin 8, Disjoint (footprint ((valueRegion.wordCell i).cell 0).address)
      (NativePostingCursor.positionBytes headerX ∪ NativePostingCursor.positionBytes headerY))⟩
  second := ⟨(by decide +kernel : Disjoint (footprint (wideY.cell 3).address)
      (NativePostingCursor.positionBytes headerX ∪ NativePostingCursor.positionBytes headerY)),
    (by decide +kernel : ∀ i : Fin 8, Disjoint (footprint ((valueRegion.wordCell i).cell 0).address)
      (NativePostingCursor.positionBytes headerX ∪ NativePostingCursor.positionBytes headerY))⟩

/-- After the jump of the stub everything is there that the loop asks for. -/
theorem started (other : OtherOpcodeHandlers) (extra : OtherTwoByteHandlers) (vector : VectorOpcodeHandlers) (px py : ℕ) :
    letI : OtherOpcodeHandlers := searchHandlers other extra
    letI : VectorOpcodeHandlers := vector
    ∃ state, (fetches 1).run (machine xs ys px py) = .ok () state ∧
      JoinCalled (.ofArray bytes) codeBase .lessUnsigned 5 (columnX xs ys small) (columnY xs ys small) .all state := by
  let : OtherOpcodeHandlers := searchHandlers other extra
  let : VectorOpcodeHandlers := vector
  have apart := separate xs ys small px py
  obtain ⟨point⟩ := mapped_at bytes (words xs ys px py) [(3, 4096), (14, 4128), (13, 1), (9, 0)] apart bytes_short
  obtain ⟨controls⟩ := mapped_controls bytes (words xs ys px py) [(3, 4096), (14, 4128), (13, 1), (9, 0)]
  obtain ⟨windowsX, windowsY⟩ := PairExamples.installed _ _ small [(3, 4096), (14, 4128), (13, 1), (9, 0)] apart
    fun _ member => List.mem_append_left _ member
  obtain ⟨valuesX, valuesY⟩ := columns_installed xs ys small [(3, 4096), (14, 4128), (13, 1), (9, 0)] px py
  obtain ⟨state, ran, jumped, there⟩ :=
    X86PlacedScalar.jump (X86PlacedFrameAddress.nativeBase (X86Shift.linkedHandlers other)) extra vector point enters
  have frame := X86StateFrame.registerOnly jumped
  exact ⟨state, ran, ⟨⟨there, ⟨controls.transport frame (by decide)⟩, (frame.lookup 3 (by decide)).trans (mapped_lookup _ _ _ rfl),
      (frame.lookup 14 (by decide)).trans (mapped_lookup _ _ _ rfl), (frame.lookup 13 (by decide)).trans (mapped_lookup _ _ _ rfl),
      ⟨0, (frame.lookup 9 (by decide)).trans (mapped_lookup _ _ _ rfl), tests_all⟩,
      windowsX.kept frame (Place.Spared.empty _), windowsY.kept frame (Place.Spared.empty _)⟩,
    valuesX.kept frame (Column.Spared.empty _), valuesY.kept frame (Column.Spared.empty _)⟩⟩

end Memory

/-! ## The space and the match -/

/-- The symbols of the atoms. -/
inductive Sym
  | r | s | pair | a | b | d | e | h | k | l
  deriving DecidableEq, Repr

inductive Var
  | x | y | z
  deriving DecidableEq, Repr

instance : Fintype Var := ⟨{.x, .y, .z}, fun v => by cases v <;> decide⟩

/-- Atoms and patterns of the calculus: constants and binary nodes, and for patterns variables. -/
abbrev Atom := Commutative.Tm Sym
abbrev Pattern := Commutative.Pat Var Sym

/-- Atoms are compared as they are written: no symbol commutes. -/
abbrev L : TermLayer Var Atom Pattern := termLayer fun _ => false
abbrev m : Matcher Var Atom Pattern := cmatch fun _ => false

/-- `(r $x $y)`, `(s $y $z)` and `($x $z)`. -/
def p : Pattern := .node .r (.var .x) (.var .y)
def q : Pattern := .node .s (.var .y) (.var .z)
def t : Pattern := .node .pair (.var .x) (.var .z)

/-- An atom of two symbols under a head. -/
def fact (f u w : Sym) : Atom := .node f (.leaf u) (.leaf w)

/-- An occurrence is an atom with a number, so that an atom can stand in the space twice. -/
abbrev Occ := Atom × ℕ

/-- The space: `(r a k)` twice, `(r b l)`, `(s k d)` twice, `(s l e)`. -/
def space : Finset Occ :=
  {(fact .r .a .k, 0), (fact .r .a .k, 1), (fact .r .b .l, 2), (fact .s .k .d, 3), (fact .s .k .d, 4), (fact .s .l .e, 5)}

/-- **The match in the calculus** has five answers: `(a d)` four times and `(b e)` once. -/
theorem match_answers : answers L m Prod.fst (matchBoth p q [t]) space =
    {fact .pair .a .d, fact .pair .a .d, fact .pair .a .d, fact .pair .a .d, fact .pair .b .e} := by
  decide +kernel

/-! ## Its index -/

/-- The numbers of the symbols. -/
def number : Sym → ℕ
  | .a => 1 | .b => 2 | .d => 3 | .e => 4 | .k => 5 | .h => 6 | .l => 7 | _ => 0

def symbol (word : Word) : Sym :=
  if word = 1 then .a else if word = 2 then .b else if word = 3 then .d else if word = 4 then .e else .pair

/-- The number of what a variable is bound to. -/
def numberAt (v : Var) (τ : Subst Var Atom) : ℕ :=
  match τ v with
  | some (.leaf c) => number c
  | _ => 0

def wordAt (v : Var) (τ : Subst Var Atom) : Word := BitVec.ofNat 64 (numberAt v τ)

/-- The atom that two words stand for. -/
def atom (pair : Word × Word) : Atom := fact .pair (symbol pair.1) (symbol pair.2)

/-- `v` is bound to `one`, `w` to `two`, and nothing else. -/
def bound (v : Var) (one : Sym) (w : Var) (two : Sym) : Subst Var Atom := fun u =>
  if u = v then some (.leaf one) else if u = w then some (.leaf two) else none

def rowsP : List (Subst Var Atom) := [bound .x .a .y .k, bound .x .a .y .k, bound .x .b .y .l]
def rowsQ : List (Subst Var Atom) := [bound .z .d .y .k, bound .z .d .y .k, bound .z .e .y .l]

/-- Keys and values as they stand in memory: the key is the number of `$y`. -/
def recordsP : List (Word × Word) := [(5, 1), (5, 1), (7, 2)]
def recordsQ : List (Word × Word) := [(5, 3), (5, 3), (7, 4)]

theorem small : Small (recordsP.map Prod.fst) (recordsQ.map Prod.fst) := ⟨by decide, by decide⟩

theorem value_of {rows : List (Subst Var Atom)} {v : Var} {records : List (Word × Word)}
    (same : records.map Prod.snd = rows.map (wordAt v)) (i : ℕ) (τ : Subst Var Atom) (here : rows[i]? = some τ) :
    (records.map Prod.snd).getD i 0 = wordAt v τ := by
  rw [same, List.getD_eq_getElem?_getD, List.getElem?_map, here]
  rfl

/-- **The assumption about memory holds here**, for both patterns: each occurrence is listed once,
and the keys ascend. -/
def indexP : SortedIndex m Prod.fst space p (numberAt .y) (wordAt .x) (columnX recordsP recordsQ small) where
  rows := rowsP
  once := by decide +kernel
  keys := (PairExamples.ordinalsX _ _ small).trans (by decide)
  values := value_of (by decide)
  ascends := (PairExamples.ordinalsX _ _ small).symm ▸ (by decide : ([5, 5, 7] : List ℕ).Pairwise (· ≤ ·))

def indexQ : SortedIndex m Prod.fst space q (numberAt .y) (wordAt .z) (columnY recordsP recordsQ small) where
  rows := rowsQ
  once := by decide +kernel
  keys := (PairExamples.ordinalsY _ _ small).trans (by decide)
  values := value_of (by decide)
  ascends := (PairExamples.ordinalsY _ _ small).symm ▸ (by decide : ([5, 5, 7] : List ℕ).Pairwise (· ≤ ·))

theorem encoding : Encoding L m Prod.fst space p q t (numberAt .y) (numberAt .y) (wordAt .x) (wordAt .z) atom where
  decides τ first ρ second := by
    rw [← indexP.once] at first
    rw [← indexQ.once] at second
    refine Iff.trans ((by decide +kernel : ∀ τ ∈ rowsP, ∀ ρ ∈ rowsQ, numberAt .y τ = numberAt .y ρ ↔
      ∀ v ∈ L.vars p, v ∈ L.vars q → Commutative.optCeq (fun _ => false) (τ v) (ρ v) = true) τ first ρ second) ?_
    exact forall₃_congr fun v _ _ => Commutative.optCeq_iff
  makes τ first ρ second agree := by
    rw [← indexP.once] at first
    rw [← indexQ.once] at second
    have same : numberAt .y τ = numberAt .y ρ := (by decide +kernel : ∀ τ ∈ rowsP, ∀ ρ ∈ rowsQ,
      (∀ v ∈ L.vars p, v ∈ L.vars q → Commutative.optCeq (fun _ => false) (τ v) (ρ v) = true) →
        numberAt .y τ = numberAt .y ρ) τ first ρ second fun v one two => Commutative.optCeq_iff.mpr (agree v one two)
    exact ⟨_, (by decide +kernel : ∀ τ ∈ rowsP, ∀ ρ ∈ rowsQ, numberAt .y τ = numberAt .y ρ →
      L.inst (L.onVars p ρ τ) t = some (atom (wordAt .x τ, wordAt .z ρ))) τ first ρ second same, L.equivalence.refl _⟩

/-! ## The run -/

/-- The pairs of words that come out, in their order. -/
def pairs : List (Word × Word) := [(1, 3), (1, 3), (1, 3), (1, 3), (2, 4)]

theorem answers_listed : answersFrom (first recordsP recordsQ small) (second recordsP recordsQ small) .all =
    [paired 5 0 0, paired 5 0 1, paired 5 1 0, paired 5 1 1, paired 7 2 2] := by
  rw [answersFrom, show ordinals (first recordsP recordsQ small).window = [5, 5, 7] from PairExamples.ordinalsX _ _ small,
    show ordinals (second recordsP recordsQ small).window = [5, 5, 7] from PairExamples.ordinalsY _ _ small]
  exact drain_all_eq _ (by decide +kernel) (by decide +kernel)

theorem handed_listed : handedOver (columnX recordsP recordsQ small) (columnY recordsP recordsQ small) = pairs := by
  rw [handedOver, answers_listed]
  rfl

/-- If the second window has the next key of the first one, there is one change of side. -/
theorem turnsCost_of_hit {x y : Place} (xSorted : (ordinals x.window).Pairwise (· ≤ ·))
    (ySorted : (ordinals y.window).Pairwise (· ≤ ·)) {c : Bound ℕ} {v : ℕ}
    (asked : (ofSorted (ordinals x.window) xSorted).seek c = some v)
    (offered : (ofSorted (ordinals y.window) ySorted).seek (.ge v) = some v) :
    turnsCost xSorted ySorted c = turnCost y v + 10 := by
  have hit := chase_of_hit (X := ofSorted (ordinals x.window) xSorted) (L := .same) offered
  have common : ((ofSorted (ordinals x.window) xSorted).inter (ofSorted (ordinals y.window) ySorted)).seek c = some v := by
    rw [← common_same, ← alternate_eq, asked]
    exact congrArg Prod.fst hit
  rw [turnsCost, changes_of_some _ _ _ asked, hit, common]
  rfl

private theorem advance_at {x y : Place} (xSorted : (ordinals x.window).Pairwise (· ≤ ·))
    (ySorted : (ordinals y.window).Pairwise (· ≤ ·)) (k i j : ℕ) : advanceCost xSorted ySorted (paired k i j) =
      if (ordinals y.window)[j + 1]? = some k then 21
      else (if j + 1 < y.window.count then 13 else 6) + if (ordinals x.window)[i + 1]? = some k then 23
        else (if i + 1 < x.window.count then 13 else 6) + turnsCost xSorted ySorted (.gt k) := rfl

/-- The exact counts: 92 instructions to the first answer, 22 within a row, 37 to the next row of
the same key, 80 to the next key, and 13 to see that there is no more. -/
theorem counts : (List.range 6).map (joinClock indexP.ascends indexQ.ascends .all) = [92, 114, 151, 173, 253, 266] := by
  have all : turnsCost indexP.ascends indexQ.ascends .all = 52 :=
    (turnsCost_of_hit _ _ (v := 5) (by decide +kernel) (by decide +kernel)).trans (by decide +kernel)
  have beyond : turnsCost indexP.ascends indexQ.ascends (.gt 5) = 53 :=
    (turnsCost_of_hit _ _ (v := 7) (by decide +kernel) (by decide +kernel)).trans (by decide +kernel)
  have none_ : turnsCost indexP.ascends indexQ.ascends (.gt 7) = 0 := turnsCost_of_none _ _ (by decide +kernel)
  have start : beginCost indexP.ascends indexQ.ascends .all = 92 := by
    rw [beginCost, all]
    decide +kernel
  have within : advanceCost indexP.ascends indexQ.ascends (paired 5 0 0) = 21 := by
    rw [advance_at, ite_eq_left (by decide +kernel)]
  have again : advanceCost indexP.ascends indexQ.ascends (paired 5 1 0) = 21 := by
    rw [advance_at, ite_eq_left (by decide +kernel)]
  have down : advanceCost indexP.ascends indexQ.ascends (paired 5 0 1) = 36 := by
    rw [advance_at, ite_eq_right (by decide +kernel : ¬ (ordinals (second recordsP recordsQ small).window)[1 + 1]? = some 5),
      ite_eq_left (by decide +kernel : (ordinals (first recordsP recordsQ small).window)[0 + 1]? = some 5)]
    decide +kernel
  have next : advanceCost indexP.ascends indexQ.ascends (paired 5 1 1) = 79 := by
    rw [advance_at, ite_eq_right (by decide +kernel : ¬ (ordinals (second recordsP recordsQ small).window)[1 + 1]? = some 5),
      ite_eq_right (by decide +kernel : ¬ (ordinals (first recordsP recordsQ small).window)[1 + 1]? = some 5), beyond]
    decide +kernel
  have last : advanceCost indexP.ascends indexQ.ascends (paired 7 2 2) = 12 := by
    rw [advance_at, ite_eq_right (by decide +kernel : ¬ (ordinals (second recordsP recordsQ small).window)[2 + 1]? = some 7),
      ite_eq_right (by decide +kernel : ¬ (ordinals (first recordsP recordsQ small).window)[2 + 1]? = some 7), none_]
    decide +kernel
  simp only [joinClock, answers_listed, start, List.range, List.range.loop, List.map_cons, List.map_nil, List.take_succ_cons,
    List.take_zero, List.take_nil, List.sum_cons, List.sum_nil, within, again, down, next, last]
  decide

/-- **The bytes hand over the match on this space.** After the jump of the stub the pair (1, 3),
which stands for `(a d)`, is in `r8` and `r9` after 92, 114, 151 and 173 instructions, the pair
(2, 4), which stands for `(b e)`, after 253, and after 266 the loop has left. These atoms are the
answers of the match in the calculus, as a bag: `(a d)` four times and `(b e)` once. -/
theorem hands_over_the_match (other : OtherOpcodeHandlers) (extra : OtherTwoByteHandlers) (vector : VectorOpcodeHandlers)
    (px py : ℕ) :
    letI : OtherOpcodeHandlers := searchHandlers other extra
    letI : VectorOpcodeHandlers := vector
    ∃ state, (fetches 1).run (machine recordsP recordsQ px py) = .ok () state ∧
      (HandsPair other extra vector (.ofArray bytes) codeBase 5 92 state (1, 3) ∧
        HandsPair other extra vector (.ofArray bytes) codeBase 5 114 state (1, 3) ∧
        HandsPair other extra vector (.ofArray bytes) codeBase 5 151 state (1, 3) ∧
        HandsPair other extra vector (.ofArray bytes) codeBase 5 173 state (1, 3) ∧
        HandsPair other extra vector (.ofArray bytes) codeBase 5 253 state (2, 4)) ∧
      LeavesAfter other extra vector (.ofArray bytes) codeBase 667 266 state ∧
      (pairs.map atom : Multiset Atom) = answers L m Prod.fst (matchBoth p q [t]) space := by
  obtain ⟨state, ran, called⟩ := started recordsP recordsQ small other extra vector px py
  obtain ⟨handed, leaves, _⟩ := match_in_bytes other extra vector loop_placed (beside recordsP recordsQ small)
    Commutative.cmatch_sound Commutative.cmatch_complete Commutative.cmatch_minimal encoding indexP indexQ called
  have equal := match_in_bytes_eq Commutative.cmatch_sound Commutative.cmatch_complete Commutative.cmatch_minimal
    (fun _ _ => Commutative.ceq_noComm_iff.mp) encoding indexP indexQ
  rw [handed_listed] at handed leaves equal
  have clocks (n : ℕ) (inside : n < 6) : joinClock indexP.ascends indexQ.ascends .all n = ([92, 114, 151, 173, 253, 266][n]'inside) := by
    have := congrArg (fun l : List ℕ => l[n]?) counts
    simpa [inside, List.getElem?_eq_getElem] using this
  have at_ (n : ℕ) (inside : n < 5) : HandsPair other extra vector (.ofArray bytes) codeBase 5
      ([92, 114, 151, 173, 253, 266][n]'(inside.trans (by decide))) state (pairs[n]'inside) := by
    rw [← clocks n (inside.trans (by decide))]
    exact (handed n inside.le _).mpr (List.getElem?_eq_getElem inside)
  rw [show pairs.length = 5 from rfl, clocks 5 (by decide)] at leaves
  exact ⟨state, ran, ⟨at_ 0 (by decide), at_ 1 (by decide), at_ 2 (by decide), at_ 3 (by decide), at_ 4 (by decide)⟩, leaves, equal⟩

/-! ## An index that is not sorted -/

/-- Another space: `(r a k)`, `(s h e)` and `(s k d)`. -/
def otherSpace : Finset Occ := {(fact .r .a .k, 0), (fact .s .h .e, 1), (fact .s .k .d, 2)}

/-- The match has the answer `(a d)` there. -/
theorem other_answers : answers L m Prod.fst (matchBoth p q [t]) otherSpace = {fact .pair .a .d} := by decide +kernel

/-- The rows of `(s $y $z)` as they stand in the space: the key of `h` is 6 and that of `k` is 5. -/
def otherP : List (Word × Word) := [(5, 1)]
def otherQ : List (Word × Word) := [(6, 4), (5, 3)]

theorem otherSmall : Small (otherP.map Prod.fst) (otherQ.map Prod.fst) := ⟨by decide, by decide⟩

/-- Everything of `SortedIndex` holds of this memory but the order of the keys. -/
theorem listed_but_not_sorted :
    (([bound .z .e .y .h, bound .z .d .y .k] : List (Subst Var Atom)) : Multiset (Subst Var Atom)) =
        found m Prod.fst otherSpace q ∧
      ordinals (second otherP otherQ otherSmall).window = [bound .z .e .y .h, bound .z .d .y .k].map (numberAt .y) ∧
      ¬ (ordinals (second otherP otherQ otherSmall).window).Pairwise (· ≤ ·) := by
  have keys : ordinals (second otherP otherQ otherSmall).window = [6, 5] := PairExamples.ordinalsY _ _ otherSmall
  exact ⟨by decide +kernel, keys.trans (by decide), by rw [keys]; decide⟩

/-- **Negative: without the order the answer is missed.** The first search halves the keys
`[6, 5]` for 5, ends at the front, reads 6, and takes it back to the first window, which has
nothing from 6 on. After 96 instructions the loop has left, and it has handed over nothing. -/
theorem unsorted_index_misses (other : OtherOpcodeHandlers) (extra : OtherTwoByteHandlers) (vector : VectorOpcodeHandlers)
    (px py : ℕ) :
    letI : OtherOpcodeHandlers := searchHandlers other extra
    letI : VectorOpcodeHandlers := vector
    ∃ state, (fetches 1).run (machine otherP otherQ px py) = .ok () state ∧
      LeavesAfter other extra vector (.ofArray bytes) codeBase 667 96 state := by
  let : OtherOpcodeHandlers := searchHandlers other extra
  let : VectorOpcodeHandlers := vector
  have apart := (beside otherP otherQ otherSmall).windows
  have code := loop_placed.bytes.meet
  have keysX : ordinals (first otherP otherQ otherSmall).window = [5] := PairExamples.ordinalsX _ _ otherSmall
  have keysY : ordinals (second otherP otherQ otherSmall).window = [6, 5] := PairExamples.ordinalsY _ _ otherSmall
  have sorted : (ordinals (first otherP otherQ otherSmall).window).Pairwise (· ≤ ·) := by rw [keysX]; decide
  obtain ⟨state, ran, ⟨⟨⟨point⟩, ⟨controls⟩, rbx, r14, one, ⟨key, held, tests⟩, firstHeld, secondHeld⟩, _, _⟩⟩ :=
    started otherP otherQ otherSmall other extra vector px py
  obtain ⟨placed, findRun, findFrame, ⟨rbx', r14', one', ⟨pos, means, reader⟩, held'⟩, ⟨atStep⟩⟩ := prelude_fetched other extra
    vector apart code (occurrences_labelled sorted) point controls rbx r14 one held tests firstHeld secondHeld
  obtain rfl : pos = 0 := (StandsFor.unique means ((occurrences_labelled sorted).standsFor .all)
    (by rw [(occurrences_labelled sorted).covers]; exact reader.bounded) (by decide +kernel)).trans (by decide +kernel)
  obtain ⟨stepped, stepRun, stepFrame, reached⟩ := step_fetched other extra vector (first otherP otherQ otherSmall) (h := 3)
    (start := 5 + 144 + 88) code.again code.step atStep (controls.transport findFrame turnClobbers_data) rbx' one' reader
    apart.codeFirst apart.ownFirst
  rw [keysX] at reached
  obtain ⟨answer, moved, ⟨atTurn⟩⟩ := reached
  -- the second window answers 6 to 5
  obtain ⟨turned, turnRun, turnFrame, outcome⟩ := turn_fetched other extra vector (second otherP otherQ otherSmall) (h := 14)
    (by decide) code.turns.second atTurn ((controls.transport findFrame turnClobbers_data).transport stepFrame stepClobbers_data)
    ((stepFrame.lookup 14 (by decide)).trans r14') ((stepFrame.lookup 13 (by decide)).trans one') answer
    (held'.kept stepFrame apart.secondSpared) apart.codeSecond apart.ownSecond
  rw [dite_eq_left (by decide +kernel : boundary (second otherP otherQ otherSmall).window (.ge 5) <
    (second otherP otherQ otherSmall).window.count)] at outcome
  obtain ⟨greater, _, there⟩ := outcome
  have six : (ordinals (second otherP otherQ otherSmall).window)[boundary (second otherP otherQ otherSmall).window (.ge 5)]'(by
      decide +kernel) = 6 := by decide +kernel
  rw [six] at greater there
  rw [ite_eq_right (by decide)] at there
  obtain ⟨atBack⟩ := there
  -- the first window has nothing from 6 on
  obtain ⟨left, backRun, _, ended⟩ := turn_fetched other extra vector (first otherP otherQ otherSmall) (h := 3)
    (by decide) code.turns.first atBack (((controls.transport findFrame turnClobbers_data).transport stepFrame
      stepClobbers_data).transport turnFrame turnClobbers_data)
    ((turnFrame.lookup 3 (by decide)).trans ((stepFrame.lookup 3 (by decide)).trans rbx'))
    ((turnFrame.lookup 13 (by decide)).trans ((stepFrame.lookup 13 (by decide)).trans one')) greater
    (moved.holds.kept turnFrame apart.firstSpared) apart.codeFirst apart.ownFirst
  rw [dite_eq_right (by decide +kernel : ¬ boundary (first otherP otherQ otherSmall).window (.ge 6) <
    (first otherP otherQ otherSmall).window.count)] at ended
  refine ⟨state, ran, left, ?_, ended.2⟩
  have total := X86FuelPrefix.fetches_then _ _ state turned left (X86FuelPrefix.fetches_then _ _ state stepped turned
    (X86FuelPrefix.fetches_then _ _ state placed stepped findRun stepRun) turnRun) backRun
  rwa [show findCost (first otherP otherQ otherSmall).window .all + 1 + stepCost (first otherP otherQ otherSmall) 0 +
    turnCost (second otherP otherQ otherSmall) 5 + turnCost (first otherP otherQ otherSmall) 6 = 96 by decide +kernel] at total

/-! ## An index in which the first header goes back -/

/-- The keys `[1, 4, 3]` with the values 1, 2, 3, and the key 4 with the value 9. -/
def loopP : List (Word × Word) := [(1, 1), (4, 2), (3, 3)]
def loopQ : List (Word × Word) := [(4, 9)]

theorem loopSmall : Small (loopP.map Prod.fst) (loopQ.map Prod.fst) := ⟨by decide, by decide⟩

abbrev loopFirst : Place := first loopP loopQ loopSmall
abbrev loopSecond : Place := second loopP loopQ loopSmall

/-- The machine is at the exit for answers and holds the one common key, 4, at its places. -/
structure AtFour (state : Native) : Prop where
  point : Nonempty (At (.ofArray bytes) state codeBase (5 + 657))
  controls : Nonempty (X86PlacedMemory.Controls state)
  shown : Shown (columnX loopP loopQ loopSmall) (columnY loopP loopQ loopSmall) (paired 4 1 0) state

private theorem keysFirst : ordinals loopFirst.window = [1, 4, 3] := PairExamples.ordinalsX _ _ loopSmall
private theorem keysSecond : ordinals loopSecond.window = [4] := PairExamples.ordinalsY _ _ loopSmall

/-- From any key below 4 in the first window the two turns lead to 4. -/
private theorem turns_to_four (other : OtherOpcodeHandlers) (extra : OtherTwoByteHandlers) (vector : VectorOpcodeHandlers)
    {v : ℕ} (front : boundary loopSecond.window (.ge v) = 0) (new : 4 ≠ v) {state : Native}
    (point : At (.ofArray bytes) state codeBase (5 + 289)) (controls : X86PlacedMemory.Controls state)
    (rbx : lookup state 3 = some loopFirst.header.pointer) (r14 : lookup state 14 = some loopSecond.header.pointer)
    (one : lookup state 13 = some 1) (brought : Holds state 10 v) (firstHeld : loopFirst.Holds state)
    (secondHeld : loopSecond.Holds state) (valuesFirst : (columnX loopP loopQ loopSmall).Holds state)
    (valuesSecond : (columnY loopP loopQ loopSmall).Holds state) :
    letI : OtherOpcodeHandlers := searchHandlers other extra
    letI : VectorOpcodeHandlers := vector
    ∃ after, (fetches (turnCost loopSecond v + turnCost loopFirst 4 + 10)).run state = .ok () after ∧ AtFour after := by
  let : OtherOpcodeHandlers := searchHandlers other extra
  let : VectorOpcodeHandlers := vector
  have apart := beside loopP loopQ loopSmall
  have code := loop_placed.bytes
  obtain ⟨turned, turnRun, turnFrame, outcome⟩ := turn_fetched other extra vector loopSecond (h := 14) (by decide)
    code.meet.turns.second point controls r14 one brought secondHeld apart.windows.codeSecond apart.windows.ownSecond
  simp only [front] at outcome
  rw [dite_eq_left (by decide +kernel : 0 < loopSecond.window.count)] at outcome
  obtain ⟨greater, moved, there⟩ := outcome
  have four : (ordinals loopSecond.window)[0]'(by decide +kernel) = 4 := by decide +kernel
  rw [four] at greater there
  rw [ite_eq_right new] at there
  obtain ⟨atBack⟩ := there
  have turnWide := joinBytes_wide (x := loopFirst) (y := loopSecond) turnFrame (by decide) Finset.subset_union_right
  obtain ⟨back, backRun, backFrame, outcome⟩ := turn_fetched other extra vector loopFirst (h := 3) (by decide)
    code.meet.turns.first atBack (controls.transport turnFrame turnClobbers_data)
    ((turnFrame.lookup 3 (by decide)).trans rbx) ((turnFrame.lookup 13 (by decide)).trans one) greater
    (firstHeld.kept turnFrame apart.windows.firstSpared) apart.windows.codeFirst apart.windows.ownFirst
  have place : boundary loopFirst.window (.ge 4) = 1 := by decide +kernel
  simp only [place] at outcome
  rw [dite_eq_left (by decide +kernel : 1 < loopFirst.window.count)] at outcome
  obtain ⟨hit, down, there⟩ := outcome
  have four' : (ordinals loopFirst.window)[1]'(by decide +kernel) = 4 := by decide +kernel
  rw [four'] at hit there
  rw [ite_eq_left rfl] at there
  obtain ⟨atLanding⟩ := there
  have backWide := joinBytes_wide (x := loopFirst) (y := loopSecond) backFrame (by decide) Finset.subset_union_left
  have through := (turnWide.trans backWide).mono (by simp : _ ⊆ joinClobbers)
    (by simp : _ ⊆ loopFirst.position ∪ loopSecond.position)
  have start : boundary loopSecond.window (.ge 4) = 0 := by decide +kernel
  obtain ⟨after, landRun, landFrame, shown, finish⟩ := landed_fetched other extra vector code (columnX loopP loopQ loopSmall)
    (columnY loopP loopQ loopSmall) (by rw [keysSecond]; decide) (k := 4) (i := 1) atLanding
    (controls.transport through joinClobbers_data) ((backFrame.lookup 3 (by decide)).trans ((turnFrame.lookup 3 (by decide)).trans rbx))
    ((backFrame.lookup 14 (by decide)).trans ((turnFrame.lookup 14 (by decide)).trans r14))
    ((backFrame.lookup 13 (by decide)).trans ((turnFrame.lookup 13 (by decide)).trans one)) hit (by rw [keysFirst]; rfl)
    (by rw [keysSecond]; decide) down (by rw [start]; exact moved.kept backFrame apart.windows.secondSpared)
    (valuesFirst.kept through apart.first) (valuesSecond.kept through apart.second)
  rw [start] at shown
  refine ⟨after, X86FuelPrefix.fetches_then _ 10 state back after (X86FuelPrefix.fetches_then _ _ state turned back turnRun
    backRun) landRun, finish, ⟨(controls.transport through joinClobbers_data).transport landFrame joinClobbers_data⟩, shown⟩

/-- **The same answer comes once more.** Behind 4 the first window has 3, which is a new key. The
second window answers 4 to it, and the search for 4 goes back in the first window. -/
theorem four_again (other : OtherOpcodeHandlers) (extra : OtherTwoByteHandlers) (vector : VectorOpcodeHandlers)
    {state : Native} (here : AtFour state) :
    letI : OtherOpcodeHandlers := searchHandlers other extra
    letI : VectorOpcodeHandlers := vector
    ∃ after, (fetches 104).run state = .ok () after ∧ AtFour after := by
  let : OtherOpcodeHandlers := searchHandlers other extra
  let : VectorOpcodeHandlers := vector
  have apart := beside loopP loopQ loopSmall
  have code := loop_placed.bytes
  obtain ⟨⟨atFound⟩, ⟨controls⟩, shown⟩ := here
  obtain ⟨hopped, jumpRun, jumped, ⟨atStart⟩⟩ := X86PlacedScalar.jump
    (X86PlacedFrameAddress.nativeBase (X86Shift.linkedHandlers other)) extra vector atFound loop_placed.back
  have jumpFrame := X86StateFrame.registerOnly jumped
  obtain ⟨⟨rbx, r14, one, ⟨word, r5, same⟩, _, _, _, down, along⟩, _, _, valuesFirst, valuesSecond⟩ := shown.kept jumpFrame
  have controls := controls.transport jumpFrame (by decide)
  -- the second window is at its end
  obtain ⟨ended, endRun, endFrame, reached⟩ := step_fetched other extra vector loopSecond (h := 14) code.toSecond code.along
    atStart controls r14 one along apart.windows.codeSecond apart.windows.ownSecond
  rw [keysSecond] at reached
  obtain ⟨rested, ⟨atRow⟩⟩ := reached
  have endWide := joinBytes_wide (x := loopFirst) (y := loopSecond) endFrame (by decide) Finset.subset_union_right
  -- the first one goes on with 3
  obtain ⟨stepped, stepRun, stepFrame, reached⟩ := step_fetched other extra vector loopFirst (h := 3) code.toFirst code.down
    atRow (controls.transport endFrame stepClobbers_data) ((endFrame.lookup 3 (by decide)).trans rbx)
    ((endFrame.lookup 13 (by decide)).trans one) (down.kept endFrame apart.windows.firstSpared) apart.windows.codeFirst
    apart.windows.ownFirst
  rw [keysFirst] at reached
  obtain ⟨three, moved, ⟨atTest⟩⟩ := reached
  have stepWide := joinBytes_wide (x := loopFirst) (y := loopSecond) stepFrame (by decide) Finset.subset_union_left
  obtain ⟨tested, testRun, testFrame, goes⟩ := equal_fetched other extra vector code.again atTest three (k := 4)
    ⟨word, (stepFrame.lookup 5 (by decide)).trans ((endFrame.lookup 5 (by decide)).trans r5), same⟩
  rw [ite_eq_right (by decide)] at goes
  obtain ⟨atTurn⟩ := goes
  have testWide := joinBytes_wide (x := loopFirst) (y := loopSecond) testFrame (by decide) (Finset.empty_subset _)
  have through := ((endWide.trans stepWide).trans testWide).mono (by simp : _ ⊆ joinClobbers)
    (by simp : _ ⊆ loopFirst.position ∪ loopSecond.position)
  have three' : Holds tested 10 3 := by
    obtain ⟨number, held, value⟩ := three
    exact ⟨number, (testFrame.lookup 10 (by decide)).trans held, value⟩
  obtain ⟨after, turnRun, found⟩ := turns_to_four other extra vector (v := 3) (by decide +kernel) (by decide) atTurn
    (controls.transport through joinClobbers_data)
    ((testFrame.lookup 3 (by decide)).trans ((stepFrame.lookup 3 (by decide)).trans ((endFrame.lookup 3 (by decide)).trans rbx)))
    ((testFrame.lookup 14 (by decide)).trans ((stepFrame.lookup 14 (by decide)).trans ((endFrame.lookup 14 (by decide)).trans r14)))
    ((testFrame.lookup 13 (by decide)).trans ((stepFrame.lookup 13 (by decide)).trans ((endFrame.lookup 13 (by decide)).trans one)))
    three' (moved.holds.kept testFrame (Place.Spared.empty _))
    ((rested.holds.kept stepFrame apart.windows.secondSpared).kept testFrame (Place.Spared.empty _))
    (valuesFirst.kept through apart.first) (valuesSecond.kept through apart.second)
  refine ⟨after, ?_, found⟩
  have total : (fetches (1 + stepCost loopSecond (0 + 1) + stepCost loopFirst (1 + 1) + 2 +
      (turnCost loopSecond 3 + turnCost loopFirst 4 + 10))).run state = .ok () after :=
    X86FuelPrefix.fetches_then _ _ state tested after (X86FuelPrefix.fetches_then _ 2 state stepped tested
    (X86FuelPrefix.fetches_then _ _ state ended stepped (X86FuelPrefix.fetches_then 1 _ state hopped ended jumpRun endRun)
      stepRun) testRun) turnRun
  rwa [show 1 + stepCost loopSecond (0 + 1) + stepCost loopFirst (1 + 1) + 2 +
    (turnCost loopSecond 3 + turnCost loopFirst 4 + 10) = 104 by decide +kernel] at total

/-- **Negative: without the order the loop may never end.** Called on this memory it hands over the
pair (2, 9) after 124 instructions, and then once more after every 104 instructions, for ever. -/
theorem unsorted_first_never_ends (other : OtherOpcodeHandlers) (extra : OtherTwoByteHandlers) (vector : VectorOpcodeHandlers)
    (px py : ℕ) :
    letI : OtherOpcodeHandlers := searchHandlers other extra
    letI : VectorOpcodeHandlers := vector
    ∃ state, (fetches 1).run (machine loopP loopQ px py) = .ok () state ∧
      ∀ rounds, HandsPair other extra vector (.ofArray bytes) codeBase 5 (124 + 104 * rounds) state (2, 9) := by
  let : OtherOpcodeHandlers := searchHandlers other extra
  let : VectorOpcodeHandlers := vector
  have apart := beside loopP loopQ loopSmall
  have code := loop_placed.bytes
  obtain ⟨state, ran, ⟨⟨⟨point⟩, ⟨controls⟩, rbx, r14, one, ⟨key, held, tests⟩, firstHeld, secondHeld⟩, valuesFirst, valuesSecond⟩⟩ :=
    started loopP loopQ loopSmall other extra vector px py
  -- the first header goes to the front, and its entry is 1
  obtain ⟨chosen, selectRun, selectFrame, rsi, ⟨atFind⟩⟩ :=
    X86PlacedRegisterMove.executes (searchHandlers other extra) vector point (by have := code.extent; omega) 3 6 _ rbx code.meet.select
  have select := X86StateFrame.registerOnly selectFrame
  obtain ⟨placed, findRun, findFrame, ready, ⟨atStep⟩⟩ := fetched_find other extra vector loopFirst.header loopFirst.region
    loopFirst.window atFind (controls.transport select (by decide)) code.meet.find rsi ((select.lookup 13 (by decide)).trans one)
    ((select.lookup 9 (by decide)).trans held) (firstHeld.kept select (Place.Spared.empty _)) apart.windows.codeFirst
    apart.windows.ownFirst tests
  rw [show boundary loopFirst.window .all = 0 by decide +kernel] at ready
  have findWide := joinBytes_wide (x := loopFirst) (y := loopSecond) (select.trans findFrame) (by decide)
    (by rw [Finset.empty_union]; exact Finset.subset_union_left)
  obtain ⟨stepped, stepRun, stepFrame, reached⟩ := step_fetched other extra vector loopFirst (h := 3) (start := 5 + 144 + 88)
    code.meet.again code.meet.step atStep (controls.transport findWide joinClobbers_data)
    ((findFrame.lookup 3 (by decide)).trans ((select.lookup 3 (by decide)).trans rbx))
    ((findFrame.lookup 13 (by decide)).trans ((select.lookup 13 (by decide)).trans one)) ready apart.windows.codeFirst
    apart.windows.ownFirst
  rw [keysFirst] at reached
  obtain ⟨answer, moved, ⟨atTurn⟩⟩ := reached
  have stepWide := joinBytes_wide (x := loopFirst) (y := loopSecond) stepFrame (by decide) Finset.subset_union_left
  have through := (findWide.trans stepWide).mono (by simp : _ ⊆ joinClobbers)
    (by simp : _ ⊆ loopFirst.position ∪ loopSecond.position)
  obtain ⟨four, turnRun, found⟩ := turns_to_four other extra vector (v := 1) (by decide +kernel) (by decide) atTurn
    (controls.transport through joinClobbers_data)
    ((stepFrame.lookup 3 (by decide)).trans ((findFrame.lookup 3 (by decide)).trans ((select.lookup 3 (by decide)).trans rbx)))
    ((stepFrame.lookup 14 (by decide)).trans ((findFrame.lookup 14 (by decide)).trans ((select.lookup 14 (by decide)).trans r14)))
    ((stepFrame.lookup 13 (by decide)).trans ((findFrame.lookup 13 (by decide)).trans ((select.lookup 13 (by decide)).trans one)))
    answer moved.holds
    (((secondHeld.kept select (Place.Spared.empty _)).kept findFrame apart.windows.secondSpared).kept stepFrame
      apart.windows.secondSpared)
    (valuesFirst.kept through apart.first) (valuesSecond.kept through apart.second)
  have begun := X86FuelPrefix.fetches_then _ _ state stepped four (X86FuelPrefix.fetches_then _ _ state placed stepped
    (X86FuelPrefix.fetches_then 1 _ state chosen placed selectRun findRun) stepRun) turnRun
  rw [show 1 + findCost loopFirst.window .all + stepCost loopFirst 0 +
    (turnCost loopSecond 1 + turnCost loopFirst 4 + 10) = 124 by decide +kernel] at begun
  refine ⟨state, ran, fun rounds => ?_⟩
  have always : ∃ after, (fetches (124 + 104 * rounds)).run state = .ok () after ∧ AtFour after := by
    induction rounds with
    | zero => exact ⟨four, begun, found⟩
    | succ rounds ih =>
      obtain ⟨before, sofar, here⟩ := ih
      obtain ⟨after, next, there⟩ := four_again other extra vector here
      exact ⟨after, by rw [Nat.mul_succ, ← Nat.add_assoc]; exact X86FuelPrefix.fetches_then _ 104 state before after sofar next, there⟩
  obtain ⟨after, all, there⟩ := always
  exact ⟨after, all, there.point, there.shown.first, there.shown.second⟩

end Mettapedia.Machines.TIsa.Cursors.MatchExamples
