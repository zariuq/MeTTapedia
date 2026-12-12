module

public import Mettapedia.OSLF.MeTTaIL.EngineCoded.Substitution

/-!
# Matching computed on codes

Matching a pattern against a term through an occurrence reading (`matchPatternReading`) is a structural recursion on
the pattern whose calls are all pairs of a part of the pattern, at its child address and under its binders, with a
part of the term (`matchCalls`). The values form a matrix, row by row: argument lists and vectors combine its
diagonal position by position (`argsCombine`), and a bag or set tries every remaining term element for each pattern
element in turn (`bagRun`). Each combination is computable on codes when the reading is, and so is matching through
the reading (`matchPatternReading_computable`). Plain matching is matching through the identity reading, so it is
computable on codes too (`matchPattern_computable`).
-/


@[expose] public section

set_option autoImplicit false

namespace Mettapedia.OSLF.MeTTaIL.EngineCoded

open Mettapedia.Computability
open Mettapedia.OSLF.MeTTaIL.Syntax
open Mettapedia.OSLF.MeTTaIL.Match
open Mettapedia.OSLF.MeTTaIL.PatternCode
open Mettapedia.OSLF.MeTTaIL.PatternCode.CodeComputable'
open CodeComputable

/-! ## Argument lists -/

/-- Combine the matches of an argument list position by position. -/
def argsCombine (results : List (List Bindings)) : List Bindings :=
  results.foldr (fun found rest => found.flatMap fun head => rest.filterMap (mergeBindings head)) [[]]

/-- **Ordered matching through a reading combines the matches position by position**, the argument at position
`position` met at child address `index + position`. -/
theorem matchArgsReading_eq (reading : OccurrenceReading) (path : List ℕ) (depth : ℕ) :
    ∀ (index : ℕ) (patterns terms : List Pattern),
      matchArgsReading (· == ·) reading path depth index patterns terms =
        if patterns.length = terms.length then
          argsCombine ((List.range patterns.length).map fun position =>
            matchPatternReading (· == ·) reading (path ++ [index + position]) depth
              (patterns.getD position (.bvar 0)) (terms.getD position (.bvar 0)))
        else []
  | _, [], [] => by simp [matchArgsReading, argsCombine]
  | _, [], _ :: _ => by simp [matchArgsReading]
  | _, _ :: _, [] => by simp [matchArgsReading]
  | index, pattern :: patterns, term :: terms => by
      simp only [matchArgsReading, matchArgsReading_eq reading path depth (index + 1) patterns terms,
        List.length_cons, Nat.add_right_cancel_iff]
      by_cases same : patterns.length = terms.length
      · have shifted : ∀ position : ℕ, index + 1 + position = index + (position + 1) := fun _ => by omega
        simp only [same, ite_true, List.range_succ_eq_map, List.map_cons, List.map_map, Function.comp_def,
          argsCombine, List.foldr_cons, Nat.add_zero, List.getD_cons_zero, List.getD_cons_succ, shifted,
          mergeBindingsWith_beq]
      · simp [same]

theorem argsCombine_computable : CodeComputable argsCombine :=
  list_foldr id (const [[]])
    (list_flatMap (fst.comp snd)
      (list_filterMap (snd.comp (snd.comp fst)) (mergeBindings_computable.comp (pair (snd.comp fst) snd))))

/-! ## The matrix of calls -/

/-- How many binders each part of a pattern sits under is computable on codes. -/
theorem partBinders_computable : CodeComputable partBinders :=
  (list_map ((underCalls_codeComputable (under := fun _ binders => binders) Computable.snd).comp
      (pair (const 0) CodeComputable.id)) (fst.comp snd)).of_eq fun pattern => by
    simp only [underCalls, List.map_map, Function.comp_def]
    exact List.map_fst_zip (partBinders_length pattern).le

/-- Every part of the pattern, at its child address and under its binders, paired with every part of the term, row
by row. -/
def matchCalls (parameter : List ℕ × ℕ × Pattern) (pattern : Pattern) : List ((List ℕ × ℕ × Pattern) × Pattern) :=
  (List.range (parts pattern).length).flatMap fun row => (parts parameter.2.2).map fun subterm =>
    ((parameter.1 ++ [row], parameter.2.1 + (partBinders pattern).getD row 0, subterm),
      (parts pattern).getD row (.bvar 0))

theorem matchCalls_computable : CodeComputable₂ matchCalls := by
  have pattern : CodeComputable fun input : ((List ℕ × ℕ × Pattern) × Pattern) × ℕ => input.1.2 := snd.comp fst
  have row : CodeComputable fun input : ((List ℕ × ℕ × Pattern) × Pattern) × ℕ => input.2 := snd
  have call : CodeComputable₂ fun (input : ((List ℕ × ℕ × Pattern) × Pattern) × ℕ) (subterm : Pattern) =>
      ((input.1.1.1 ++ [input.2], input.1.1.2.1 + (partBinders input.1.2).getD input.2 0, subterm),
        (parts input.1.2).getD input.2 (.bvar 0)) :=
    pair (pair (list_append (fst.comp (fst.comp (fst.comp fst))) (list_cons (row.comp fst) (const [])))
        (pair (nat_add (fst.comp (snd.comp (fst.comp (fst.comp fst))))
          (list_getD 0 (partBinders_computable.comp (pattern.comp fst)) (row.comp fst))) snd))
      (list_getD (.bvar 0) (parts_computable.comp (pattern.comp fst)) (row.comp fst))
  exact list_flatMap (list_range (list_length (parts_computable.comp snd)))
    (list_map (parts_computable.comp (snd.comp (snd.comp (fst.comp fst)))) call)

theorem getD_eq_getElem_of_lt {α : Type} (items : List α) (fallback : α) {position : ℕ}
    (inside : position < items.length) : items.getD position fallback = items[position] := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem inside, Option.getD_some]

theorem matchCalls_smaller (parameter : List ℕ × ℕ × Pattern) (pattern : Pattern) :
    ∀ call ∈ matchCalls parameter pattern, patternCode call.2 < patternCode pattern := by
  intro call member
  simp only [matchCalls, List.mem_flatMap, List.mem_map, List.mem_range] at member
  obtain ⟨row, inRow, subterm, _, rfl⟩ := member
  apply patternCode_lt_of_mem_parts
  rw [getD_eq_getElem_of_lt _ _ inRow]
  exact List.getElem_mem inRow

/-- The entry of a matrix stored row by row. -/
def entry (values : List (List Bindings)) (width row column : ℕ) : List Bindings :=
  values.getD (row * width + column) []

theorem getD_flatMap_rows {α β : Type} (f : α → β → List Bindings) :
    ∀ (rows : List α) (columns : List β) (row column : ℕ) (inRow : row < rows.length)
      (inColumn : column < columns.length),
      ((rows.flatMap fun r => columns.map (f r)).getD (row * columns.length + column) []) =
        f rows[row] columns[column]
  | [], _, _, _, inRow, _ => absurd inRow (Nat.not_lt_zero _)
  | r :: rows, columns, 0, column, _, inColumn => by
      have inMap : column < (columns.map (f r)).length := by simpa using inColumn
      rw [List.flatMap_cons, Nat.zero_mul, Nat.zero_add, List.getD_eq_getElem?_getD,
        List.getElem?_append_left inMap, List.getElem?_map, List.getElem?_eq_getElem inColumn]
      rfl
  | r :: rows, columns, row + 1, column, inRow, inColumn => by
      have shifted : (row + 1) * columns.length + column = columns.length + (row * columns.length + column) := by
        rw [Nat.succ_mul]; omega
      rw [List.flatMap_cons, shifted, List.getD_eq_getElem?_getD,
        List.getElem?_append_right (by simp), List.length_map, Nat.add_sub_cancel_left,
        ← List.getD_eq_getElem?_getD]
      exact getD_flatMap_rows f rows columns row column (Nat.lt_of_succ_lt_succ inRow) inColumn

/-- **The matrix of a node holds the matches of its parts**: the entry at a row and a column is the match, at the
part's child address and under its binders, of that part of the pattern with that part of the term. -/
theorem entry_matchCalls (reading : OccurrenceReading) (parameter : List ℕ × ℕ × Pattern) (pattern : Pattern)
    (row column : ℕ) (inRow : row < (parts pattern).length) (inColumn : column < (parts parameter.2.2).length) :
    entry ((matchCalls parameter pattern).map fun call =>
        matchPatternReading (· == ·) reading call.1.1 call.1.2.1 call.2 call.1.2.2)
        (parts parameter.2.2).length row column =
      matchPatternReading (· == ·) reading (parameter.1 ++ [row]) (parameter.2.1 + (partBinders pattern).getD row 0)
        ((parts pattern).getD row (.bvar 0)) ((parts parameter.2.2).getD column (.bvar 0)) := by
  unfold entry matchCalls
  rw [List.map_flatMap]
  simp only [List.map_map, Function.comp_def]
  refine (getD_flatMap_rows (fun row subterm => matchPatternReading (· == ·) reading (parameter.1 ++ [row])
      (parameter.2.1 + (partBinders pattern).getD row 0) ((parts pattern).getD row (.bvar 0)) subterm)
    (List.range (parts pattern).length) (parts parameter.2.2) row column (by simpa using inRow) inColumn).trans ?_
  rw [List.getElem_range, getD_eq_getElem_of_lt _ _ inColumn]

/-- The diagonal of a matrix stored row by row, with this many rows. -/
def diagonal (values : List (List Bindings)) (width count : ℕ) : List (List Bindings) :=
  (List.range count).map fun index => entry values width index index

theorem diagonal_computable :
    CodeComputable fun input : List (List Bindings) × ℕ × ℕ => diagonal input.1 input.2.1 input.2.2 :=
  list_map (list_range (snd.comp snd))
    (list_getD [] (fst.comp fst) (nat_add (CodeComputable.nat_mul snd (fst.comp (snd.comp fst))) snd))

theorem diagonal_eq (values : List (List Bindings)) (width count : ℕ) {value : ℕ → List Bindings}
    (stored : ∀ position, position < count → entry values width position position = value position) :
    diagonal values width count = (List.range count).map value :=
  List.map_congr_left fun position member => stored position (List.mem_range.mp member)

theorem getD_map_const {α : Type} (items : List α) (value position : ℕ) :
    (items.map fun _ => value).getD position value = value := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_map]
  cases items[position]? <;> rfl

theorem getD_take {α : Type} (items : List α) {count position : ℕ} (fallback : α) (inside : position < count) :
    (items.take count).getD position fallback = items.getD position fallback := by
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_take_of_lt inside]

/-! ## Occurrences -/

theorem readBinding_computable {reading : OccurrenceReading}
    (hReading : CodeComputable fun input : String × List ℕ × ℕ × Pattern =>
      reading input.1 input.2.1 input.2.2.1 input.2.2.2) :
    CodeComputable fun input : String × List ℕ × ℕ × Pattern =>
      readBinding reading input.1 input.2.1 input.2.2.1 input.2.2.2 :=
  (option_casesOn (onNone := fun _ => ([] : List Bindings)) (onSome := fun input read => [[(input.1, read)]])
    hReading (const []) (list_cons (list_cons (pair (fst.comp fst) snd) (const [])) (const []))).of_eq fun input => by
    unfold readBinding
    cases reading input.1 input.2.1 input.2.2.1 input.2.2.2 <;> rfl

/-! ## Bags and sets -/

/-- What a bag match reads: the matrix, its width, the term elements, the rest name, the kind, and the child address
and binder depth at which the rest is met. -/
abbrev BagContext := List (List Bindings) × ℕ × List Pattern × Option String × CollType × List ℕ × ℕ

/-- The end of a bag match: no rest name needs every term element used; a rest name reads the closed collection of
those left. -/
def bagBase (reading : OccurrenceReading) (context : BagContext) (columns : List ℕ) : List Bindings :=
  Option.casesOn (motive := fun _ => List Bindings) context.2.2.2.1
    (if columns.length = 0 then [[]] else [])
    fun name => readBinding reading name context.2.2.2.2.2.1 context.2.2.2.2.2.2
      (.collection context.2.2.2.2.1 (columns.map fun column => context.2.2.1.getD column (.bvar 0)) none)

/-- The calls of a bag match: place the next row on each free column in turn. -/
def bagCalls (_fuel : ℕ) (argument : BagContext × List ℕ × List ℕ) : List (BagContext × List ℕ × List ℕ) :=
  if argument.2.1.length = 0 then []
  else (List.range argument.2.2.length).map fun index =>
    (argument.1, argument.2.1.tail, argument.2.2.eraseIdx index)

/-- The combination of a bag match from the matches of the remaining rows. -/
def bagCombine (reading : OccurrenceReading) (_fuel : ℕ) (argument : BagContext × List ℕ × List ℕ)
    (results : List (List Bindings)) : List Bindings :=
  if argument.2.1.length = 0 then bagBase reading argument.1 argument.2.2
  else (List.range argument.2.2.length).flatMap fun index =>
    (entry argument.1.1 argument.1.2.1 (argument.2.1.headD 0) (argument.2.2.getD index 0)).flatMap fun head =>
      (results.getD index []).filterMap (mergeBindings head)

/-- Bag matching within a fuel, on the rows still to place and the columns still free. -/
def bagRun (reading : OccurrenceReading) : ℕ → BagContext × List ℕ × List ℕ → List Bindings
  | 0, argument => bagBase reading argument.1 argument.2.2
  | fuel + 1, argument => bagCombine reading fuel argument ((bagCalls fuel argument).map (bagRun reading fuel))

theorem zipIdx_flatMap {α β : Type} (fallback : α) (items : List α) (f : α × ℕ → List β) :
    items.zipIdx.flatMap f = (List.range items.length).flatMap fun index => f (items.getD index fallback, index) := by
  have same : items.zipIdx = (List.range items.length).map fun index => (items.getD index fallback, index) := by
    apply List.ext_getElem
    · simp
    · intro index inZip _
      simp [List.getElem_zipIdx, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simpa using inZip)]
  rw [same, List.flatMap_map]

/-- **Bag matching through a reading is the fuel recursion on the matrix**, when the matrix holds the matches of
every pattern element, at its child address, against every term element: the rows still to place are the elements
from position `index` on, and the rest is met at the address after the last element. -/
theorem matchBagReading_eq_bagRun (reading : OccurrenceReading) (path : List ℕ) (depth : ℕ)
    (elements terms : List Pattern) (values : List (List Bindings)) (rest : Option String) (kind : CollType)
    (stored : ∀ row column, row < elements.length → column < terms.length →
      entry values terms.length row column = matchPatternReading (· == ·) reading (path ++ [row]) depth
        (elements.getD row (.bvar 0)) (terms.getD column (.bvar 0))) :
    ∀ (index count : ℕ) (columns : List ℕ), index + count = elements.length →
      (∀ column ∈ columns, column < terms.length) →
      matchBagReading (· == ·) reading path depth index
          ((List.range' index count).map fun row => elements.getD row (.bvar 0)) rest kind
          (columns.map fun column => terms.getD column (.bvar 0)) =
        bagRun reading count ((values, terms.length, terms, rest, kind, path ++ [elements.length], depth),
          List.range' index count, columns)
  | index, 0, columns, total, _ => by
      rw [Nat.add_zero] at total
      subst total
      cases rest with
      | none => simp [matchBagReading, bagRun, bagBase]
      | some name => simp [matchBagReading, bagRun, bagBase]
  | index, count + 1, columns, total, inColumns => by
      rw [List.range'_succ, List.map_cons]
      simp only [matchBagReading]
      rw [zipIdx_flatMap (.bvar 0)]
      simp only [List.length_map, bagRun, bagCombine, bagCalls, List.length_cons, Nat.add_one_ne_zero, ite_false,
        List.tail_cons, List.headD_cons, mergeBindingsWith_beq]
      apply List.flatMap_congr
      intro position inRange
      have below : position < columns.length := List.mem_range.mp inRange
      have termAt : (columns.map fun column => terms.getD column (Pattern.bvar 0)).getD position (Pattern.bvar 0) =
          terms.getD columns[position] (Pattern.bvar 0) := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem below]
        rfl
      have columnAt : columns.getD position 0 = columns[position] := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem below]
        rfl
      have resultAt : ((List.map (bagRun reading count) (List.map (fun position =>
          ((values, terms.length, terms, rest, kind, path ++ [elements.length], depth), List.range' (index + 1) count,
            columns.eraseIdx position)) (List.range columns.length))).getD position []) =
          bagRun reading count ((values, terms.length, terms, rest, kind, path ++ [elements.length], depth),
            List.range' (index + 1) count, columns.eraseIdx position) := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_map, List.getElem?_range below]
        rfl
      rw [termAt, columnAt, resultAt,
        stored index columns[position] (by omega) (inColumns _ (List.getElem_mem below)),
        List.eraseIdx_map, matchBagReading_eq_bagRun reading path depth elements terms values rest kind stored
          (index + 1) count (columns.eraseIdx position) (by omega)
          (fun column member => inColumns column (List.mem_of_mem_eraseIdx member))]

theorem bagBase_computable {reading : OccurrenceReading}
    (hReading : CodeComputable fun input : String × List ℕ × ℕ × Pattern =>
      reading input.1 input.2.1 input.2.2.1 input.2.2.2) :
    CodeComputable fun argument : BagContext × List ℕ × List ℕ => bagBase reading argument.1 argument.2.2 := by
  have context : CodeComputable fun input : (BagContext × List ℕ × List ℕ) × String => input.1.1 := fst.comp fst
  have restName : CodeComputable fun argument : BagContext × List ℕ × List ℕ => argument.1.2.2.2.1 :=
    fst.comp (snd.comp (snd.comp (snd.comp fst)))
  have noneCase : CodeComputable fun argument : BagContext × List ℕ × List ℕ =>
      (if argument.2.2.length = 0 then [[]] else [] : List Bindings) :=
    (CodeComputable.ite (nat_eq (list_length (snd.comp snd)) (const 0)) (const [[]]) (const [])).of_eq
      fun argument => by by_cases empty : argument.2.2.length = 0 <;> simp [empty]
  have elements : CodeComputable fun input : (BagContext × List ℕ × List ℕ) × String =>
      input.1.2.2.map fun column => input.1.1.2.2.1.getD column (Pattern.bvar 0) :=
    list_map (snd.comp (snd.comp fst))
      (list_getD (Pattern.bvar 0) (fst.comp (snd.comp (snd.comp (context.comp fst)))) snd)
  have someCase : CodeComputable₂ fun (argument : BagContext × List ℕ × List ℕ) (name : String) =>
      readBinding reading name argument.1.2.2.2.2.2.1 argument.1.2.2.2.2.2.2
        (.collection argument.1.2.2.2.2.1
          (argument.2.2.map fun column => argument.1.2.2.1.getD column (Pattern.bvar 0)) none) :=
    (readBinding_computable hReading).comp (pair snd (pair
      (fst.comp (snd.comp (snd.comp (snd.comp (snd.comp (snd.comp context)))))) (pair
      (snd.comp (snd.comp (snd.comp (snd.comp (snd.comp (snd.comp context))))))
      (collection (fst.comp (snd.comp (snd.comp (snd.comp (snd.comp context))))) elements (const none)))))
  exact (optionString_casesOn restName noneCase someCase).of_eq fun _ => rfl

theorem eraseIdx_computable :
    CodeComputable fun input : List ℕ × ℕ => input.1.eraseIdx input.2 :=
  (list_append (list_take snd fst) (list_drop (nat_add snd (const 1)) fst)).of_eq fun _ =>
    (List.eraseIdx_eq_take_drop_succ ..).symm

theorem bagCalls_computable : CodeComputable₂ bagCalls := by
  have rows : CodeComputable fun input : ℕ × BagContext × List ℕ × List ℕ => input.2.2.1 := fst.comp (snd.comp snd)
  have columns : CodeComputable fun input : ℕ × BagContext × List ℕ × List ℕ => input.2.2.2 :=
    snd.comp (snd.comp snd)
  have image : CodeComputable₂ fun (input : ℕ × BagContext × List ℕ × List ℕ) (index : ℕ) =>
      (input.2.1, input.2.2.1.tail, input.2.2.2.eraseIdx index) :=
    pair (fst.comp (snd.comp fst)) (pair (list_tail (rows.comp fst))
      (eraseIdx_computable.comp (pair (columns.comp fst) snd)))
  refine (CodeComputable.ite (nat_eq (list_length rows) (const 0)) (const [])
    (list_map (list_range (list_length columns)) image)).of_eq fun input => ?_
  by_cases empty : input.2.2.1.length = 0 <;> simp [bagCalls, empty]

theorem bagCombine_computable {reading : OccurrenceReading}
    (hReading : CodeComputable fun input : String × List ℕ × ℕ × Pattern =>
      reading input.1 input.2.1 input.2.2.1 input.2.2.2) :
    CodeComputable fun input : ℕ × (BagContext × List ℕ × List ℕ) × List (List Bindings) =>
      bagCombine reading input.1 input.2.1 input.2.2 := by
  have argument : CodeComputable fun input : ℕ × (BagContext × List ℕ × List ℕ) × List (List Bindings) =>
      input.2.1 := fst.comp snd
  have rows := fst.comp (snd.comp argument)
  have columns := snd.comp (snd.comp argument)
  have values := fst.comp (fst.comp argument)
  have width := fst.comp (snd.comp (fst.comp argument))
  have results : CodeComputable fun input : ℕ × (BagContext × List ℕ × List ℕ) × List (List Bindings) =>
      input.2.2 := snd.comp snd
  have firstRow : CodeComputable fun input : ℕ × (BagContext × List ℕ × List ℕ) × List (List Bindings) =>
      input.2.1.2.1.headD 0 := (list_headI rows).of_eq fun input => by cases input.2.1.2.1 <;> rfl
  have cell : CodeComputable fun input : (ℕ × (BagContext × List ℕ × List ℕ) × List (List Bindings)) × ℕ =>
      entry input.1.2.1.1.1 input.1.2.1.1.2.1 (input.1.2.1.2.1.headD 0) (input.1.2.1.2.2.getD input.2 0) :=
    list_getD [] (values.comp fst)
      (nat_add (CodeComputable.nat_mul (firstRow.comp fst) (width.comp fst)) (list_getD 0 (columns.comp fst) snd))
  have branch : CodeComputable₂ fun (input : ℕ × (BagContext × List ℕ × List ℕ) × List (List Bindings))
      (index : ℕ) => (entry input.2.1.1.1 input.2.1.1.2.1 (input.2.1.2.1.headD 0) (input.2.1.2.2.getD index 0)).flatMap
        fun head => (input.2.2.getD index []).filterMap (mergeBindings head) :=
    list_flatMap cell (list_filterMap (list_getD [] (results.comp (fst.comp fst)) (snd.comp fst))
      (mergeBindings_computable.comp (pair (snd.comp fst) snd)))
  refine (CodeComputable.ite (nat_eq (list_length rows) (const 0))
    ((bagBase_computable hReading).comp argument) (list_flatMap (list_range (list_length columns)) branch)).of_eq
    fun input => ?_
  by_cases empty : input.2.1.2.1.length = 0 <;> simp [bagCombine, empty]

/-- **Bag matching within a fuel is computable on codes** when the reading is. -/
theorem bagRun_computable {reading : OccurrenceReading}
    (hReading : CodeComputable fun input : String × List ℕ × ℕ × Pattern =>
      reading input.1 input.2.1 input.2.2.1 input.2.2.2) :
    CodeComputable₂ (bagRun reading) :=
  fuel (base := fun argument => bagBase reading argument.1 argument.2.2) (calls := bagCalls)
    (combine := bagCombine reading) (fun _ => rfl) (fun _ _ => rfl) (bagBase_computable hReading) bagCalls_computable
    (bagCombine_computable hReading)


/-! ## The value of a match at a node -/

/-- A bound variable matches the same bound variable. -/
def bvarCombine (term : Pattern) (index : ℕ) : List Bindings :=
  @Pattern.casesOn (fun _ => List Bindings) term (fun other => if index == other then [[]] else [])
    (fun _ => []) (fun _ _ => []) (fun _ _ => []) (fun _ _ _ => []) (fun _ _ => []) (fun _ _ _ => [])

/-- An application matches an application with the same label and as many arguments. -/
def applyCombine' (term : Pattern) (label : String) (arguments : List Pattern) (values : List (List Bindings)) :
    List Bindings :=
  @Pattern.casesOn (fun _ => List Bindings) term (fun _ => []) (fun _ => [])
    (fun otherLabel otherArguments =>
      if label == otherLabel && arguments.length == otherArguments.length then
        argsCombine (diagonal values otherArguments.length arguments.length)
      else [])
    (fun _ _ => []) (fun _ _ _ => []) (fun _ _ => []) (fun _ _ _ => [])

/-- A binder matches a binder by its body. -/
def lambdaCombine (term : Pattern) (values : List (List Bindings)) : List Bindings :=
  @Pattern.casesOn (fun _ => List Bindings) term (fun _ => []) (fun _ => []) (fun _ _ => [])
    (fun _ _ => values.getD 0 []) (fun _ _ _ => []) (fun _ _ => []) (fun _ _ _ => [])

/-- A binder of several variables matches one of the same arity by its body. -/
def multiLambdaCombine (term : Pattern) (arity : ℕ) (values : List (List Bindings)) : List Bindings :=
  @Pattern.casesOn (fun _ => List Bindings) term (fun _ => []) (fun _ => []) (fun _ _ => []) (fun _ _ => [])
    (fun otherArity _ _ => if arity == otherArity then values.getD 0 [] else []) (fun _ _ => [])
    (fun _ _ _ => [])

/-- A substitution matches a substitution part by part. -/
def substCombine (term : Pattern) (values : List (List Bindings)) : List Bindings :=
  @Pattern.casesOn (fun _ => List Bindings) term (fun _ => []) (fun _ => []) (fun _ _ => []) (fun _ _ => [])
    (fun _ _ _ => [])
    (fun _ _ => (values.getD 0 []).flatMap fun first => (values.getD 3 []).filterMap (mergeBindings first))
    (fun _ _ _ => [])

/-- A vector matches its elements in order, and its rest name reads the closed vector of the elements left, at the
address after its elements. -/
def vecCombine (reading : OccurrenceReading) (path : List ℕ) (depth : ℕ) (elements terms : List Pattern)
    (rest : Option String) (values : List (List Bindings)) : List Bindings :=
  Option.casesOn (motive := fun _ => List Bindings) rest
    (if elements.length = terms.length then argsCombine (diagonal values terms.length elements.length) else [])
    fun name =>
      if elements.length ≤ terms.length then
        (argsCombine (diagonal values terms.length elements.length)).filterMap fun bindings =>
          (reading name (path ++ [elements.length]) depth (.collection .vec (terms.drop elements.length) none)).bind
            fun read => mergeBindings bindings [(name, read)]
      else []

/-- A collection matches a collection of the same kind: a vector in order, a bag or set in any order. -/
def collectionCombine (reading : OccurrenceReading) (path : List ℕ) (depth : ℕ) (term : Pattern) (kind : CollType)
    (elements : List Pattern) (rest : Option String) (values : List (List Bindings)) : List Bindings :=
  @Pattern.casesOn (fun _ => List Bindings) term (fun _ => []) (fun _ => []) (fun _ _ => []) (fun _ _ => [])
    (fun _ _ _ => []) (fun _ _ => [])
    (fun otherKind terms _ =>
      if kind == otherKind then
        if kind == .vec then vecCombine reading path depth elements terms rest values
        else bagRun reading elements.length
          ((values, terms.length, terms, rest, kind, path ++ [elements.length], depth), List.range elements.length,
            List.range terms.length)
      else [])

/-- The value of a match through a reading at a node, at a child address and under binders, from the matrix of the
matches of the parts. -/
def matchCombine (reading : OccurrenceReading) (parameter : List ℕ × ℕ × Pattern) (pattern : Pattern)
    (values : List (List Bindings)) : List Bindings :=
  @Pattern.casesOn (fun _ => List Bindings) pattern (fun index => bvarCombine parameter.2.2 index)
    (fun name => readBinding reading name parameter.1 parameter.2.1 parameter.2.2)
    (fun label arguments => applyCombine' parameter.2.2 label arguments values)
    (fun _ _ => lambdaCombine parameter.2.2 values) (fun arity _ _ => multiLambdaCombine parameter.2.2 arity values)
    (fun _ _ => substCombine parameter.2.2 values)
    (fun kind elements rest => collectionCombine reading parameter.1 parameter.2.1 parameter.2.2 kind elements rest
      values)

theorem map_getD_range {α : Type} (items : List α) (fallback : α) :
    (List.range items.length).map (fun index => items.getD index fallback) = items := by
  apply List.ext_getElem
  · simp
  · intro index inMap _
    simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simpa using inMap)]

/-- **Matching through a reading is its combination at the node** of the matches of the parts. -/
theorem match_node (reading : OccurrenceReading) (parameter : List ℕ × ℕ × Pattern) (pattern : Pattern) :
    matchPatternReading (· == ·) reading parameter.1 parameter.2.1 pattern parameter.2.2 =
      matchCombine reading parameter pattern ((matchCalls parameter pattern).map fun call =>
        matchPatternReading (· == ·) reading call.1.1 call.1.2.1 call.2 call.1.2.2) := by
  obtain ⟨path, depth, term⟩ := parameter
  have stored := entry_matchCalls reading (path, depth, term) pattern
  cases pattern with
  | fvar name => rfl
  | bvar index => cases term <;> rfl
  | apply label arguments =>
      cases term with
      | apply otherLabel otherArguments =>
          simp only [matchPatternReading, matchCombine, applyCombine']
          by_cases agree : (label == otherLabel && arguments.length == otherArguments.length) = true
          · rw [ite_eq_left agree, ite_eq_left agree]
            have same : arguments.length = otherArguments.length := by
              simp only [Bool.and_eq_true, beq_iff_eq] at agree; exact agree.2
            rw [matchArgsReading_eq, ite_eq_left same, diagonal_eq _ _ _ fun position inside => by
              have entryAt := stored position position inside (same ▸ inside)
              simp only [parts, partBinders, getD_map_const, Nat.add_zero] at entryAt
              exact entryAt]
            simp only [Nat.zero_add]
          · rw [ite_eq_right agree, ite_eq_right agree]
      | _ => rfl
  | lambda binder body => cases term <;> rfl
  | multiLambda arity binders body => cases term <;> rfl
  | subst body replacement => cases term <;> rfl
  | collection kind elements rest =>
      cases term with
      | collection otherKind terms otherRest =>
          have entryAt : ∀ row column, row < elements.length → column < terms.length →
              entry ((matchCalls (path, depth, .collection otherKind terms otherRest)
                  (.collection kind elements rest)).map fun call =>
                    matchPatternReading (· == ·) reading call.1.1 call.1.2.1 call.2 call.1.2.2) terms.length
                  row column =
                matchPatternReading (· == ·) reading (path ++ [row]) depth (elements.getD row (.bvar 0))
                  (terms.getD column (.bvar 0)) := fun row column inRow inColumn => by
            have entryAt := stored row column inRow inColumn
            simp only [parts, partBinders, getD_map_const, Nat.add_zero] at entryAt
            exact entryAt
          simp only [matchPatternReading, matchCombine, collectionCombine]
          by_cases sameKind : (kind == otherKind) = true
          · rw [ite_eq_left sameKind, ite_eq_left sameKind]
            by_cases isVec : (kind == CollType.vec) = true
            · rw [ite_eq_left isVec, ite_eq_left isVec]
              unfold vecCombine
              cases rest with
              | none =>
                  simp only []
                  rw [matchArgsReading_eq]
                  by_cases same : elements.length = terms.length
                  · rw [ite_eq_left same, ite_eq_left same, diagonal_eq _ _ _ fun position inside =>
                      entryAt position position inside (same ▸ inside)]
                    simp only [Nat.zero_add]
                  · rw [ite_eq_right same, ite_eq_right same]
              | some name =>
                  simp only [mergeBindingsWith_beq]
                  rw [matchArgsReading_eq]
                  by_cases fits : elements.length ≤ terms.length
                  · have same : elements.length = (terms.take elements.length).length := by
                      rw [List.length_take, Nat.min_eq_left fits]
                    rw [ite_eq_left same, ite_eq_left fits, diagonal_eq _ _ _ fun position inside =>
                      entryAt position position inside (by omega)]
                    congr 2
                    refine List.map_congr_left fun position member => ?_
                    rw [Nat.zero_add, getD_take _ _ (List.mem_range.mp member)]
                  · have differ : ¬ elements.length = (terms.take elements.length).length := by
                      rw [List.length_take]; omega
                    rw [ite_eq_right differ, ite_eq_right fits]
                    rfl
            · rw [ite_eq_right isVec, ite_eq_right isVec]
              have bags := matchBagReading_eq_bagRun reading path depth elements terms
                ((matchCalls (path, depth, .collection otherKind terms otherRest) (.collection kind elements rest)).map
                  fun call => matchPatternReading (· == ·) reading call.1.1 call.1.2.1 call.2 call.1.2.2) rest kind
                entryAt 0 elements.length (List.range terms.length) (Nat.zero_add _)
                (fun column member => List.mem_range.mp member)
              rw [← List.range_eq_range', map_getD_range, map_getD_range] at bags
              exact bags
          · rw [ite_eq_right sameKind, ite_eq_right sameKind]
      | _ => rfl


/-! ## The combinations are computable on codes -/

theorem natBEq : CodeComputable₂ fun left right : ℕ => left == right :=
  (nat_eq fst snd).of_eq fun _ => Bool.eq_iff_iff.mpr (by simp)

theorem collBEq : CodeComputable₂ fun left right : CollType => left == right :=
  (beq_of_injective collectionCode_injective).of_eq fun _ => rfl

theorem bvarCombine_computable : CodeComputable₂ bvarCombine :=
  (casesOn (pattern := fun input : Pattern × ℕ => input.1)
    (onBVar := fun input other => if input.2 == other then [[]] else ([] : List Bindings))
    (onFVar := fun _ _ => []) (onApply := fun _ _ _ => []) (onLambda := fun _ _ _ => [])
    (onMultiLambda := fun _ _ _ _ => []) (onSubst := fun _ _ _ => []) (onCollection := fun _ _ _ _ => []) fst
    (CodeComputable.ite (natBEq.comp (pair (snd.comp fst) snd)) (const [[]]) (const [])) (const []) (const [])
    (const []) (const []) (const []) (const [])).of_eq fun _ => rfl

theorem applyCombine'_computable :
    CodeComputable fun input : Pattern × String × List Pattern × List (List Bindings) =>
      applyCombine' input.1 input.2.1 input.2.2.1 input.2.2.2 := by
  have test : CodeComputable fun x : (Pattern × String × List Pattern × List (List Bindings)) × String × List Pattern =>
      x.1.2.1 == x.2.1 && x.1.2.2.1.length == x.2.2.length :=
    CodeComputable.and (stringBEq.comp (pair (fst.comp (snd.comp fst)) (fst.comp snd)))
      (natBEq.comp (pair (list_length (fst.comp (snd.comp (snd.comp fst)))) (list_length (snd.comp snd))))
  have value : CodeComputable fun x : (Pattern × String × List Pattern × List (List Bindings)) × String × List Pattern =>
      argsCombine (diagonal x.1.2.2.2 x.2.2.length x.1.2.2.1.length) :=
    argsCombine_computable.comp (diagonal_computable.comp (pair (snd.comp (snd.comp (snd.comp fst)))
      (pair (list_length (snd.comp snd)) (list_length (fst.comp (snd.comp (snd.comp fst)))))))
  exact (casesOn (pattern := fun input : Pattern × String × List Pattern × List (List Bindings) => input.1)
    (onBVar := fun _ _ => ([] : List Bindings)) (onFVar := fun _ _ => [])
    (onApply := fun input otherLabel otherArguments =>
      if input.2.1 == otherLabel && input.2.2.1.length == otherArguments.length then
        argsCombine (diagonal input.2.2.2 otherArguments.length input.2.2.1.length) else [])
    (onLambda := fun _ _ _ => []) (onMultiLambda := fun _ _ _ _ => []) (onSubst := fun _ _ _ => [])
    (onCollection := fun _ _ _ _ => []) fst (const []) (const []) (CodeComputable.ite test value (const []))
    (const []) (const []) (const []) (const [])).of_eq fun _ => rfl

theorem lambdaCombine_computable : CodeComputable₂ lambdaCombine :=
  (casesOn (pattern := fun input : Pattern × List (List Bindings) => input.1)
    (onBVar := fun _ _ => ([] : List Bindings)) (onFVar := fun _ _ => []) (onApply := fun _ _ _ => [])
    (onLambda := fun input _ _ => input.2.getD 0 []) (onMultiLambda := fun _ _ _ _ => [])
    (onSubst := fun _ _ _ => []) (onCollection := fun _ _ _ _ => []) fst (const []) (const []) (const [])
    (list_getD [] (snd.comp fst) (const 0)) (const []) (const []) (const [])).of_eq fun _ => rfl

theorem multiLambdaCombine_computable :
    CodeComputable fun input : Pattern × ℕ × List (List Bindings) => multiLambdaCombine input.1 input.2.1 input.2.2 :=
  (casesOn (pattern := fun input : Pattern × ℕ × List (List Bindings) => input.1)
    (onBVar := fun _ _ => ([] : List Bindings)) (onFVar := fun _ _ => []) (onApply := fun _ _ _ => [])
    (onLambda := fun _ _ _ => [])
    (onMultiLambda := fun input otherArity _ _ => if input.2.1 == otherArity then input.2.2.getD 0 [] else [])
    (onSubst := fun _ _ _ => []) (onCollection := fun _ _ _ _ => []) fst (const []) (const []) (const [])
    (const [])
    (CodeComputable.ite (natBEq.comp (pair (fst.comp (snd.comp fst)) (fst.comp snd)))
      (list_getD [] (snd.comp (snd.comp fst)) (const 0)) (const []))
    (const []) (const [])).of_eq fun _ => rfl

theorem substCombine_computable : CodeComputable₂ substCombine := by
  have value : CodeComputable fun x : (Pattern × List (List Bindings)) × Pattern × Pattern =>
      (x.1.2.getD 0 []).flatMap fun first => (x.1.2.getD 3 []).filterMap (mergeBindings first) :=
    list_flatMap (list_getD [] (snd.comp fst) (const 0))
      (list_filterMap (list_getD [] (snd.comp (fst.comp fst)) (const 3))
        (mergeBindings_computable.comp (pair (snd.comp fst) snd)))
  exact (casesOn (pattern := fun input : Pattern × List (List Bindings) => input.1)
    (onBVar := fun _ _ => ([] : List Bindings)) (onFVar := fun _ _ => []) (onApply := fun _ _ _ => [])
    (onLambda := fun _ _ _ => []) (onMultiLambda := fun _ _ _ _ => [])
    (onSubst := fun input _ _ => (input.2.getD 0 []).flatMap fun first =>
      (input.2.getD 3 []).filterMap (mergeBindings first))
    (onCollection := fun _ _ _ _ => []) fst (const []) (const []) (const []) (const []) (const []) value
    (const [])).of_eq fun _ => rfl

/-- What a vector match reads: the child address and binder depth of the vector, its pattern elements, the term
elements, the rest name and the matrix. -/
abbrev VecInput := List ℕ × ℕ × List Pattern × List Pattern × Option String × List (List Bindings)

theorem vecCombine_computable {reading : OccurrenceReading}
    (hReading : CodeComputable fun input : String × List ℕ × ℕ × Pattern =>
      reading input.1 input.2.1 input.2.2.1 input.2.2.2) :
    CodeComputable fun input : VecInput =>
      vecCombine reading input.1 input.2.1 input.2.2.1 input.2.2.2.1 input.2.2.2.2.1 input.2.2.2.2.2 := by
  have path : CodeComputable fun input : VecInput => input.1 := fst
  have depth : CodeComputable fun input : VecInput => input.2.1 := fst.comp snd
  have elements : CodeComputable fun input : VecInput => input.2.2.1 := fst.comp (snd.comp snd)
  have terms : CodeComputable fun input : VecInput => input.2.2.2.1 := fst.comp (snd.comp (snd.comp snd))
  have rest : CodeComputable fun input : VecInput => input.2.2.2.2.1 :=
    fst.comp (snd.comp (snd.comp (snd.comp snd)))
  have values : CodeComputable fun input : VecInput => input.2.2.2.2.2 :=
    snd.comp (snd.comp (snd.comp (snd.comp snd)))
  have combined : CodeComputable fun input : VecInput =>
      argsCombine (diagonal input.2.2.2.2.2 input.2.2.2.1.length input.2.2.1.length) :=
    argsCombine_computable.comp (diagonal_computable.comp (pair values (pair (list_length terms)
      (list_length elements))))
  have noneCase : CodeComputable fun input : VecInput =>
      (if input.2.2.1.length = input.2.2.2.1.length then
        argsCombine (diagonal input.2.2.2.2.2 input.2.2.2.1.length input.2.2.1.length) else [] : List Bindings) :=
    (CodeComputable.ite (nat_eq (list_length elements) (list_length terms)) combined (const [])).of_eq
      fun input => by by_cases same : input.2.2.1.length = input.2.2.2.1.length <;> simp [same]
  have restRead : CodeComputable fun x : VecInput × String =>
      reading x.2 (x.1.1 ++ [x.1.2.2.1.length]) x.1.2.1
        (Pattern.collection CollType.vec (x.1.2.2.2.1.drop x.1.2.2.1.length) none) :=
    hReading.comp (pair snd (pair (list_append (path.comp fst) (list_cons (list_length (elements.comp fst))
      (const []))) (pair (depth.comp fst) (collection (const CollType.vec)
        (list_drop (list_length (elements.comp fst)) (terms.comp fst)) (const none)))))
  have mergeRest : CodeComputable₂ fun (x : VecInput × String) (bindings : Bindings) =>
      (reading x.2 (x.1.1 ++ [x.1.2.2.1.length]) x.1.2.1
        (Pattern.collection CollType.vec (x.1.2.2.2.1.drop x.1.2.2.1.length) none)).bind fun read =>
          mergeBindings bindings [(x.2, read)] :=
    (option_casesOn (onNone := fun _ => (none : Option Bindings))
      (onSome := fun (y : (VecInput × String) × Bindings) read => mergeBindings y.2 [(y.1.2, read)])
      (restRead.comp fst) (const none)
      (mergeBindings_computable.comp (pair (snd.comp fst) (list_cons (pair (snd.comp (fst.comp fst)) snd)
        (const []))))).of_eq fun y => by
      beta_reduce
      cases reading y.1.2 (y.1.1.1 ++ [y.1.1.2.2.1.length]) y.1.1.2.1
        (Pattern.collection CollType.vec (y.1.1.2.2.2.1.drop y.1.1.2.2.1.length) none) <;> rfl
  have someCase : CodeComputable₂ fun (input : VecInput) (name : String) =>
      (if input.2.2.1.length ≤ input.2.2.2.1.length then
        (argsCombine (diagonal input.2.2.2.2.2 input.2.2.2.1.length input.2.2.1.length)).filterMap fun bindings =>
          (reading name (input.1 ++ [input.2.2.1.length]) input.2.1
            (.collection .vec (input.2.2.2.1.drop input.2.2.1.length) none)).bind fun read =>
              mergeBindings bindings [(name, read)]
      else [] : List Bindings) :=
    (CodeComputable.ite (CodeComputable.not (nat_lt (list_length (terms.comp fst)) (list_length (elements.comp fst))))
      (list_filterMap (combined.comp fst) mergeRest)
      (const [])).of_eq fun x => by
        by_cases fits : x.1.2.2.1.length ≤ x.1.2.2.2.1.length
        · simp [fits, Nat.not_lt.mpr fits]
        · simp [fits, Nat.lt_of_not_le fits]
  exact (optionString_casesOn rest noneCase someCase).of_eq fun _ => rfl

/-- What a collection match reads: the child address and binder depth of the collection, the term, and the kind,
elements, rest name and matrix of the pattern collection. -/
abbrev CollectionInput :=
  List ℕ × ℕ × Pattern × CollType × List Pattern × Option String × List (List Bindings)

theorem collectionCombine_computable {reading : OccurrenceReading}
    (hReading : CodeComputable fun input : String × List ℕ × ℕ × Pattern =>
      reading input.1 input.2.1 input.2.2.1 input.2.2.2) :
    CodeComputable fun input : CollectionInput =>
      collectionCombine reading input.1 input.2.1 input.2.2.1 input.2.2.2.1 input.2.2.2.2.1 input.2.2.2.2.2.1
        input.2.2.2.2.2.2 := by
  have path : CodeComputable fun x : CollectionInput × CollType × List Pattern × Option String => x.1.1 := fst.comp fst
  have depth : CodeComputable fun x : CollectionInput × CollType × List Pattern × Option String => x.1.2.1 :=
    fst.comp (snd.comp fst)
  have kind : CodeComputable fun x : CollectionInput × CollType × List Pattern × Option String => x.1.2.2.2.1 :=
    fst.comp (snd.comp (snd.comp (snd.comp fst)))
  have elements : CodeComputable fun x : CollectionInput × CollType × List Pattern × Option String =>
      x.1.2.2.2.2.1 := fst.comp (snd.comp (snd.comp (snd.comp (snd.comp fst))))
  have rest : CodeComputable fun x : CollectionInput × CollType × List Pattern × Option String =>
      x.1.2.2.2.2.2.1 := fst.comp (snd.comp (snd.comp (snd.comp (snd.comp (snd.comp fst)))))
  have values : CodeComputable fun x : CollectionInput × CollType × List Pattern × Option String =>
      x.1.2.2.2.2.2.2 := snd.comp (snd.comp (snd.comp (snd.comp (snd.comp (snd.comp fst)))))
  have terms : CodeComputable fun x : CollectionInput × CollType × List Pattern × Option String => x.2.2.1 :=
    fst.comp (snd.comp snd)
  have bags := (bagRun_computable hReading).comp (pair (list_length elements) (pair (pair values
    (pair (list_length terms) (pair terms (pair rest (pair kind (pair (list_append path
      (list_cons (list_length elements) (const []))) depth))))))
    (pair (list_range (list_length elements)) (list_range (list_length terms)))))
  have branch := CodeComputable.ite (collBEq.comp (pair kind (fst.comp snd)))
    (CodeComputable.ite (collBEq.comp (pair kind (const CollType.vec)))
      ((vecCombine_computable hReading).comp (pair path (pair depth (pair elements (pair terms (pair rest values))))))
      bags) (const [])
  exact (casesOn (pattern := fun input : CollectionInput => input.2.2.1)
    (onBVar := fun _ _ => ([] : List Bindings)) (onFVar := fun _ _ => []) (onApply := fun _ _ _ => [])
    (onLambda := fun _ _ _ => []) (onMultiLambda := fun _ _ _ _ => []) (onSubst := fun _ _ _ => [])
    (onCollection := fun input otherKind terms _ =>
      if input.2.2.2.1 == otherKind then
        if input.2.2.2.1 == .vec then
          vecCombine reading input.1 input.2.1 input.2.2.2.2.1 terms input.2.2.2.2.2.1 input.2.2.2.2.2.2
        else bagRun reading input.2.2.2.2.1.length
          ((input.2.2.2.2.2.2, terms.length, terms, input.2.2.2.2.2.1, input.2.2.2.1,
            input.1 ++ [input.2.2.2.2.1.length], input.2.1), List.range input.2.2.2.2.1.length, List.range terms.length)
      else [])
    (fst.comp (snd.comp snd)) (const []) (const []) (const []) (const []) (const []) (const []) branch).of_eq
    fun _ => rfl

theorem matchCombine_computable {reading : OccurrenceReading}
    (hReading : CodeComputable fun input : String × List ℕ × ℕ × Pattern =>
      reading input.1 input.2.1 input.2.2.1 input.2.2.2) :
    CodeComputable fun input : (List ℕ × ℕ × Pattern) × Pattern × List (List Bindings) =>
      matchCombine reading input.1 input.2.1 input.2.2 :=
  (casesOn (pattern := fun input : (List ℕ × ℕ × Pattern) × Pattern × List (List Bindings) => input.2.1)
    (onBVar := fun input index => bvarCombine input.1.2.2 index)
    (onFVar := fun input name => readBinding reading name input.1.1 input.1.2.1 input.1.2.2)
    (onApply := fun input label arguments => applyCombine' input.1.2.2 label arguments input.2.2)
    (onLambda := fun input _ _ => lambdaCombine input.1.2.2 input.2.2)
    (onMultiLambda := fun input arity _ _ => multiLambdaCombine input.1.2.2 arity input.2.2)
    (onSubst := fun input _ _ => substCombine input.1.2.2 input.2.2)
    (onCollection := fun input kind elements rest =>
      collectionCombine reading input.1.1 input.1.2.1 input.1.2.2 kind elements rest input.2.2)
    (fst.comp snd) (bvarCombine_computable.comp (pair (snd.comp (snd.comp (fst.comp fst))) snd))
    ((readBinding_computable hReading).comp (pair snd (pair (fst.comp (fst.comp fst))
      (pair (fst.comp (snd.comp (fst.comp fst))) (snd.comp (snd.comp (fst.comp fst)))))))
    (applyCombine'_computable.comp (pair (snd.comp (snd.comp (fst.comp fst))) (pair (fst.comp snd)
      (pair (snd.comp snd) (snd.comp (snd.comp fst))))))
    (lambdaCombine_computable.comp (pair (snd.comp (snd.comp (fst.comp fst))) (snd.comp (snd.comp fst))))
    (multiLambdaCombine_computable.comp (pair (snd.comp (snd.comp (fst.comp fst))) (pair (fst.comp snd)
      (snd.comp (snd.comp fst)))))
    (substCombine_computable.comp (pair (snd.comp (snd.comp (fst.comp fst))) (snd.comp (snd.comp fst))))
    ((collectionCombine_computable hReading).comp (pair (fst.comp (fst.comp fst)) (pair
      (fst.comp (snd.comp (fst.comp fst))) (pair (snd.comp (snd.comp (fst.comp fst))) (pair (fst.comp snd)
        (pair (fst.comp (snd.comp snd)) (pair (snd.comp (snd.comp snd)) (snd.comp (snd.comp fst)))))))))).of_eq
    fun _ => rfl

/-! ## Matching -/

/-- **Matching through a reading computable on codes is computable on codes**, as a function of the child address,
the binder depth, the pattern and the term. -/
theorem matchPatternReading_computable {reading : OccurrenceReading}
    (hReading : CodeComputable fun input : String × List ℕ × ℕ × Pattern =>
      reading input.1 input.2.1 input.2.2.1 input.2.2.2) :
    CodeComputable fun input : List ℕ × ℕ × Pattern × Pattern =>
      matchPatternReading (· == ·) reading input.1 input.2.1 input.2.2.1 input.2.2.2 :=
  (structural (value := fun parameter pattern =>
      matchPatternReading (· == ·) reading parameter.1 parameter.2.1 pattern parameter.2.2)
    (calls := matchCalls) (combine := matchCombine reading) (match_node reading) matchCalls_smaller
    matchCalls_computable (matchCombine_computable hReading)).comp
    (pair (pair fst (pair (fst.comp snd) (snd.comp (snd.comp snd)))) (fst.comp (snd.comp snd)))

/-- The identity reading is computable on codes. -/
theorem identityReading_computable :
    CodeComputable fun input : String × List ℕ × ℕ × Pattern =>
      identityReading input.1 input.2.1 input.2.2.1 input.2.2.2 :=
  option_some (snd.comp (snd.comp snd))

/-- **Matching a pattern against a term is computable on codes.** -/
theorem matchPattern_computable : CodeComputable₂ matchPattern :=
  ((matchPatternReading_computable identityReading_computable).comp
    (pair (const []) (pair (const 0) CodeComputable.id))).of_eq fun input =>
    matchPatternReading_identity [] 0 input.1 input.2

end Mettapedia.OSLF.MeTTaIL.EngineCoded

#print axioms Mettapedia.OSLF.MeTTaIL.EngineCoded.matchPatternReading_computable
#print axioms Mettapedia.OSLF.MeTTaIL.EngineCoded.matchPattern_computable
