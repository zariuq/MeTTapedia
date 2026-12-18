module

public import Mettapedia.OSLF.MeTTaIL.EngineCoded.Schematic.Uniform.Codes

/-!
# Matching through a reading with a parameter, on codes

Matching a pattern against a term through an occurrence reading is a structural recursion on the pattern whose
calls pair every part of the pattern with every part of the term (`EngineCoded.matchCalls`). Here the pattern is an
input, repeated values are compared by any equivalence computable on codes, and the reading takes a parameter: it
is computable on codes in the parameter, the name, the child address, the binder depth and the subterm met.

The combinations at a node (`matchCombineWith`) and bag matching within a fuel (`bagRunWith`) are computable on
codes, so matching is (`matchReading_computable`). The fixed reading with syntactic comparison
(`EngineCoded.matchPatternReading_computable`, proved there separately) and matching a fixed pattern are special
cases (`matchPatternReading_computable'`, `matchFixed_computable'`).
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.OSLF.MeTTaIL.EngineCoded.Schematic.Uniform

open Mettapedia.Computability
open Mettapedia.OSLF.MeTTaIL.Syntax
open Mettapedia.OSLF.MeTTaIL.Match
open Mettapedia.OSLF.MeTTaIL.PatternCode
open Mettapedia.OSLF.MeTTaIL.PatternCode.CodeComputable'
open Mettapedia.OSLF.MeTTaIL.EngineCoded (matchCalls matchCalls_computable matchCalls_smaller entry diagonal
  diagonal_computable diagonal_eq getD_map_const getD_take getD_flatMap_rows getD_eq_getElem_of_lt BagContext bagBase
  bagCalls bagCalls_computable zipIdx_flatMap bvarCombine bvarCombine_computable lambdaCombine lambdaCombine_computable
  multiLambdaCombine multiLambdaCombine_computable map_getD_range collBEq stringBEq optionString_casesOn)
open CodeComputable

variable {γ : Type} [Coded γ] {equivalent : Pattern → Pattern → Bool} {reading : γ → OccurrenceReading}

/-- A reading with a parameter, computable on codes in all its arguments. -/
def ReadingComputable' (reading : γ → OccurrenceReading) : Prop :=
  CodeComputable fun x : γ × String × List ℕ × ℕ × Pattern => reading x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2

/-! ## Argument lists -/

/-- Combine the matches of an argument list position by position, merging by an equivalence. -/
def argsCombineWith (equivalent : Pattern → Pattern → Bool) (results : List (List Bindings)) : List Bindings :=
  results.foldr (fun found rest => found.flatMap fun head => rest.filterMap (mergeBindingsWith equivalent head)) [[]]

theorem matchArgsReading_eqWith (equivalent : Pattern → Pattern → Bool) (r : OccurrenceReading) (path : List ℕ)
    (depth : ℕ) : ∀ (index : ℕ) (patterns terms : List Pattern),
      matchArgsReading equivalent r path depth index patterns terms =
        if patterns.length = terms.length then
          argsCombineWith equivalent ((List.range patterns.length).map fun position =>
            matchPatternReading equivalent r (path ++ [index + position]) depth
              (patterns.getD position (.bvar 0)) (terms.getD position (.bvar 0)))
        else []
  | _, [], [] => by simp [matchArgsReading, argsCombineWith]
  | _, [], _ :: _ => by simp [matchArgsReading]
  | _, _ :: _, [] => by simp [matchArgsReading]
  | index, pattern :: patterns, term :: terms => by
      simp only [matchArgsReading, matchArgsReading_eqWith equivalent r path depth (index + 1) patterns terms,
        List.length_cons, Nat.add_right_cancel_iff]
      by_cases same : patterns.length = terms.length
      · have shifted : ∀ position : ℕ, index + 1 + position = index + (position + 1) := fun _ => by omega
        simp only [same, ite_true, List.range_succ_eq_map, List.map_cons, List.map_map, Function.comp_def,
          argsCombineWith, List.foldr_cons, Nat.add_zero, List.getD_cons_zero, List.getD_cons_succ, shifted]
      · simp [same]

theorem argsCombineWith_computable (hEquivalent : CodeComputable₂ equivalent) :
    CodeComputable (argsCombineWith equivalent) :=
  list_foldr CodeComputable.id (const [[]])
    (list_flatMap (fst.comp snd)
      (list_filterMap (snd.comp (snd.comp fst)) ((mergeBindingsWith_computable hEquivalent).comp (pair (snd.comp fst) snd))))

/-! ## The matrix of calls with the parameter -/

/-- The calls of a node, carrying the parameter. -/
def callsWith (parameter : γ × (List ℕ × ℕ × Pattern)) (pattern : Pattern) :
    List ((γ × (List ℕ × ℕ × Pattern)) × Pattern) :=
  (matchCalls parameter.2 pattern).map fun call => ((parameter.1, call.1), call.2)

theorem callsWith_computable : CodeComputable₂ (callsWith (γ := γ)) :=
  list_map (image := fun (input : (γ × (List ℕ × ℕ × Pattern)) × Pattern)
      (call : (List ℕ × ℕ × Pattern) × Pattern) => ((input.1.1, call.1), call.2))
    (matchCalls_computable.comp (pair (snd.comp fst) snd)) (pair (pair (fst.comp (fst.comp fst)) (fst.comp snd))
      (snd.comp snd))

omit [Coded γ] in
theorem callsWith_smaller (parameter : γ × (List ℕ × ℕ × Pattern)) (pattern : Pattern) :
    ∀ call ∈ callsWith parameter pattern, patternCode call.2 < patternCode pattern := by
  intro call member
  obtain ⟨inner, inside, rfl⟩ := List.mem_map.mp member
  exact matchCalls_smaller parameter.2 pattern inner inside

theorem entry_general (f : (List ℕ × ℕ × Pattern) → Pattern → List Bindings) (parameter : List ℕ × ℕ × Pattern)
    (pattern : Pattern) (row column : ℕ) (inRow : row < (parts pattern).length)
    (inColumn : column < (parts parameter.2.2).length) :
    entry ((matchCalls parameter pattern).map fun call => f call.1 call.2) (parts parameter.2.2).length row column =
      f (parameter.1 ++ [row], parameter.2.1 + (partBinders pattern).getD row 0,
        (parts parameter.2.2).getD column (.bvar 0)) ((parts pattern).getD row (.bvar 0)) := by
  unfold entry matchCalls
  rw [List.map_flatMap]
  simp only [List.map_map, Function.comp_def]
  refine (getD_flatMap_rows (fun row subterm => f (parameter.1 ++ [row],
      parameter.2.1 + (partBinders pattern).getD row 0, subterm) ((parts pattern).getD row (.bvar 0)))
    (List.range (parts pattern).length) (parts parameter.2.2) row column (by simpa using inRow) inColumn).trans ?_
  rw [List.getElem_range, getD_eq_getElem_of_lt _ _ inColumn]

/-! ## Bags and sets -/

/-- The end of a bag match, reading the rest through the reading at the parameter. -/
def bagBaseWith (reading : γ → OccurrenceReading) (context : γ × BagContext) (columns : List ℕ) : List Bindings :=
  bagBase (reading context.1) context.2 columns

/-- The calls of a bag match, carrying the parameter. -/
def bagCallsWith (fuel : ℕ) (argument : (γ × BagContext) × List ℕ × List ℕ) :
    List ((γ × BagContext) × List ℕ × List ℕ) :=
  (bagCalls fuel (argument.1.2, argument.2)).map fun call => ((argument.1.1, call.1), call.2)

/-- The combination of a bag match from the matches of the remaining rows, merging by an equivalence. -/
def bagCombineWith (equivalent : Pattern → Pattern → Bool) (reading : γ → OccurrenceReading) (_fuel : ℕ)
    (argument : (γ × BagContext) × List ℕ × List ℕ) (results : List (List Bindings)) : List Bindings :=
  if argument.2.1.length = 0 then bagBaseWith reading argument.1 argument.2.2
  else (List.range argument.2.2.length).flatMap fun index =>
    (entry argument.1.2.1 argument.1.2.2.1 (argument.2.1.headD 0) (argument.2.2.getD index 0)).flatMap fun head =>
      (results.getD index []).filterMap (mergeBindingsWith equivalent head)

/-- Bag matching within a fuel, with the parameter. -/
def bagRunWith (equivalent : Pattern → Pattern → Bool) (reading : γ → OccurrenceReading) :
    ℕ → (γ × BagContext) × List ℕ × List ℕ → List Bindings
  | 0, argument => bagBaseWith reading argument.1 argument.2.2
  | fuel + 1, argument => bagCombineWith equivalent reading fuel argument
      ((bagCallsWith fuel argument).map (bagRunWith equivalent reading fuel))

omit [Coded γ] in
theorem matchBagReading_eq_bagRunWith (g : γ) (path : List ℕ) (depth : ℕ) (elements terms : List Pattern)
    (values : List (List Bindings)) (rest : Option String) (kind : CollType)
    (stored : ∀ row column, row < elements.length → column < terms.length →
      entry values terms.length row column = matchPatternReading equivalent (reading g) (path ++ [row]) depth
        (elements.getD row (.bvar 0)) (terms.getD column (.bvar 0))) :
    ∀ (index count : ℕ) (columns : List ℕ), index + count = elements.length →
      (∀ column ∈ columns, column < terms.length) →
      matchBagReading equivalent (reading g) path depth index
          ((List.range' index count).map fun row => elements.getD row (.bvar 0)) rest kind
          (columns.map fun column => terms.getD column (.bvar 0)) =
        bagRunWith equivalent reading count ((g, values, terms.length, terms, rest, kind, path ++ [elements.length],
          depth), List.range' index count, columns)
  | index, 0, columns, total, _ => by
      rw [Nat.add_zero] at total
      subst total
      cases rest with
      | none => simp [matchBagReading, bagRunWith, bagBaseWith, bagBase]
      | some name => simp [matchBagReading, bagRunWith, bagBaseWith, bagBase]
  | index, count + 1, columns, total, inColumns => by
      rw [List.range'_succ, List.map_cons]
      simp only [matchBagReading]
      rw [zipIdx_flatMap (.bvar 0)]
      simp only [List.length_map, bagRunWith, bagCombineWith, bagCallsWith, bagCalls, List.length_cons,
        Nat.add_one_ne_zero, ite_false, List.tail_cons, List.headD_cons, List.map_map, Function.comp_def]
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
      have resultAt : ((List.map (fun position => bagRunWith equivalent reading count
          ((g, values, terms.length, terms, rest, kind, path ++ [elements.length], depth),
            List.range' (index + 1) count, columns.eraseIdx position)) (List.range columns.length)).getD position []) =
          bagRunWith equivalent reading count ((g, values, terms.length, terms, rest, kind,
            path ++ [elements.length], depth), List.range' (index + 1) count, columns.eraseIdx position) := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range below]
        rfl
      rw [termAt, columnAt, resultAt,
        stored index columns[position] (by omega) (inColumns _ (List.getElem_mem below)),
        List.eraseIdx_map, matchBagReading_eq_bagRunWith g path depth elements terms values rest kind stored
          (index + 1) count (columns.eraseIdx position) (by omega)
          (fun column member => inColumns column (List.mem_of_mem_eraseIdx member))]

theorem readBindingWith_computable (hReading : ReadingComputable' reading) :
    CodeComputable fun x : γ × String × List ℕ × ℕ × Pattern =>
      readBinding (reading x.1) x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2 :=
  (option_casesOn (onNone := fun _ => ([] : List Bindings)) (onSome := fun x read => [[(x.2.1, read)]])
    hReading (const []) (list_cons (list_cons (pair (fst.comp (snd.comp fst)) snd) (const [])) (const []))).of_eq
    fun x => by
    unfold readBinding
    cases reading x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2 <;> rfl

theorem bagBaseWith_computable (hReading : ReadingComputable' reading) :
    CodeComputable fun argument : (γ × BagContext) × List ℕ × List ℕ =>
      bagBaseWith reading argument.1 argument.2.2 := by
  have context : CodeComputable fun input : ((γ × BagContext) × List ℕ × List ℕ) × String => input.1.1.2 :=
    snd.comp (fst.comp fst)
  have restName : CodeComputable fun argument : (γ × BagContext) × List ℕ × List ℕ => argument.1.2.2.2.2.1 :=
    fst.comp (snd.comp (snd.comp (snd.comp (snd.comp fst))))
  have noneCase : CodeComputable fun argument : (γ × BagContext) × List ℕ × List ℕ =>
      (if argument.2.2.length = 0 then [[]] else [] : List Bindings) :=
    (CodeComputable.ite (nat_eq (list_length (snd.comp snd)) (const 0)) (const [[]]) (const [])).of_eq
      fun argument => by by_cases empty : argument.2.2.length = 0 <;> simp [empty]
  have elements : CodeComputable fun input : ((γ × BagContext) × List ℕ × List ℕ) × String =>
      input.1.2.2.map fun column => input.1.1.2.2.2.1.getD column (Pattern.bvar 0) :=
    list_map (snd.comp (snd.comp fst))
      (list_getD (Pattern.bvar 0) (fst.comp (snd.comp (snd.comp (context.comp fst)))) snd)
  have someCase : CodeComputable₂ fun (argument : (γ × BagContext) × List ℕ × List ℕ) (name : String) =>
      readBinding (reading argument.1.1) name argument.1.2.2.2.2.2.2.1 argument.1.2.2.2.2.2.2.2
        (.collection argument.1.2.2.2.2.2.1
          (argument.2.2.map fun column => argument.1.2.2.2.1.getD column (Pattern.bvar 0)) none) :=
    (readBindingWith_computable hReading).comp (pair (fst.comp (fst.comp fst)) (pair snd (pair
      (fst.comp (snd.comp (snd.comp (snd.comp (snd.comp (snd.comp context)))))) (pair
      (snd.comp (snd.comp (snd.comp (snd.comp (snd.comp (snd.comp context))))))
      (collection (fst.comp (snd.comp (snd.comp (snd.comp (snd.comp context))))) elements (const none))))))
  exact (optionString_casesOn restName noneCase someCase).of_eq fun _ => rfl

theorem bagCallsWith_computable : CodeComputable₂ (bagCallsWith (γ := γ)) :=
  list_map (image := fun (input : ℕ × (γ × BagContext) × List ℕ × List ℕ) (call : BagContext × List ℕ × List ℕ) =>
      ((input.2.1.1, call.1), call.2))
    (bagCalls_computable.comp (pair fst (pair (snd.comp (fst.comp snd)) (snd.comp snd))))
    (pair (pair (fst.comp (fst.comp (snd.comp fst))) (fst.comp snd)) (snd.comp snd))

theorem bagCombineWith_computable (hEquivalent : CodeComputable₂ equivalent) (hReading : ReadingComputable' reading) :
    CodeComputable fun input : ℕ × ((γ × BagContext) × List ℕ × List ℕ) × List (List Bindings) =>
      bagCombineWith equivalent reading input.1 input.2.1 input.2.2 := by
  have argument : CodeComputable fun input : ℕ × ((γ × BagContext) × List ℕ × List ℕ) × List (List Bindings) =>
      input.2.1 := fst.comp snd
  have rows := fst.comp (snd.comp argument)
  have columns := snd.comp (snd.comp argument)
  have values := fst.comp (snd.comp (fst.comp argument))
  have width := fst.comp (snd.comp (snd.comp (fst.comp argument)))
  have results : CodeComputable fun input : ℕ × ((γ × BagContext) × List ℕ × List ℕ) × List (List Bindings) =>
      input.2.2 := snd.comp snd
  have firstRow : CodeComputable fun input : ℕ × ((γ × BagContext) × List ℕ × List ℕ) × List (List Bindings) =>
      input.2.1.2.1.headD 0 := (list_headI rows).of_eq fun input => by cases input.2.1.2.1 <;> rfl
  have cell : CodeComputable fun input : (ℕ × ((γ × BagContext) × List ℕ × List ℕ) × List (List Bindings)) × ℕ =>
      entry input.1.2.1.1.2.1 input.1.2.1.1.2.2.1 (input.1.2.1.2.1.headD 0) (input.1.2.1.2.2.getD input.2 0) :=
    list_getD [] (values.comp fst)
      (nat_add (CodeComputable.nat_mul (firstRow.comp fst) (width.comp fst)) (list_getD 0 (columns.comp fst) snd))
  have branch : CodeComputable₂ fun (input : ℕ × ((γ × BagContext) × List ℕ × List ℕ) × List (List Bindings))
      (index : ℕ) => (entry input.2.1.1.2.1 input.2.1.1.2.2.1 (input.2.1.2.1.headD 0)
        (input.2.1.2.2.getD index 0)).flatMap fun head =>
          (input.2.2.getD index []).filterMap (mergeBindingsWith equivalent head) :=
    list_flatMap cell (list_filterMap (list_getD [] (results.comp (fst.comp fst)) (snd.comp fst))
      ((mergeBindingsWith_computable hEquivalent).comp (pair (snd.comp fst) snd)))
  refine (CodeComputable.ite (nat_eq (list_length rows) (const 0))
    ((bagBaseWith_computable hReading).comp argument) (list_flatMap (list_range (list_length columns)) branch)).of_eq
    fun input => ?_
  by_cases empty : input.2.1.2.1.length = 0 <;> simp [bagCombineWith, empty]

theorem bagRunWith_computable (hEquivalent : CodeComputable₂ equivalent) (hReading : ReadingComputable' reading) :
    CodeComputable₂ (bagRunWith equivalent reading) :=
  fuel (base := fun argument => bagBaseWith reading argument.1 argument.2.2) (calls := bagCallsWith)
    (combine := bagCombineWith equivalent reading) (fun _ => rfl) (fun _ _ => rfl)
    (bagBaseWith_computable hReading) bagCallsWith_computable (bagCombineWith_computable hEquivalent hReading)

/-! ## The value of a match at a node -/

/-- An application matches an application with the same label and as many arguments. -/
def applyCombineWith (equivalent : Pattern → Pattern → Bool) (term : Pattern) (label : String)
    (arguments : List Pattern) (values : List (List Bindings)) : List Bindings :=
  @Pattern.casesOn (fun _ => List Bindings) term (fun _ => []) (fun _ => [])
    (fun otherLabel otherArguments =>
      if label == otherLabel && arguments.length == otherArguments.length then
        argsCombineWith equivalent (diagonal values otherArguments.length arguments.length)
      else [])
    (fun _ _ => []) (fun _ _ _ => []) (fun _ _ => []) (fun _ _ _ => [])

/-- A substitution matches a substitution part by part. -/
def substCombineWith (equivalent : Pattern → Pattern → Bool) (term : Pattern) (values : List (List Bindings)) :
    List Bindings :=
  @Pattern.casesOn (fun _ => List Bindings) term (fun _ => []) (fun _ => []) (fun _ _ => []) (fun _ _ => [])
    (fun _ _ _ => [])
    (fun _ _ => (values.getD 0 []).flatMap fun first => (values.getD 3 []).filterMap (mergeBindingsWith equivalent first))
    (fun _ _ _ => [])

/-- A vector matches its elements in order; its rest reads the closed vector of the elements left. -/
def vecCombineWith (equivalent : Pattern → Pattern → Bool) (r : OccurrenceReading) (path : List ℕ) (depth : ℕ)
    (elements terms : List Pattern) (rest : Option String) (values : List (List Bindings)) : List Bindings :=
  Option.casesOn (motive := fun _ => List Bindings) rest
    (if elements.length = terms.length then argsCombineWith equivalent (diagonal values terms.length elements.length)
      else [])
    fun name =>
      if elements.length ≤ terms.length then
        (argsCombineWith equivalent (diagonal values terms.length elements.length)).filterMap fun bindings =>
          (r name (path ++ [elements.length]) depth (.collection .vec (terms.drop elements.length) none)).bind
            fun read => mergeBindingsWith equivalent bindings [(name, read)]
      else []

/-- A collection matches a collection of the same kind: a vector in order, a bag or set in any order. -/
def collectionCombineWith (equivalent : Pattern → Pattern → Bool) (reading : γ → OccurrenceReading) (g : γ)
    (path : List ℕ) (depth : ℕ) (term : Pattern) (kind : CollType) (elements : List Pattern) (rest : Option String)
    (values : List (List Bindings)) : List Bindings :=
  @Pattern.casesOn (fun _ => List Bindings) term (fun _ => []) (fun _ => []) (fun _ _ => []) (fun _ _ => [])
    (fun _ _ _ => []) (fun _ _ => [])
    (fun otherKind terms _ =>
      if kind == otherKind then
        if kind == .vec then vecCombineWith equivalent (reading g) path depth elements terms rest values
        else bagRunWith equivalent reading elements.length
          ((g, values, terms.length, terms, rest, kind, path ++ [elements.length], depth), List.range elements.length,
            List.range terms.length)
      else [])

/-- The value of a match at a node from the matrix of the matches of the parts. -/
def matchCombineWith (equivalent : Pattern → Pattern → Bool) (reading : γ → OccurrenceReading)
    (parameter : γ × (List ℕ × ℕ × Pattern)) (pattern : Pattern) (values : List (List Bindings)) : List Bindings :=
  @Pattern.casesOn (fun _ => List Bindings) pattern (fun index => bvarCombine parameter.2.2.2 index)
    (fun name => readBinding (reading parameter.1) name parameter.2.1 parameter.2.2.1 parameter.2.2.2)
    (fun label arguments => applyCombineWith equivalent parameter.2.2.2 label arguments values)
    (fun _ _ => lambdaCombine parameter.2.2.2 values)
    (fun arity _ _ => multiLambdaCombine parameter.2.2.2 arity values)
    (fun _ _ => substCombineWith equivalent parameter.2.2.2 values)
    (fun kind elements rest => collectionCombineWith equivalent reading parameter.1 parameter.2.1 parameter.2.2.1
      parameter.2.2.2 kind elements rest values)

omit [Coded γ] in
/-- **Matching is its combination at the node** of the matches of the parts. -/
theorem match_nodeWith (parameter : γ × (List ℕ × ℕ × Pattern)) (pattern : Pattern) :
    matchPatternReading equivalent (reading parameter.1) parameter.2.1 parameter.2.2.1 pattern parameter.2.2.2 =
      matchCombineWith equivalent reading parameter pattern ((callsWith parameter pattern).map fun call =>
        matchPatternReading equivalent (reading call.1.1) call.1.2.1 call.1.2.2.1 call.2 call.1.2.2.2) := by
  obtain ⟨g, path, depth, term⟩ := parameter
  have unfoldCalls : ((callsWith (g, path, depth, term) pattern).map fun call =>
      matchPatternReading equivalent (reading call.1.1) call.1.2.1 call.1.2.2.1 call.2 call.1.2.2.2) =
      (matchCalls (path, depth, term) pattern).map fun call =>
        matchPatternReading equivalent (reading g) call.1.1 call.1.2.1 call.2 call.1.2.2 := by
    simp only [callsWith, List.map_map, Function.comp_def]
  rw [unfoldCalls]
  have stored := entry_general (fun call part => matchPatternReading equivalent (reading g) call.1 call.2.1 part
    call.2.2) (path, depth, term) pattern
  cases pattern with
  | fvar name => rfl
  | bvar index => cases term <;> rfl
  | apply label arguments =>
      cases term with
      | apply otherLabel otherArguments =>
          simp only [matchPatternReading, matchCombineWith, applyCombineWith]
          by_cases agree : (label == otherLabel && arguments.length == otherArguments.length) = true
          · rw [ite_eq_left agree, ite_eq_left agree]
            have same : arguments.length = otherArguments.length := by
              simp only [Bool.and_eq_true, beq_iff_eq] at agree; exact agree.2
            rw [matchArgsReading_eqWith, ite_eq_left same, diagonal_eq _ _ _ fun position inside => by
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
                    matchPatternReading equivalent (reading g) call.1.1 call.1.2.1 call.2 call.1.2.2) terms.length
                  row column =
                matchPatternReading equivalent (reading g) (path ++ [row]) depth (elements.getD row (.bvar 0))
                  (terms.getD column (.bvar 0)) := fun row column inRow inColumn => by
            have entryAt := stored row column inRow inColumn
            simp only [parts, partBinders, getD_map_const, Nat.add_zero] at entryAt
            exact entryAt
          simp only [matchPatternReading, matchCombineWith, collectionCombineWith]
          by_cases sameKind : (kind == otherKind) = true
          · rw [ite_eq_left sameKind, ite_eq_left sameKind]
            by_cases isVec : (kind == CollType.vec) = true
            · rw [ite_eq_left isVec, ite_eq_left isVec]
              unfold vecCombineWith
              cases rest with
              | none =>
                  simp only []
                  rw [matchArgsReading_eqWith]
                  by_cases same : elements.length = terms.length
                  · rw [ite_eq_left same, ite_eq_left same, diagonal_eq _ _ _ fun position inside =>
                      entryAt position position inside (same ▸ inside)]
                    simp only [Nat.zero_add]
                  · rw [ite_eq_right same, ite_eq_right same]
              | some name =>
                  simp only []
                  rw [matchArgsReading_eqWith]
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
              have bags := matchBagReading_eq_bagRunWith (equivalent := equivalent) (reading := reading) g path depth
                elements terms ((matchCalls (path, depth, .collection otherKind terms otherRest)
                  (.collection kind elements rest)).map fun call =>
                    matchPatternReading equivalent (reading g) call.1.1 call.1.2.1 call.2 call.1.2.2) rest kind
                entryAt 0 elements.length (List.range terms.length) (Nat.zero_add _)
                (fun column member => List.mem_range.mp member)
              rw [← List.range_eq_range', map_getD_range, map_getD_range] at bags
              exact bags
          · rw [ite_eq_right sameKind, ite_eq_right sameKind]
      | _ => rfl

/-! ## The combinations are computable on codes -/

theorem applyCombineWith_computable (hEquivalent : CodeComputable₂ equivalent) :
    CodeComputable fun input : Pattern × String × List Pattern × List (List Bindings) =>
      applyCombineWith equivalent input.1 input.2.1 input.2.2.1 input.2.2.2 := by
  have test : CodeComputable fun x : (Pattern × String × List Pattern × List (List Bindings)) × String × List Pattern =>
      x.1.2.1 == x.2.1 && x.1.2.2.1.length == x.2.2.length :=
    CodeComputable.and (stringBEq.comp (pair (fst.comp (snd.comp fst)) (fst.comp snd)))
      (EngineCoded.natBEq.comp (pair (list_length (fst.comp (snd.comp (snd.comp fst)))) (list_length (snd.comp snd))))
  have value : CodeComputable fun x : (Pattern × String × List Pattern × List (List Bindings)) × String × List Pattern =>
      argsCombineWith equivalent (diagonal x.1.2.2.2 x.2.2.length x.1.2.2.1.length) :=
    (argsCombineWith_computable hEquivalent).comp (diagonal_computable.comp (pair (snd.comp (snd.comp (snd.comp fst)))
      (pair (list_length (snd.comp snd)) (list_length (fst.comp (snd.comp (snd.comp fst)))))))
  exact (casesOn (pattern := fun input : Pattern × String × List Pattern × List (List Bindings) => input.1)
    (onBVar := fun _ _ => ([] : List Bindings)) (onFVar := fun _ _ => [])
    (onApply := fun input otherLabel otherArguments =>
      if input.2.1 == otherLabel && input.2.2.1.length == otherArguments.length then
        argsCombineWith equivalent (diagonal input.2.2.2 otherArguments.length input.2.2.1.length) else [])
    (onLambda := fun _ _ _ => []) (onMultiLambda := fun _ _ _ _ => []) (onSubst := fun _ _ _ => [])
    (onCollection := fun _ _ _ _ => []) fst (const []) (const []) (CodeComputable.ite test value (const []))
    (const []) (const []) (const []) (const [])).of_eq fun _ => rfl

theorem substCombineWith_computable (hEquivalent : CodeComputable₂ equivalent) :
    CodeComputable₂ (substCombineWith equivalent) := by
  have value : CodeComputable fun x : (Pattern × List (List Bindings)) × Pattern × Pattern =>
      (x.1.2.getD 0 []).flatMap fun first => (x.1.2.getD 3 []).filterMap (mergeBindingsWith equivalent first) :=
    list_flatMap (list_getD [] (snd.comp fst) (const 0))
      (list_filterMap (list_getD [] (snd.comp (fst.comp fst)) (const 3))
        ((mergeBindingsWith_computable hEquivalent).comp (pair (snd.comp fst) snd)))
  exact (casesOn (pattern := fun input : Pattern × List (List Bindings) => input.1)
    (onBVar := fun _ _ => ([] : List Bindings)) (onFVar := fun _ _ => []) (onApply := fun _ _ _ => [])
    (onLambda := fun _ _ _ => []) (onMultiLambda := fun _ _ _ _ => [])
    (onSubst := fun input _ _ => (input.2.getD 0 []).flatMap fun first =>
      (input.2.getD 3 []).filterMap (mergeBindingsWith equivalent first))
    (onCollection := fun _ _ _ _ => []) fst (const []) (const []) (const []) (const []) (const []) value
    (const [])).of_eq fun _ => rfl

/-- What a vector match reads, with the parameter. -/
abbrev VecInputWith (γ : Type) := γ × List ℕ × ℕ × List Pattern × List Pattern × Option String × List (List Bindings)

theorem vecCombineWith_computable (hEquivalent : CodeComputable₂ equivalent) (hReading : ReadingComputable' reading) :
    CodeComputable fun input : VecInputWith γ =>
      vecCombineWith equivalent (reading input.1) input.2.1 input.2.2.1 input.2.2.2.1 input.2.2.2.2.1
        input.2.2.2.2.2.1 input.2.2.2.2.2.2 := by
  have g : CodeComputable fun input : VecInputWith γ => input.1 := fst
  have path : CodeComputable fun input : VecInputWith γ => input.2.1 := fst.comp snd
  have depth : CodeComputable fun input : VecInputWith γ => input.2.2.1 := fst.comp (snd.comp snd)
  have elements : CodeComputable fun input : VecInputWith γ => input.2.2.2.1 := fst.comp (snd.comp (snd.comp snd))
  have terms : CodeComputable fun input : VecInputWith γ => input.2.2.2.2.1 :=
    fst.comp (snd.comp (snd.comp (snd.comp snd)))
  have rest : CodeComputable fun input : VecInputWith γ => input.2.2.2.2.2.1 :=
    fst.comp (snd.comp (snd.comp (snd.comp (snd.comp snd))))
  have values : CodeComputable fun input : VecInputWith γ => input.2.2.2.2.2.2 :=
    snd.comp (snd.comp (snd.comp (snd.comp (snd.comp snd))))
  have combined : CodeComputable fun input : VecInputWith γ =>
      argsCombineWith equivalent (diagonal input.2.2.2.2.2.2 input.2.2.2.2.1.length input.2.2.2.1.length) :=
    (argsCombineWith_computable hEquivalent).comp (diagonal_computable.comp (pair values (pair (list_length terms)
      (list_length elements))))
  have noneCase : CodeComputable fun input : VecInputWith γ =>
      (if input.2.2.2.1.length = input.2.2.2.2.1.length then
        argsCombineWith equivalent (diagonal input.2.2.2.2.2.2 input.2.2.2.2.1.length input.2.2.2.1.length)
        else [] : List Bindings) :=
    (CodeComputable.ite (nat_eq (list_length elements) (list_length terms)) combined (const [])).of_eq
      fun input => by by_cases same : input.2.2.2.1.length = input.2.2.2.2.1.length <;> simp [same]
  have restRead : CodeComputable fun x : VecInputWith γ × String =>
      reading x.1.1 x.2 (x.1.2.1 ++ [x.1.2.2.2.1.length]) x.1.2.2.1
        (Pattern.collection CollType.vec (x.1.2.2.2.2.1.drop x.1.2.2.2.1.length) none) :=
    hReading.comp (pair (g.comp fst) (pair snd (pair (list_append (path.comp fst)
      (list_cons (list_length (elements.comp fst)) (const []))) (pair (depth.comp fst) (collection (const CollType.vec)
        (list_drop (list_length (elements.comp fst)) (terms.comp fst)) (const none))))))
  have mergeRest : CodeComputable₂ fun (x : VecInputWith γ × String) (bindings : Bindings) =>
      (reading x.1.1 x.2 (x.1.2.1 ++ [x.1.2.2.2.1.length]) x.1.2.2.1
        (Pattern.collection CollType.vec (x.1.2.2.2.2.1.drop x.1.2.2.2.1.length) none)).bind fun read =>
          mergeBindingsWith equivalent bindings [(x.2, read)] :=
    (option_casesOn (onNone := fun _ => (none : Option Bindings))
      (onSome := fun (y : (VecInputWith γ × String) × Bindings) read =>
        mergeBindingsWith equivalent y.2 [(y.1.2, read)])
      (restRead.comp fst) (const none)
      ((mergeBindingsWith_computable hEquivalent).comp (pair (snd.comp fst) (list_cons
        (pair (snd.comp (fst.comp fst)) snd) (const []))))).of_eq fun y => by
      beta_reduce
      cases reading y.1.1.1 y.1.2 (y.1.1.2.1 ++ [y.1.1.2.2.2.1.length]) y.1.1.2.2.1
        (Pattern.collection CollType.vec (y.1.1.2.2.2.2.1.drop y.1.1.2.2.2.1.length) none) <;> rfl
  have someCase : CodeComputable₂ fun (input : VecInputWith γ) (name : String) =>
      (if input.2.2.2.1.length ≤ input.2.2.2.2.1.length then
        (argsCombineWith equivalent (diagonal input.2.2.2.2.2.2 input.2.2.2.2.1.length input.2.2.2.1.length)).filterMap
          fun bindings => (reading input.1 name (input.2.1 ++ [input.2.2.2.1.length]) input.2.2.1
            (.collection .vec (input.2.2.2.2.1.drop input.2.2.2.1.length) none)).bind fun read =>
              mergeBindingsWith equivalent bindings [(name, read)]
      else [] : List Bindings) :=
    (CodeComputable.ite (CodeComputable.not (nat_lt (list_length (terms.comp fst)) (list_length (elements.comp fst))))
      (list_filterMap (combined.comp fst) mergeRest)
      (const [])).of_eq fun x => by
        by_cases fits : x.1.2.2.2.1.length ≤ x.1.2.2.2.2.1.length
        · simp [fits, Nat.not_lt.mpr fits]
        · simp [fits, Nat.lt_of_not_le fits]
  exact (optionString_casesOn rest noneCase someCase).of_eq fun _ => rfl

/-- What a collection match reads, with the parameter. -/
abbrev CollectionInputWith (γ : Type) :=
  γ × List ℕ × ℕ × Pattern × CollType × List Pattern × Option String × List (List Bindings)

theorem collectionCombineWith_computable (hEquivalent : CodeComputable₂ equivalent)
    (hReading : ReadingComputable' reading) :
    CodeComputable fun input : CollectionInputWith γ =>
      collectionCombineWith equivalent reading input.1 input.2.1 input.2.2.1 input.2.2.2.1 input.2.2.2.2.1
        input.2.2.2.2.2.1 input.2.2.2.2.2.2.1 input.2.2.2.2.2.2.2 := by
  have g : CodeComputable fun x : CollectionInputWith γ × CollType × List Pattern × Option String => x.1.1 :=
    fst.comp fst
  have path : CodeComputable fun x : CollectionInputWith γ × CollType × List Pattern × Option String => x.1.2.1 :=
    fst.comp (snd.comp fst)
  have depth : CodeComputable fun x : CollectionInputWith γ × CollType × List Pattern × Option String =>
      x.1.2.2.1 := fst.comp (snd.comp (snd.comp fst))
  have kind : CodeComputable fun x : CollectionInputWith γ × CollType × List Pattern × Option String =>
      x.1.2.2.2.2.1 := fst.comp (snd.comp (snd.comp (snd.comp (snd.comp fst))))
  have elements : CodeComputable fun x : CollectionInputWith γ × CollType × List Pattern × Option String =>
      x.1.2.2.2.2.2.1 := fst.comp (snd.comp (snd.comp (snd.comp (snd.comp (snd.comp fst)))))
  have rest : CodeComputable fun x : CollectionInputWith γ × CollType × List Pattern × Option String =>
      x.1.2.2.2.2.2.2.1 := fst.comp (snd.comp (snd.comp (snd.comp (snd.comp (snd.comp (snd.comp fst))))))
  have values : CodeComputable fun x : CollectionInputWith γ × CollType × List Pattern × Option String =>
      x.1.2.2.2.2.2.2.2 := snd.comp (snd.comp (snd.comp (snd.comp (snd.comp (snd.comp (snd.comp fst))))))
  have terms : CodeComputable fun x : CollectionInputWith γ × CollType × List Pattern × Option String => x.2.2.1 :=
    fst.comp (snd.comp snd)
  have bags := (bagRunWith_computable hEquivalent hReading).comp (pair (list_length elements) (pair (pair g
    (pair values (pair (list_length terms) (pair terms (pair rest (pair kind (pair (list_append path
      (list_cons (list_length elements) (const []))) depth)))))))
    (pair (list_range (list_length elements)) (list_range (list_length terms)))))
  have branch := CodeComputable.ite (collBEq.comp (pair kind (fst.comp snd)))
    (CodeComputable.ite (collBEq.comp (pair kind (const CollType.vec)))
      ((vecCombineWith_computable hEquivalent hReading).comp (pair g (pair path (pair depth (pair elements
        (pair terms (pair rest values)))))))
      bags) (const [])
  exact (casesOn (pattern := fun input : CollectionInputWith γ => input.2.2.2.1)
    (onBVar := fun _ _ => ([] : List Bindings)) (onFVar := fun _ _ => []) (onApply := fun _ _ _ => [])
    (onLambda := fun _ _ _ => []) (onMultiLambda := fun _ _ _ _ => []) (onSubst := fun _ _ _ => [])
    (onCollection := fun input otherKind terms _ =>
      if input.2.2.2.2.1 == otherKind then
        if input.2.2.2.2.1 == .vec then
          vecCombineWith equivalent (reading input.1) input.2.1 input.2.2.1 input.2.2.2.2.2.1 terms
            input.2.2.2.2.2.2.1 input.2.2.2.2.2.2.2
        else bagRunWith equivalent reading input.2.2.2.2.2.1.length
          ((input.1, input.2.2.2.2.2.2.2, terms.length, terms, input.2.2.2.2.2.2.1, input.2.2.2.2.1,
            input.2.1 ++ [input.2.2.2.2.2.1.length], input.2.2.1), List.range input.2.2.2.2.2.1.length,
            List.range terms.length)
      else [])
    (fst.comp (snd.comp (snd.comp snd))) (const []) (const []) (const []) (const []) (const []) (const [])
    branch).of_eq fun _ => rfl

theorem matchCombineWith_computable (hEquivalent : CodeComputable₂ equivalent)
    (hReading : ReadingComputable' reading) :
    CodeComputable fun input : (γ × (List ℕ × ℕ × Pattern)) × Pattern × List (List Bindings) =>
      matchCombineWith equivalent reading input.1 input.2.1 input.2.2 :=
  (casesOn (pattern := fun input : (γ × (List ℕ × ℕ × Pattern)) × Pattern × List (List Bindings) => input.2.1)
    (onBVar := fun input index => bvarCombine input.1.2.2.2 index)
    (onFVar := fun input name => readBinding (reading input.1.1) name input.1.2.1 input.1.2.2.1 input.1.2.2.2)
    (onApply := fun input label arguments => applyCombineWith equivalent input.1.2.2.2 label arguments input.2.2)
    (onLambda := fun input _ _ => lambdaCombine input.1.2.2.2 input.2.2)
    (onMultiLambda := fun input arity _ _ => multiLambdaCombine input.1.2.2.2 arity input.2.2)
    (onSubst := fun input _ _ => substCombineWith equivalent input.1.2.2.2 input.2.2)
    (onCollection := fun input kind elements rest =>
      collectionCombineWith equivalent reading input.1.1 input.1.2.1 input.1.2.2.1 input.1.2.2.2 kind elements rest
        input.2.2)
    (fst.comp snd) (bvarCombine_computable.comp (pair (snd.comp (snd.comp (snd.comp (fst.comp fst)))) snd))
    ((readBindingWith_computable hReading).comp (pair (fst.comp (fst.comp fst)) (pair snd (pair
      (fst.comp (snd.comp (fst.comp fst))) (pair (fst.comp (snd.comp (snd.comp (fst.comp fst))))
        (snd.comp (snd.comp (snd.comp (fst.comp fst)))))))))
    ((applyCombineWith_computable hEquivalent).comp (pair (snd.comp (snd.comp (snd.comp (fst.comp fst))))
      (pair (fst.comp snd) (pair (snd.comp snd) (snd.comp (snd.comp fst))))))
    (lambdaCombine_computable.comp (pair (snd.comp (snd.comp (snd.comp (fst.comp fst)))) (snd.comp (snd.comp fst))))
    (multiLambdaCombine_computable.comp (pair (snd.comp (snd.comp (snd.comp (fst.comp fst)))) (pair (fst.comp snd)
      (snd.comp (snd.comp fst)))))
    ((substCombineWith_computable hEquivalent).comp (pair (snd.comp (snd.comp (snd.comp (fst.comp fst))))
      (snd.comp (snd.comp fst))))
    ((collectionCombineWith_computable hEquivalent hReading).comp (pair (fst.comp (fst.comp fst)) (pair
      (fst.comp (snd.comp (fst.comp fst))) (pair (fst.comp (snd.comp (snd.comp (fst.comp fst)))) (pair
        (snd.comp (snd.comp (snd.comp (fst.comp fst)))) (pair (fst.comp snd) (pair (fst.comp (snd.comp snd))
          (pair (snd.comp (snd.comp snd)) (snd.comp (snd.comp fst))))))))))).of_eq fun _ => rfl

/-! ## Matching -/

/-- **Matching through a reading with a parameter is computable on codes**, in the parameter, the child address,
the binder depth, the pattern and the term, when the equivalence and the reading are. -/
theorem matchReading_computable (hEquivalent : CodeComputable₂ equivalent) (hReading : ReadingComputable' reading) :
    CodeComputable fun x : γ × List ℕ × ℕ × Pattern × Pattern =>
      matchPatternReading equivalent (reading x.1) x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2 :=
  ((structural (value := fun (parameter : γ × (List ℕ × ℕ × Pattern)) pattern =>
      matchPatternReading equivalent (reading parameter.1) parameter.2.1 parameter.2.2.1 pattern parameter.2.2.2)
    (calls := callsWith) (combine := matchCombineWith equivalent reading) match_nodeWith callsWith_smaller
    callsWith_computable (matchCombineWith_computable hEquivalent hReading)).comp
    (pair (pair fst (pair (fst.comp snd) (pair (fst.comp (snd.comp snd)) (snd.comp (snd.comp (snd.comp snd))))))
      (fst.comp (snd.comp (snd.comp snd))))).of_eq fun _ => rfl

/-- The fixed reading with syntactic comparison is a special case. -/
theorem matchPatternReading_computable' {fixed : OccurrenceReading}
    (hReading : CodeComputable fun input : String × List ℕ × ℕ × Pattern =>
      fixed input.1 input.2.1 input.2.2.1 input.2.2.2) :
    CodeComputable fun input : List ℕ × ℕ × Pattern × Pattern =>
      matchPatternReading (· == ·) fixed input.1 input.2.1 input.2.2.1 input.2.2.2 :=
  ((matchReading_computable (γ := ℕ) (reading := fun _ => fixed) (EngineCoded.patternBEq)
    (hReading.comp snd)).comp (pair (const 0) CodeComputable.id)).of_eq fun _ => rfl

/-- Matching a fixed pattern through a reading with a parameter is a special case. -/
theorem matchFixed_computable' (hEquivalent : CodeComputable₂ equivalent) (hReading : ReadingComputable' reading)
    (path : List ℕ) (depth : ℕ) (pattern : Pattern) :
    CodeComputable fun input : γ × Pattern => matchPatternReading equivalent (reading input.1) path depth pattern input.2 :=
  ((matchReading_computable hEquivalent hReading).comp (pair fst (pair (const path) (pair (const depth)
    (pair (const pattern) snd))))).of_eq fun _ => rfl

#print axioms matchReading_computable
#print axioms matchPatternReading_computable'

end Mettapedia.OSLF.MeTTaIL.EngineCoded.Schematic.Uniform
