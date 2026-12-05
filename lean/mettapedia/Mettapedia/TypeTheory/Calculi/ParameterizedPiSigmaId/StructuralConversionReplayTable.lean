module

public import Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.StructuralConversionCode

/-!
# Chronological replay of scoped conversion rows

Within one binder scope, a conversion can refer to an earlier row's checked
endpoints. A missing reference rejects the table. A failed conversion is
recorded as the failure of its row, including when another row refers to it.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation.StructuralConversionCode

inductive ConversionRow (Head : Type) (RootCode : Nat → Type) (n : Nat) where
  | single (step : StepCode Head RootCode n)
  | refl (term : Tm Head n)
  | symm (row : Nat)
  | trans (first second : Nat)

namespace ConversionRow

variable {Head : Type} {RootCode : Nat → Type} {n : Nat}

/-- Read a row as a tree using only earlier entries. -/
def expand (prior : Array (Code Head RootCode n)) : ConversionRow Head RootCode n → Option (Code Head RootCode n)
  | .single step => some (.single step)
  | .refl term => some (.refl term)
  | .symm row => prior[row]?.map Code.symm
  | .trans first second => do
      let left ← prior[first]?
      let right ← prior[second]?
      return .trans left right

def expandTable (rows : List (ConversionRow Head RootCode n)) (prior : Array (Code Head RootCode n)) :
    Option (Array (Code Head RootCode n)) :=
  rows.foldlM (fun before row => (row.expand before).map before.push) prior

/-- Continue expansion from a checked prefix without replaying its rows. -/
theorem expandTable_append (front back : List (ConversionRow Head RootCode n))
    (prior : Array (Code Head RootCode n)) :
    expandTable (front ++ back) prior = (expandTable front prior).bind (expandTable back) := by
  simp only [expandTable, List.foldlM_append]
  rfl

/-- Check the references of a row against the prefix size. -/
def referencesBefore (size : Nat) : ConversionRow Head RootCode n → Bool
  | .single _ | .refl _ => true
  | .symm row => decide (row < size)
  | .trans first second => decide (first < size) && decide (second < size)

/-- Check the graph layout using positions alone. Conversion leaves and
endpoints do not need to be evaluated for this check. -/
def layoutValid : List (ConversionRow Head RootCode n) → Nat → Bool
  | [], _ => true
  | row :: rest, size => row.referencesBefore size && layoutValid rest (size + 1)

private theorem expand_isSome (row : ConversionRow Head RootCode n) (prior : Array (Code Head RootCode n)) :
    (row.expand prior).isSome = row.referencesBefore prior.size := by
  cases row with
  | single _ | refl _ => rfl
  | symm index =>
      by_cases inBounds : index < prior.size <;> simp [expand, referencesBefore, inBounds]
  | trans first second =>
      by_cases left : first < prior.size <;> by_cases right : second < prior.size <;>
        simp [expand, referencesBefore, left, right]

/-- The two passes accept exactly the same layouts, including tables with
legal references whose conversions later fail endpoint checks. -/
theorem expandTable_isSome (rows : List (ConversionRow Head RootCode n))
    (prior : Array (Code Head RootCode n)) :
    (expandTable rows prior).isSome = layoutValid rows prior.size := by
  induction rows generalizing prior with
  | nil => rfl
  | cons row rest ih =>
      rw [layoutValid, ← expand_isSome row prior]
      cases expanded : row.expand prior with
      | none => simp [expandTable, expanded]
      | some code => simpa [expandTable, expanded, Array.size_push] using ih (prior.push code)

theorem expandTable_size (rows : List (ConversionRow Head RootCode n))
    (prior result : Array (Code Head RootCode n)) (expanded : expandTable rows prior = some result) :
    result.size = prior.size + rows.length := by
  induction rows generalizing prior with
  | nil =>
      simp [expandTable] at expanded
      simp [← expanded]
  | cons row rest ih =>
      cases first : row.expand prior with
      | none => simp [expandTable, first] at expanded
      | some code =>
          have tail : expandTable rest (prior.push code) = some result := by
            simpa [expandTable, first] using expanded
          rw [ih (prior.push code) tail, Array.size_push]
          simp only [List.length_cons]
          omega

variable [DecidableEq Head] (headEq : Head → Head → Prop) [DecidableRel headEq]
  (decodeRoot : {scope : Nat} → RootCode scope → Option (Tm Head scope × Tm Head scope))

/-- Read a row from its earlier endpoint results. The outer option checks the
references and the inner option records the conversion verdict. -/
def evaluate (prior : Array (Option (Tm Head n × Tm Head n))) :
    ConversionRow Head RootCode n → Option (Option (Tm Head n × Tm Head n))
  | .single step => some (step.decode headEq decodeRoot)
  | .refl term => some (some (term, term))
  | .symm row => prior[row]?.map reverseEndpoints
  | .trans first second => do
      let left ← prior[first]?
      let right ← prior[second]?
      return joinEndpoints left right

theorem evaluate_expand (prior : Array (Code Head RootCode n)) (row : ConversionRow Head RootCode n) :
    evaluate headEq decodeRoot (prior.map (Code.decode headEq decodeRoot)) row =
      (row.expand prior).map (Code.decode headEq decodeRoot) := by
  cases row with
  | single _ | refl _ => rfl
  | symm atRow =>
      simp only [evaluate, expand, Array.getElem?_map]
      cases prior[atRow]? <;> rfl
  | trans first second =>
      simp only [evaluate, expand, Array.getElem?_map]
      cases prior[first]? <;> cases prior[second]? <;> rfl

def evaluateTable (rows : List (ConversionRow Head RootCode n))
    (prior : Array (Option (Tm Head n × Tm Head n))) : Option (Array (Option (Tm Head n × Tm Head n))) :=
  rows.foldlM (fun before row => (evaluate headEq decodeRoot before row).map before.push) prior

/-- The chronological evaluation agrees with decoding the expanded tree at
each row. This equality includes missing references and failed compositions. -/
theorem evaluateTable_expandTable (rows : List (ConversionRow Head RootCode n))
    (prior : Array (Code Head RootCode n)) :
    evaluateTable headEq decodeRoot rows (prior.map (Code.decode headEq decodeRoot)) =
      (expandTable rows prior).map (Array.map (Code.decode headEq decodeRoot)) := by
  induction rows generalizing prior with
  | nil => rfl
  | cons row rest ih =>
      simp only [evaluateTable, expandTable, List.foldlM_cons, evaluate_expand]
      cases row.expand prior with
      | none => rfl
      | some code =>
          simp only [Option.map_some, ← Array.map_push]
          exact ih (prior.push code)

/-- Reading a cached row agrees with decoding the corresponding expanded row.
The outer option records whether the row exists. The inner option records
whether that conversion decodes. -/
theorem evaluateTable_getElem? (rows : List (ConversionRow Head RootCode n)) (index : Nat) :
    (evaluateTable headEq decodeRoot rows #[]).bind (·[index]?) =
      ((expandTable rows #[]).bind (·[index]?)).map (Code.decode headEq decodeRoot) := by
  have agreement := evaluateTable_expandTable headEq decodeRoot rows (#[] : Array (Code Head RootCode n))
  rw [Array.map_empty] at agreement
  rw [agreement]
  cases expandTable rows #[] <;>
    simp only [Option.map_none, Option.bind_none, Option.map_some, Option.bind_some, Array.getElem?_map]

/-- Compare the two proposed endpoints with the result in one cached row. An
absent row and a row whose conversion failed both refuse the comparison. -/
def checkAt (cache : Array (Option (Tm Head n × Tm Head n))) (index : Nat)
    (left right : Tm Head n) : Bool :=
  decide (cache[index]? = some (some (left, right)))

/-- A typing certificate may use a bounded reference in place of its original
conversion code. The resulting comparison has the same Boolean verdict. -/
theorem checkAt_evaluateTable (rows : List (ConversionRow Head RootCode n))
    (original : Array (Code Head RootCode n))
    (expanded : expandTable rows #[] = some original) (index : Fin original.size)
    (left right : Tm Head n) :
    checkAt ((evaluateTable headEq decodeRoot rows #[]).getD #[]) index.val left right =
      (original[index.val]).check headEq decodeRoot left right := by
  have evaluated := evaluateTable_expandTable headEq decodeRoot rows (#[] : Array (Code Head RootCode n))
  rw [Array.map_empty, expanded, Option.map_some] at evaluated
  rw [evaluated]
  simp only [checkAt, Code.check, Option.getD_some, Array.getElem?_map,
    Array.getElem?_eq_getElem index.isLt, Option.map_some, Option.some.injEq]

private def emptyRoot {scope : Nat} (code : Empty) : Option (Tm Unit scope × Tm Unit scope) :=
  nomatch code

example : evaluateTable (· = ·) @emptyRoot
    ([.refl (.var 0), .trans 0 0, .symm 1] : List (ConversionRow Unit (fun _ => Empty) 2)) #[] =
    some #[some (.var 0, .var 0), some (.var 0, .var 0), some (.var 0, .var 0)] := by decide

example : evaluateTable (· = ·) @emptyRoot
    ([.symm 0] : List (ConversionRow Unit (fun _ => Empty) 2)) #[] = none := by decide

example : evaluateTable (· = ·) @emptyRoot
    ([.refl (.var 0), .refl (.var 1), .trans 0 1] : List (ConversionRow Unit (fun _ => Empty) 2)) #[] =
    some #[some (.var 0, .var 0), some (.var 1, .var 1), none] := by decide

end ConversionRow

/-- A conversion layout with bounded slots for the leaves. An instantiation
supplies those leaves at one fixed binder scope and root-code family. -/
inductive RecipeRow (steps terms : Nat) where
  | single (slot : Fin steps)
  | refl (slot : Fin terms)
  | symm (row : Nat)
  | trans (first second : Nat)

namespace RecipeRow

variable {Head : Type} {RootCode : Nat → Type} {n steps terms : Nat}

def instantiate (step : Vector (StepCode Head RootCode n) steps) (term : Vector (Tm Head n) terms) :
    RecipeRow steps terms → ConversionRow Head RootCode n
  | .single slot => .single step[slot]
  | .refl slot => .refl term[slot]
  | .symm row => .symm row
  | .trans first second => .trans first second

def referencesBefore (size : Nat) : RecipeRow steps terms → Bool
  | .single _ | .refl _ => true
  | .symm row => decide (row < size)
  | .trans first second => decide (first < size) && decide (second < size)

def layoutValid : List (RecipeRow steps terms) → Nat → Bool
  | [], _ => true
  | row :: rest, size => row.referencesBefore size && layoutValid rest (size + 1)

/-- Changing the scoped leaves preserves precisely the layout check. -/
theorem layoutValid_instantiate (rows : List (RecipeRow steps terms))
    (step : Vector (StepCode Head RootCode n) steps) (term : Vector (Tm Head n) terms) (size : Nat) :
    ConversionRow.layoutValid (rows.map (instantiate step term)) size = layoutValid rows size := by
  induction rows generalizing size with
  | nil => rfl
  | cons row rest ih =>
      simp only [List.map_cons, ConversionRow.layoutValid, layoutValid, ih (size + 1)]
      congr 1
      cases row <;> rfl

theorem expandTable_isSome (rows : List (RecipeRow steps terms))
    (step : Vector (StepCode Head RootCode n) steps) (term : Vector (Tm Head n) terms)
    (prior : Array (Code Head RootCode n)) :
    (ConversionRow.expandTable (rows.map (instantiate step term)) prior).isSome =
      layoutValid rows prior.size := by
  rw [ConversionRow.expandTable_isSome, layoutValid_instantiate]

end RecipeRow
end Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation.StructuralConversionCode
