module

public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Machines.CellularAutomata.Generations
public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Machines.CellularAutomata.BirthDeath

/-!
# Flat rules: rows of at most four words, no tells, no checks

A fragment of tcalc rules whose firings select rows of a fixed width and decide word equalities only. A row is
**flat** when it is an expression of one to four words, each a constant or an unknown: no nested expression
(`flatRow`, read off the row's application spine, `spine`). A rule is **flat** (`flatRule`) when it has no
tell, no check and no collect pattern, its take, read and made rows are flat, and every unknown of a made row
occurs in a take or read pattern. A ground row is flat in the same sense (`flatGround`); a program's initial
rows must be.

The check is a decision procedure (`flatRule_iff`: it holds exactly when `Flat`, the property stated with
`Term.freeVars` and `Bound`).

## The generation form is not flat; the token form is

* **The table form** (`Generations.tickRule`) is not flat, for two reasons: its table row
  `(table l c r v)` has five words (`tableP_not_flat`), and it has a check, the absence of the next cell
  (`tickRule_not_flat`). Its initial table rows have five words too (`tableRow_not_flat`).
* **The generation form with constants** (`constTickRule`, eight rules, one per neighbourhood, in place of the
  table): every row of it has at most four words (`constTickRule_rows_flat`), and it is still not flat, because
  of its absence (`constTickRule_not_flat`). A rule with a check is never flat (`not_flat_of_check`).
* **The token form** (`tokenTickRule`): a one-use token `(todo h j)` taken in place of the absence; it is flat
  (`tokenTickRule_flat`). Its agreement with the generation form is the subject of `Rule110Tokens`.
* The birth and death rules of `BirthDeath` ask counts and absences, and are not flat (`bornRule_not_flat`,
  `dieRule_not_flat`).
-/


@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Machines.CellularAutomata

open Mettapedia.Logic.LP
open NamesOnTheStep (Expr)
open Presentation.Schematic

namespace Flatness

/-! ## Flat rows -/

/-- A word: a constant or an unknown. -/
def isWord : Tm → Bool
  | .var _ => true
  | .const _ => true
  | _ => false

/-- **The words of a row**, read off its application spine, when every item is a word. -/
def spine : Tm → Option (List Tm)
  | .app .app ts => (spine (ts head)).bind fun ws => if isWord (ts tail) then some (ws ++ [ts tail]) else none
  | .app .code _ => none
  | t => if isWord t then some [t] else none

/-- **A flat row**: one to four words. -/
def flatRow (t : Tm) : Bool :=
  match spine t with
  | some ws => decide (1 ≤ ws.length) && decide (ws.length ≤ 4)
  | none => false

/-- The words of a ground row. -/
def groundSpine : Expr → Option (List Expr)
  | .app f a => (groundSpine f).bind fun ws => match a with
      | .sym _ => some (ws ++ [a])
      | .name _ => some (ws ++ [a])
      | _ => none
  | .code _ => none
  | e => some [e]

/-- **A flat ground row**: one to four words. -/
def flatGround (e : Expr) : Bool :=
  match groundSpine e with
  | some ws => decide (1 ≤ ws.length) && decide (ws.length ≤ 4)
  | none => false

theorem spine_apT_word {f a : Tm} (word : isWord a = true) :
    spine (apT f a) = (spine f).map fun ws => ws ++ [a] := by
  show (spine f).bind (fun ws => if isWord a then some (ws ++ [a]) else none) = _
  rw [word]
  cases spine f <;> rfl

theorem spine_tupleP_foldl :
    ∀ (items : List Tm) (base : List Tm) (t : Tm), spine t = some base → (∀ i ∈ items, isWord i = true) →
      spine (items.foldl apT t) = some (base ++ items)
  | [], base, _, found, _ => by simpa using found
  | i :: rest, base, t, found, words => by
      rw [List.foldl_cons]
      have next : spine (apT t i) = some (base ++ [i]) := by
        rw [spine_apT_word (words i List.mem_cons_self), found]
        rfl
      rw [spine_tupleP_foldl rest (base ++ [i]) _ next fun j inside => words j (List.mem_cons_of_mem _ inside),
        List.append_assoc]
      rfl

/-- **The words of a pattern of words**: its head and its items. -/
theorem spine_tupleP (h : ℕ) {items : List Tm} (words : ∀ i ∈ items, isWord i = true) :
    spine (tupleP h items) = some (.const (.name h) :: items) :=
  spine_tupleP_foldl items [.const (.name h)] _ rfl words

/-- **A pattern of words is flat exactly when it has at most three items.** -/
theorem flatRow_tupleP (h : ℕ) {items : List Tm} (words : ∀ i ∈ items, isWord i = true) :
    flatRow (tupleP h items) = decide (items.length ≤ 3) := by
  unfold flatRow
  rw [spine_tupleP h words]
  show (decide (1 ≤ items.length + 1) && decide (items.length + 1 ≤ 4)) = decide (items.length ≤ 3)
  have one : decide (1 ≤ items.length + 1) = true := decide_eq_true (by omega)
  rw [one, Bool.true_and]
  exact decide_eq_decide.mpr ⟨fun _ => by omega, fun _ => by omega⟩

/-! ## Flat rules -/

/-- **The flat fragment, decided.** -/
def flatRule (r : SRule) : Bool :=
  r.body.tell.isEmpty && r.body.checks.isEmpty && r.collect.isEmpty &&
    (r.body.take ++ r.body.read ++ r.body.produce).all flatRow &&
    r.body.produce.all fun m => (unknowns m).all fun x => (r.body.take ++ r.body.read).any fun p =>
      decide (x ∈ unknowns p)

/-- **A flat rule**, as a property: no tells, checks or collect patterns; flat take, read and made rows; every
unknown of a made row bound by matching. -/
def Flat (r : SRule) : Prop :=
  r.body.tell = [] ∧ r.body.checks = [] ∧ r.collect = [] ∧
    (∀ t ∈ r.body.take ++ r.body.read ++ r.body.produce, flatRow t = true) ∧
    ∀ m ∈ r.body.produce, ∀ x ∈ Term.freeVars (σ := rowSig) m, Bound r x

/-- **The check decides the property.** -/
theorem flatRule_iff (r : SRule) : flatRule r = true ↔ Flat r := by
  simp only [flatRule, Flat, Bool.and_eq_true, List.isEmpty_iff, List.all_eq_true, List.any_eq_true,
    decide_eq_true_eq]
  constructor
  · rintro ⟨⟨⟨⟨tells, checks⟩, collect⟩, rows⟩, made⟩
    refine ⟨tells, checks, collect, rows, fun m inside x vars => ?_⟩
    obtain ⟨p, inP, has⟩ := made m inside x (mem_unknowns m vars)
    exact ⟨p, inP, vars_of_mem_unknowns p has⟩
  · rintro ⟨tells, checks, collect, rows, made⟩
    refine ⟨⟨⟨⟨tells, checks⟩, collect⟩, rows⟩, fun m inside x has => ?_⟩
    obtain ⟨p, inP, vars⟩ := made m inside x (vars_of_mem_unknowns m has)
    exact ⟨p, inP, mem_unknowns p vars⟩

instance (r : SRule) : Decidable (Flat r) := decidable_of_iff _ (flatRule_iff r)

/-- **A rule with a check is never flat.** -/
theorem not_flat_of_check {r : SRule} {c : Check Tm} (inside : c ∈ r.body.checks) : ¬ Flat r :=
  fun flat => by
    rw [flat.2.1] at inside
    exact absurd inside List.not_mem_nil

/-! ## The generation form -/

open Generations

/-- **The table row has five words.** -/
theorem tableP_not_flat : flatRow (tableP uL uC uR uV) = false := by
  rw [tableP, flatRow_tupleP 3 (by decide)]
  rfl

/-- **The table form is not flat**: it has a check. -/
theorem tickRule_not_flat : ¬ Flat tickRule := not_flat_of_check (c := .predicate .none (cellP uH uJ uW))
  (List.mem_singleton_self _)

theorem tickRule_check : flatRule tickRule = false := by decide

/-- **Its initial table rows have five words.** -/
theorem tableRow_not_flat {α : Type} (M : Automaton α) (l c r : α) : flatGround (M.tableRow l c r) = false := rfl

/-- Its cell rows have four. -/
theorem cellRow_flat {α : Type} (M : Automaton α) (g : ℕ) (j : ZMod M.n) (a : α) :
    flatGround (M.cellRow g j a) = true := rfl

/-- A value of `Bool`, as a constant pattern. -/
def valP (b : Bool) : Tm := .const (.sym (if b then 1 else 0))

/-- **The generation form with constants**: the rule of one neighbourhood `l c r`, in place of the table. -/
def constTickRule (l c r : Bool) (v : Bool) : SRule :=
  ⟨PUnit.unit, ⟨[], [cellP uG uI (valP l), cellP uG uJ (valP c), cellP uG uK (valP r), rightP uI uJ,
    rightP uJ uK, nextP uG uH], [], [.predicate .none (cellP uH uJ uW)], [cellP uH uJ (valP v)]⟩, []⟩

/-- **Every row of the generation form with constants has at most four words.** -/
theorem constTickRule_rows_flat (l c r v : Bool) :
    ((constTickRule l c r v).body.take ++ (constTickRule l c r v).body.read ++
      (constTickRule l c r v).body.produce).all flatRow = true := by
  cases l <;> cases c <;> cases r <;> cases v <;> decide

/-- **It is still not flat**: its absence is a check. -/
theorem constTickRule_not_flat (l c r v : Bool) : ¬ Flat (constTickRule l c r v) :=
  not_flat_of_check (c := .predicate .none (cellP uH uJ uW)) (List.mem_singleton_self _)

/-- The pattern `(todo h j)`: the cell `j` of generation `h` is still to be made. -/
def todoP (h j : Tm) : Tm := tupleP 5 [h, j]

/-- **The token form with constants**: take the token of the cell, read the three cells below it, make it. -/
def tokenTickRule (l c r : Bool) (v : Bool) : SRule :=
  ⟨PUnit.unit, ⟨[todoP uH uJ], [cellP uG uI (valP l), cellP uG uJ (valP c), cellP uG uK (valP r),
    rightP uI uJ, rightP uJ uK, nextP uG uH], [], [], [cellP uH uJ (valP v)]⟩, []⟩

/-- **The token form is flat.** -/
theorem tokenTickRule_flat (l c r v : Bool) : Flat (tokenTickRule l c r v) :=
  (flatRule_iff _).mp (by cases l <;> cases c <;> cases r <;> cases v <;> decide)

/-- **Rule 110 in the token form**: eight flat rules. -/
def rule110Tokens : List SRule :=
  [false, true].flatMap fun l => [false, true].flatMap fun c => [false, true].map fun r =>
    tokenTickRule l c r (Mettapedia.Computability.CellularAutomata.rule110 l c r)

theorem rule110Tokens_flat : ∀ r ∈ rule110Tokens, Flat r := by
  intro r inside
  simp only [rule110Tokens, List.flatMap_cons, List.flatMap_nil, List.map_cons, List.map_nil, List.append_nil,
    List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at inside
  rcases inside with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> exact tokenTickRule_flat _ _ _ _

/-! ## Birth and death -/

/-- **The rules of birth and death are not flat**: they ask counts and absences. -/
theorem bornRule_not_flat (c : BirthDeath.Cube) : ¬ Flat (BirthDeath.bornRule c) :=
  not_flat_of_check (c := .predicate .none (BirthDeath.onP BirthDeath.uJ)) List.mem_cons_self

theorem dieRule_not_flat : ¬ Flat (BirthDeath.dieRule (some true, some true)) :=
  not_flat_of_check (c := .count (BirthDeath.onP BirthDeath.uI) 1) List.mem_cons_self

end Flatness

#print axioms Flatness.flatRule_iff
#print axioms Flatness.flatRow_tupleP
#print axioms Flatness.tableP_not_flat
#print axioms Flatness.tickRule_not_flat
#print axioms Flatness.constTickRule_rows_flat
#print axioms Flatness.constTickRule_not_flat
#print axioms Flatness.tokenTickRule_flat
#print axioms Flatness.rule110Tokens_flat
#print axioms Flatness.bornRule_not_flat

end Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Machines.CellularAutomata
