module

public import Mettapedia.Machines.TIsa.StoreInstructions.SymbolicTestCode
public import Mettapedia.Machines.TIsa.StoreInstructions.IndexedGuard

/-!
# Ordered observations of one solved trial

An observation has one pattern coordinate, with a second
coordinate for equality. The terms can be transported as a
single root vector. A check does not add a claim. Collection
adds exactly one claim, even when the claim is empty.
Failure exposes no answer tape.
-/


@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Machines.TIsa.StoreInstructions.ObserverTape

open Mettapedia.Logic.LP
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting (Check)
open Derivation (Store Match)
open IndexedGuard (Query)
open SymbolicExecution (Goal Work Equations)

inductive Kind (n : ℕ) where
  | check (query : Query)
  | equal (rhs : Fin n)
  | collect

structure Op (n : ℕ) where
  lhs : Fin n
  kind : Kind n

def Op.goal {T : Type*} {patterns : List T} (op : Op patterns.length) : Derivation.Determinate T :=
  match op.kind with
  | .check query => .check (query.check patterns[op.lhs])
  | .equal rhs => .check (.equal patterns[op.lhs] patterns[rhs])
  | .collect => .collect patterns[op.lhs]

def Kind.map {n m : ℕ} (f : Fin n → Fin m) : Kind n → Kind m
  | .check query => .check query
  | .equal rhs => .equal (f rhs)
  | .collect => .collect

def Op.map {n m : ℕ} (f : Fin n → Fin m) (op : Op n) : Op m :=
  ⟨f op.lhs, op.kind.map f⟩

theorem Op.goal_map {T : Type*} {patterns next : List T} (f : Fin patterns.length → Fin next.length)
    (values : ∀ i, next[f i] = patterns[i]) (op : Op patterns.length) :
    (op.map f).goal (patterns := next) = op.goal := by
  rcases op with ⟨lhs, kind⟩
  cases kind <;> simp [Op.map, Op.goal, Kind.map, values]

inductive Task (T : Type*) where
  | check (condition : Check T)
  | collect (pattern : T)

def Task.goal {T : Type*} : Task T → Derivation.Determinate T
  | .check condition => .check condition
  | .collect pattern => .collect pattern

def Task.encode {T : Type*} : (task : Task T) → Σ roots : List T, Op roots.length
  | .check (.equal left right) => ⟨[left, right], ⟨0, .equal 1⟩⟩
  | .check (.predicate .any pattern) => ⟨[pattern], ⟨0, .check .any⟩⟩
  | .check (.predicate .none pattern) => ⟨[pattern], ⟨0, .check .absent⟩⟩
  | .check (.count pattern count) => ⟨[pattern], ⟨0, .check (.count count)⟩⟩
  | .collect pattern => ⟨[pattern], ⟨0, .collect⟩⟩

theorem Task.encode_exact {T : Type*} (task : Task T) : task.encode.2.goal = task.goal := by
  cases task with
  | check condition => cases condition with
    | equal l r => rfl
    | predicate sense p => cases sense <;> rfl
    | count p n => rfl
  | collect pattern => rfl

structure Tape (T : Type*) where
  roots : List T
  operations : List (Op roots.length)

def keepLeft {T : Type*} (front rest : List T) (i : Fin front.length) : Fin (front ++ rest).length :=
  ⟨i.val, by simp only [List.length_append]; exact i.isLt.trans_le (Nat.le_add_right _ _)⟩

def shiftRight {T : Type*} (front rest : List T) (i : Fin rest.length) : Fin (front ++ rest).length :=
  ⟨front.length + i.val, by simp only [List.length_append]; exact Nat.add_lt_add_left i.isLt _⟩

theorem keep_left {T : Type*} (front rest : List T) (i : Fin front.length) :
    (front ++ rest)[keepLeft front rest i] = front[i] := by
  simp only [Fin.getElem_fin, keepLeft, List.getElem_append_left i.isLt]

theorem shift_right {T : Type*} (front rest : List T) (i : Fin rest.length) :
    (front ++ rest)[shiftRight front rest i] = rest[i] := by
  simp only [Fin.getElem_fin, shiftRight, List.getElem_append_right (Nat.le_add_right _ _), Nat.add_sub_cancel_left]

def compile {T : Type*} : List (Task T) → Tape T
  | [] => ⟨[], []⟩
  | first :: rest =>
    let head := first.encode
    let tail := compile rest
    ⟨head.1 ++ tail.roots, head.2.map (keepLeft head.1 tail.roots) ::
      tail.operations.map (Op.map (shiftRight head.1 tail.roots))⟩

def Tape.goals {T : Type*} (program : Tape T) : List (Derivation.Determinate T) :=
  program.operations.map Op.goal

theorem compile_exact {T : Type*} (tasks : List (Task T)) :
    (compile tasks).goals = tasks.map Task.goal := by
  induction tasks with
  | nil => rfl
  | cons first rest ih =>
    let head := first.encode
    let tail := compile rest
    change (head.2.map (keepLeft head.1 tail.roots)).goal ::
      (tail.operations.map (Op.map (shiftRight head.1 tail.roots))).map Op.goal = first.goal :: rest.map Task.goal
    have leading := (Op.goal_map _ (keep_left head.1 tail.roots) head.2).trans (Task.encode_exact first)
    have suffix : (tail.operations.map (Op.map (shiftRight head.1 tail.roots))).map Op.goal = tail.goals := by
      rw [List.map_map]
      apply List.map_congr_left
      intro action _
      exact Op.goal_map _ (shift_right head.1 tail.roots) action
    rw [leading, suffix, ih]

def tasks {T : Type*} (conditions : List (Check T)) (patterns : List T) : List (Task T) :=
  conditions.map Task.check ++ patterns.map Task.collect

universe u p
variable {σ : LPSignature.{u,u,p,u}} [DecidableEq σ.vars] [DecidableEq σ.constants] [DecidableEq σ.functionSymbols]

abbrev Claim := Finset ℕ
abbrev Observed := Option (Option Claim)

def Op.observe {patterns : List (Term σ)} (op : Op patterns.length)
    (answer : Subst σ) (atoms : List (SymbolicExecution.Atom σ)) : Observed :=
  match op.kind with
  | .check query => if SymbolicExecution.guard answer atoms (query.check patterns[op.lhs]) then some none else none
  | .equal rhs => if decide (answer.applyTerm patterns[op.lhs] = answer.applyTerm patterns[rhs]) then some none else none
  | .collect => (SymbolicExecution.collect answer atoms patterns[op.lhs]).map some

def observe {patterns : List (Term σ)} (answer : Subst σ) (atoms : List (SymbolicExecution.Atom σ)) :
    List (Op patterns.length) → Option (List Claim)
  | [] => some []
  | op :: more =>
    (op.observe (patterns := patterns) answer atoms).bind fun claim =>
      (observe answer atoms more).map (claim.toList ++ ·)

def Op.pass {patterns : List (Term σ)} (op : Op patterns.length) (answer : Subst σ)
    (atoms : List (SymbolicExecution.Atom σ)) : Bool :=
  (op.observe (patterns := patterns) answer atoms).isSome

theorem observe_cons_present {patterns : List (Term σ)} (answer : Subst σ) (atoms : List (SymbolicExecution.Atom σ))
    (code : List (Op patterns.length)) : (observe answer atoms code).isSome = code.all (fun op => op.pass answer atoms) := by
  induction code with
  | nil => rfl
  | cons first later ih =>
    cases result : first.observe (patterns := patterns) answer atoms
    · simp [observe, Op.pass, result]
    · simp [observe, Op.pass, result, ih]

theorem test_exact {patterns : List (Term σ)} (op : Op patterns.length) (answer : Subst σ)
    (base : Equations σ) (store : Store (Term σ)) (entry : Match (Term σ) (Work σ))
    (resolved : entry.bindings.answer = some answer) :
    SymbolicExecution.test base store (.perform (op.goal (patterns := patterns))) entry =
      (op.observe answer store.occurrences).map (fun claim => {entry with seen := entry.seen ++ claim.toList}) := by
  rcases op with ⟨lhs, kind⟩
  cases kind with
  | check query =>
    simp only [Op.goal, SymbolicExecution.test, resolved, Op.observe, Fin.getElem_fin]
    split <;> simp
  | equal rhs =>
    simp only [Op.goal, SymbolicExecution.test, SymbolicExecution.guard, resolved, Op.observe, Fin.getElem_fin]
    split <;> simp_all
  | collect =>
    simp only [Op.goal, SymbolicExecution.test, resolved, Op.observe, Option.map_map, Function.comp_def,
      Option.toList_some, Fin.getElem_fin]

/-- The entire ordered observation phase of the source
machine adds exactly the collected claims. A failed member
prevents continuation no matter what a prefix established. -/
theorem observe_exact {patterns : List (Term σ)} (code : List (Op patterns.length)) (answer : Subst σ)
    (base : Equations σ) (store : Store (Term σ)) (entry : Match (Term σ) (Work σ))
    (resolved : entry.bindings.answer = some answer) :
    SymbolicTestCode.apply base store (code.map (fun op => .perform (op.goal (patterns := patterns)))) entry =
      (observe answer store.occurrences code).map (fun claims => {entry with seen := entry.seen ++ claims}) := by
  induction code generalizing entry with
  | nil => simp [observe, SymbolicTestCode.apply]
  | cons first later ih =>
    simp only [List.map_cons, SymbolicTestCode.apply, test_exact first answer base store entry resolved, observe]
    cases part : first.observe (patterns := patterns) answer store.occurrences with
    | none => rfl
    | some claim =>
      let bumped := {entry with seen := entry.seen ++ claim.toList}
      have known : bumped.bindings.answer = some answer := resolved
      simp only [Option.map_some, Option.bind_some]
      change SymbolicTestCode.apply base store _ bumped = _
      rw [ih bumped known, Option.map_map]
      simp only [bumped, Function.comp_def, List.append_assoc]

end Mettapedia.Machines.TIsa.StoreInstructions.ObserverTape
