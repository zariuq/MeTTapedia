module

public import Mettapedia.Languages.MeTTa.HE.ClosedNumericTypePackages
public import Mettapedia.GSLT.LanguageDef.ArithmeticExtension
public import Mettapedia.Machines.TIsa.PreparedWordGuards

/-!
# Exact word execution of a written HE integer expression

The reference evaluates the written children in order and applies the shared
integer operation. A bounded realization can serve a completed word when
each intermediate result fits. The source handles a declined realization.
-/


@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.MeTTa.HE.Spec.Type.Presentation.Exact.ClosedNumeric

open Mettapedia.Languages.MeTTa.OSLFCore (Atom)
open Mettapedia.GSLT.LanguageDef.ArithmeticExtension.ExactInteger (CoreOp Outcome coreSem)
open Mettapedia.Machines.TIsa (Word)
open Mettapedia.Machines.TIsa.PreparedWordGuards (Fits decode_in_range)

inductive Operation where
  | add | subtract | multiply | remainder

def Operation.spelling : Operation → String
  | .add => "+"
  | .subtract => "-"
  | .multiply => "*"
  | .remainder => "%"

def Operation.core : Operation → CoreOp
  | .add => .add
  | .subtract => .sub
  | .multiply => .mul
  | .remainder => .frem

inductive WrittenTree where
  | integer (value : Int)
  | application (operation : Operation) (left right : WrittenTree)

def WrittenTree.source : WrittenTree → Atom
  | .integer value => .grounded (.int value)
  | .application operation left right => callAtoms operation.spelling left.source right.source

def WrittenTree.reference : WrittenTree → Outcome
  | .integer value => .val value
  | .application operation left right =>
      match left.reference with
      | .declined => .declined
      | .val lhs =>
          match right.reference with
          | .declined => .declined
          | .val rhs => coreSem operation.core lhs rhs

def smallWord (value : Int) : Option Word :=
  if Fits (2^63) value then some (BitVec.ofInt 64 value) else none

private theorem smallWord_exact {value : Int} {word : Word}
    (ready : smallWord value = some word) : word.toInt = value := by
  unfold smallWord at ready
  split at ready
  next range =>
    have equal := Option.some.inj ready
    rw [← equal]
    exact decode_in_range value range
  next => simp at ready

def WrittenTree.checked : WrittenTree → Nat → Option (Word × Nat)
  | _, 0 => none
  | .integer value, remaining + 1 => (smallWord value).map (·, remaining)
  | .application operation left right, remaining + 1 => do
      let (lhs, afterLeft) ← left.checked remaining
      let (rhs, afterRight) ← right.checked afterLeft
      match coreSem operation.core lhs.toInt rhs.toInt with
      | .declined => none
      | .val result => (smallWord result).map (·, afterRight)

theorem WrittenTree.checked_exact (tree : WrittenTree) (budget : Nat) (word : Word) (remaining : Nat)
    (ready : tree.checked budget = some (word, remaining)) : tree.reference = .val word.toInt := by
  induction tree generalizing budget word remaining with
  | integer value =>
    cases budget with
    | zero => simp [checked] at ready
    | succ previous =>
      cases fit : smallWord value with
      | none => simp [checked, fit] at ready
      | some observed =>
        simp only [checked, fit, Option.map_some, Option.some.injEq, Prod.mk.injEq] at ready
        have exactValue := smallWord_exact fit
        rw [← ready.1]
        simp [reference, exactValue]
  | application operation left right leftIH rightIH =>
    cases budget with
    | zero => simp [checked] at ready
    | succ previous =>
      cases checkLeft : left.checked previous with
      | none => simp [checked, checkLeft] at ready
      | some lhs =>
        obtain ⟨first, afterLeft⟩ := lhs
        cases checkRight : right.checked afterLeft with
        | none => simp [checked, checkLeft, checkRight] at ready
        | some rhs =>
          obtain ⟨second, afterRight⟩ := rhs
          have leftValue := leftIH previous first afterLeft checkLeft
          have rightValue := rightIH afterLeft second afterRight checkRight
          cases primitive : coreSem operation.core first.toInt second.toInt with
          | declined => simp [checked, checkLeft, checkRight, primitive] at ready
          | val value =>
            cases fit : smallWord value with
            | none => simp [checked, checkLeft, checkRight, primitive, fit] at ready
            | some observed =>
              simp [checked, checkLeft, checkRight, primitive, fit] at ready
              rw [← ready.1]
              simp [reference, leftValue, rightValue, primitive, smallWord_exact fit]

theorem WrittenTree.reached_number_answer (tree : WrittenTree) (space : Space) (word : Word)
    (budget remaining : Nat) (written : WrittenNumeric space tree.source)
    (ready : tree.checked budget = some (word, remaining)) :
    RuntimeTypePackagesRel space tree.source [publishedPackage (.symbol "Number")] ∧
      tree.reference = .val word.toInt :=
  ⟨written.packages, tree.checked_exact budget word remaining ready⟩

/-- The value port reads integers already delivered by operand evaluation. -/
def Operation.ready (operation : Operation) : List Atom → Option Outcome
  | [.grounded (.int left), .grounded (.int right)] => some (coreSem operation.core left right)
  | _ => none

theorem held_operand_can_complete (outer inner : Operation) (left middle right : WrittenTree)
    (space : Space) (word : Word) (budget remaining : Nat)
    (written : WrittenNumeric space (.application outer (.application inner left middle) right :
      WrittenTree).source)
    (checked : (.application outer (.application inner left middle) right : WrittenTree).checked budget =
      some (word, remaining)) :
    outer.ready [(.application inner left middle : WrittenTree).source, right.source] = none ∧
      RuntimeTypePackagesRel space (.application outer (.application inner left middle) right :
        WrittenTree).source [publishedPackage (.symbol "Number")] ∧
      (.application outer (.application inner left middle) right : WrittenTree).reference =
        .val word.toInt := by
  exact ⟨rfl, WrittenTree.reached_number_answer _ space word budget remaining written checked⟩

def WrittenTree.run (tree : WrittenTree) (budget : Nat) : Outcome :=
  match tree.checked budget with
  | none => tree.reference
  | some (word, _) => .val word.toInt

theorem WrittenTree.run_exact (tree : WrittenTree) (budget : Nat) : tree.run budget = tree.reference := by
  unfold run
  split
  · rfl
  · next word remaining ready => exact (tree.checked_exact budget word remaining ready).symm

private def floorControl : WrittenTree :=
  .application .remainder (.application .subtract (.integer 2) (.integer 5)) (.integer 5)

example : (floorControl.checked 5).map (fun (word, remaining) => (word.toInt, remaining)) = some (2, 0) := by
  decide +kernel

example : (.application .remainder floorControl (.integer 0) : WrittenTree).checked 7 = none := by
  decide +kernel

example : (.application .add (.integer (2^63 - 1)) (.integer 1) : WrittenTree).run 3 = .val (2^63) := by
  decide +kernel

end Mettapedia.Languages.MeTTa.HE.Spec.Type.Presentation.Exact.ClosedNumeric
