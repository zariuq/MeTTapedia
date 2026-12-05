import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.ComputedConditions.Incremental

/-! # Edits to a finite tcalc program with relation premises -/

namespace Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.ComputedConditions.Incremental.Controls

open NamesOnTheStep (Expr)
open Presentation.Schematic (toTerm)
open Mettapedia.Machines.ReadOnlyQuery

private def subject := Expr.sym 4
private def other := Expr.sym 90

private def rule (s : Expr) (port : Nat) : Executable.Schema :=
  ⟨toTerm s, [⟨.var 0, port, [toTerm s]⟩], .var 0⟩

private def initial : World where
  order := [0, 1]
  lookup
    | 0 => some (rule subject 0)
    | 1 => some (rule subject 1)
    | _ => none
  builtins
    | 1, [_] => [.sym 5, .sym 6]
    | _, _ => []

private def add (s : Expr) (port : Nat) : World :=
  {initial with order := initial.order ++ [2],
                lookup := fun id => if id = 2 then some (rule s port) else initial.lookup id}

private def receipt := certify initial subject

theorem exact_reads_include_the_empty_answer :
    receipt.observation.reads =
      [(.candidates subject, .ids [0, 1]), (.declaration 0, .rule (some (rule subject 0))),
       (.relation 0 [subject], .answers []), (.declaration 1, .rule (some (rule subject 1))),
       (.relation 1 [subject], .answers [.sym 5, .sym 6])] := by decide_cbv

theorem unrelated_rule_reuses_both_answers :
    reuse? receipt (add other 1) = some [.sym 5, .sym 6] := by decide_cbv

/-- A new rule may contribute no successor. The complete candidate read still changes. -/
theorem unseen_matching_rule_invalidates_even_without_a_firing :
    reuse? receipt (add subject 0) = none ∧
      (certify (add subject 0) subject).observation.answer = [.sym 5, .sym 6] := by decide_cbv

theorem new_matching_rule_changes_the_full_result :
    reuse? receipt (add subject 1) = none ∧
      Executable.successors initial.builtins ((add subject 1).order.filterMap (add subject 1).lookup) subject =
        [.sym 5, .sym 6, .sym 5, .sym 6] := by decide_cbv

theorem absence_and_duplicate_reads_invalidate :
    reuse? (certify initial other) (add other 1) = none ∧
    reuse? receipt {initial with order := [0, 1, 1]} = none ∧
    reuse? receipt {initial with order := [0]} = none := by decide_cbv

theorem separately_read_declaration_and_relation_invalidate :
    reuse? receipt {initial with lookup := fun id => if id = 0 then some (rule subject 1) else initial.lookup id} = none ∧
    reuse? receipt {initial with builtins := fun n args => if n = 0 then [.sym 8] else initial.builtins n args} = none :=
  by decide_cbv

end Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.ComputedConditions.Incremental.Controls
