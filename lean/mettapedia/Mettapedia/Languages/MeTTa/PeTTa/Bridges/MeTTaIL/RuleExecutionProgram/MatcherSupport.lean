module

public import Mettapedia.Languages.MeTTa.PeTTa.Bridges.MeTTaIL.RuleExecutionProgram
import Init.Data.String.Lemmas.Pattern.TakeDrop.String

/-!
# Structural support for calls to matcher operations

An automata head lies outside the rule and premise namespaces. A call whose
arguments are variables need not inspect the captured values to certify its
membership in the matcher's retained program fragment.
-/

@[expose] public section

namespace Mettapedia.Languages.MeTTa.PeTTa.Bridges.MeTTaIL.RuleExecutionProgram

open Mettapedia.Languages.MeTTa.OSLFCore (Atom)
open Mettapedia.Languages.MeTTa.PeTTa.Eval

private theorem automataHead_ne {name other : String}
    (different : other.toList.head? ≠ some 'g') : "gslt:automata:" ++ name ≠ other := by
  intro same
  have first := congrArg (fun s : String => s.toList.head?) same
  rw [String.toList_append] at first
  exact different first.symm

/-- Automata operations are inherited by the matcher, independently of their suffix. -/
theorem matcherHead_automata (name : String) : matcherHead ("gslt:automata:" ++ name) = true := by
  have noRule : ("gslt:automata:" ++ name).startsWith "gslt:rule:" = false := by
    rw [String.startsWith_string_eq_false_iff]
    rintro ⟨suffix, same⟩
    have mismatch := congrArg (fun chars : List Char => chars[5]?) same
    rw [String.toList_append] at mismatch
    change some 'r' = some 'a' at mismatch
    cases mismatch
  have noPremise : ("gslt:automata:" ++ name).startsWith "gslt:premise:" = false := by
    rw [String.startsWith_string_eq_false_iff]
    rintro ⟨suffix, same⟩
    have mismatch := congrArg (fun chars : List Char => chars[5]?) same
    rw [String.toList_append] at mismatch
    change some 'p' = some 'a' at mismatch
    cases mismatch
  have noEval : "gslt:automata:" ++ name ≠ "eval" := automataHead_ne (by decide)
  simp [matcherHead, noEval, noRule, noPremise]

/-- A matcher call with variable arguments reads no additional authored heads. -/
theorem matcherCall_supported (name : String) (arguments : List String) :
    codeWithin matcherHead (.expression (.symbol ("gslt:automata:" ++ name) :: arguments.map Atom.var)) = true := by
  have noEval : "gslt:automata:" ++ name ≠ "eval" := automataHead_ne (by decide)
  have noUnique : "gslt:automata:" ++ name ≠ "unique" := automataHead_ne (by decide)
  have argumentSupport : atomsWithin matcherHead (arguments.map Atom.var) = true := by
    induction arguments with
    | nil => rfl
    | cons argument rest ih => simpa only [List.map_cons, atomsWithin, codeWithin, Bool.true_and] using ih
  simp [codeWithin, expressionHeadWithin, matcherHead_automata, noEval, noUnique, atomsWithin, argumentSupport]

end Mettapedia.Languages.MeTTa.PeTTa.Bridges.MeTTaIL.RuleExecutionProgram
