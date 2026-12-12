module

public import Mettapedia.GSLT.Control.AuthoredEvaluationStrategy
public import Mettapedia.GSLT.Control.AuthoredEvaluationExamples
import Init.Data.String.Lemmas.Pattern.TakeDrop.String
import all Init.Data.String.Legacy
import Std.Data.String.ToNat

/-! Checked readbacks of the example strategy documents. Only this proof
module needs to compute the legacy string splitter. A user of a readback
uses the equation, not the splitter's private implementation. -/

@[expose] public section

namespace Mettapedia.GSLT.Control.AuthoredEvaluation.Examples

private theorem startsWith_chars (value pat : String) :
    value.startsWith pat = List.isPrefixOf pat.toList value.toList := by
  apply Bool.eq_iff_iff.mpr
  exact String.startsWith_string_iff.trans List.isPrefixOf_iff_prefix.symm

attribute [local cbv_eval] startsWith_chars
private theorem trim_chars (s : String) (lo hi : Nat) :
    ((s.drop lo).dropEnd hi).toString =
      String.ofList ((s.toList.drop lo).take ((s.toList.drop lo).length - hi)) := by
  apply String.toList_injective
  simp

private theorem position_zero : "0".toNat? = some 0 := by
  rw [String.toNat?_eq_some_ofDigitChars (String.isNat_of_isDigit (by decide) (by simp)),
    Nat.ofDigitChars_eq_foldl]
  decide +kernel

private theorem position_one : "1".toNat? = some 1 := by
  rw [String.toNat?_eq_some_ofDigitChars (String.isNat_of_isDigit (by decide) (by simp)),
    Nat.ofDigitChars_eq_foldl]
  decide +kernel

attribute [local cbv_eval] trim_chars position_zero position_one

theorem read_fair : read "(evaluation (values \"Answer\"))" = .ok ⟨["Answer"], []⟩ := by
  decide_cbv

theorem read_scan :
    read "(evaluation (values \"Spin\" \"Answer\"))" = .ok ⟨["Spin", "Answer"], []⟩ := by
  decide_cbv

theorem read_by_value : read cbv = .ok ⟨["Lam", "Ok"], [⟨"App", [0, 1]⟩]⟩ := by
  decide_cbv

theorem read_by_name : read cbn = .ok ⟨["Lam", "Ok"], [⟨"App", [0]⟩]⟩ := by
  decide_cbv

theorem read_short_circuit : read short = .ok ⟨["True", "False", "Boom"], [⟨"And", [0]⟩]⟩ := by
  decide_cbv

theorem read_eager : read eager = .ok ⟨["True", "False", "Boom"], [⟨"And", [0, 1]⟩]⟩ := by
  decide_cbv

example : read "(evaluation (values \"Answer\") (values \"Answer\"))" =
    .error "repeated values declaration" := by
  decide_cbv

end Mettapedia.GSLT.Control.AuthoredEvaluation.Examples
