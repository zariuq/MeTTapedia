module

public import Mettapedia.GSLT.LanguageDef.ModuleSource.Commands

/-! Quoted variable and rule names retain punctuation and keywords. Their
spellings stay distinct from quoted constructor heads. -/


@[expose] public section

namespace Mettapedia.GSLT.LanguageDef.ModuleSource.QuotedVariableControls

open Mettapedia.OSLF.MeTTaIL.Syntax
open scoped Commands

#module_file "../../../../../../metta/gslt/module/controls/QuotedVariables.module"
#module_roundtrip QuotedVariables

theorem punctuation_preserved :
    Printer.pattern [] (.fvar "ml:environment") = "? \"ml:environment\"" := by
  rw [Printer.pattern_free]
  decide +kernel

theorem keyword_preserved :
    Printer.pattern [] (.fvar "by") = "? \"by\"" := by
  rw [Printer.pattern_free]
  decide +kernel

theorem constructor_and_variable_differ :
    Printer.pattern [] (.apply "ml:environment" []) ≠ Printer.pattern [] (.fvar "ml:environment") := by
  rw [Printer.pattern_nullary, Printer.pattern_free]
  decide +kernel

theorem punctuation_is_not_whitespace :
    Printer.pattern [] (.fvar "ml:environment") ≠ Printer.pattern [] (.fvar "ml environment") := by
  rw [Printer.pattern_free, Printer.pattern_free]
  decide +kernel

/-- A declared formal shadows the bare constructor spelling throughout a rule. -/
theorem nullary_respects_formals :
    let source : RewriteRule := ⟨"read", [("b1", .base "Bool")],
      [.congruence (.fvar "b1") (.apply "b1" [])],
      .apply "holds" [.fvar "b1", .apply "b1" []], .fvar "b1", none⟩
    source.resolveNullary ["b1"] = source := by decide +kernel

/-- An unshadowed name resolves to the declared constructor. -/
theorem nullary_resolves_without_formal :
    let source : RewriteRule := ⟨"read", [], [], .fvar "b1", .fvar "b1", none⟩
    (source.resolveNullary ["b1"]).left = .apply "b1" [] := by decide +kernel

theorem equation_nullary_respects_formals :
    let source : Equation := ⟨"law", [("b1", .base "Bool")], [], .fvar "b1", .apply "b1" [], none⟩
    source.resolveNullary ["b1"] = source := by decide +kernel

end Mettapedia.GSLT.LanguageDef.ModuleSource.QuotedVariableControls
