module

public import Mettapedia.GSLT.LanguageDef.ScopedBindingElaboration
public import Mettapedia.OSLF.MeTTaIL.GeneralRuleBindingInference
public import Mettapedia.GSLT.LanguageDef.ModuleSource.Commands

/-!
# Binder labels in an authored module

The scoped-premise control module writes its binders with labels (`^x.body`), and its reader keeps
them for printing. A label is presentation data: general binding inference finds a binding plan for
each of the module's five rules, and the typed reader reads the left side, the right side and both
endpoints of every scoped premise of each, with the binders' labels erased. A rule that puts a
plain variable where the declaration has a binder is refused by grammar inference and by the typed
reader.
-/

@[expose] public section

set_option autoImplicit false

open Mettapedia.GSLT.LanguageDef.ModuleSource.Commands
#module_file "../../../../../metta/gslt/module/controls/ScopedPremises.module"

namespace Mettapedia.GSLT.LanguageDef.ScopedPremiseLabelsControls

open Mettapedia.OSLF.MeTTaIL Syntax
open Mettapedia.GSLT.LanguageDef.BindingSyntax.ScopedElaboration.SchemaElaboration

/-- The module's language as read, binder labels included. -/
def authored : LanguageDef.Source := ScopedPremiseReader.language.toOption.getD (LanguageDef.Source.empty "")

/-- Each rule of a language with the binding plan that general inference finds for it. -/
def planned (language : LanguageDef.Source) : LanguageDef.Source :=
  { language with «rewrites» := language.rewrites.map fun rule =>
      match GeneralRuleBindingInference.compile? language rule with
      | some plan => plan.elaborate rule
      | none => rule }

/-- The typed reader reads the left side, the right side and both endpoints of every scoped premise. -/
def typedRead (language : LanguageDef.Source) (n : Fin language.rewrites.length) (sort : TypeExpr) : Bool :=
  (elaborateAuthoredSchema? language n .left sort).isSome &&
    (elaborateAuthoredOutput? language n .right sort).isSome &&
    ((language.rewrites.get n).premises.zipIdx).all fun (premise, index) =>
      match premise with
      | .scopedStep step =>
          (elaborateAuthoredOutput? language n (.premise index 0 0) step.resultType).isSome &&
            (elaborateAuthoredOutput? language n (.premise index 0 1) step.resultType).isSome
      | _ => false

/-- The reader keeps the authored labels. -/
theorem labels_kept :
    (authored.rewrites.find? (·.name == "ReadNested")).map (·.left) =
      some (.apply "Box" [.lambda (some "x") (.apply "Keep" [.lambda (some "y") (.apply "Touch" [.bvar 0])])]) := by
  decide +kernel

/-- The module has its five rules. -/
theorem five_rules :
    authored.rewrites.map (·.name) = ["TouchKey", "ReadBody", "ReadPart", "ReadNested", "VerifyReply"] := by
  decide +kernel

/-- Positive control: general binding inference finds a plan for every rule. -/
theorem every_rule_planned :
    authored.rewrites.all (fun rule => (GeneralRuleBindingInference.compile? authored rule).isSome) = true := by
  decide +kernel

/-- Positive control: the typed reader reads every rule, its premises included. -/
theorem every_rule_typed :
    (List.finRange (planned authored).rewrites.length).all
      (fun n => typedRead (planned authored) n (.base "Term")) = true := by
  decide +kernel

/-- `ReadBody` with its binder dropped: the box's argument is a plain variable where the declaration
has a binder. -/
def unbound : LanguageDef.Source :=
  { authored with «rewrites» := authored.rewrites.map fun rule =>
      if rule.name == "ReadBody" then { rule with left := .apply "Box" [.fvar "body"] } else rule }

/-- Negative control: the binder's shape is still read; a missing binder is refused by grammar
inference and by the typed reader. -/
theorem missing_binder_refused :
    (unbound.rewrites.find? (·.name == "ReadBody")).map
        (fun rule => (GeneralRuleBindingGrammar.infer? unbound rule).isSome) = some false ∧
      (List.finRange (planned unbound).rewrites.length).all
        (fun n => typedRead (planned unbound) n (.base "Term")) = false := by
  decide +kernel

end Mettapedia.GSLT.LanguageDef.ScopedPremiseLabelsControls
