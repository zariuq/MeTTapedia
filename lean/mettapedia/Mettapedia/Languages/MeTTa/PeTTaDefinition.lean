module

public import Mettapedia.GSLT.LanguageDef.ModuleSource.Loader
public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.ModuleReading.Receipts
public meta import Lean.Elab.Command
public import Mettapedia.Languages.MeTTa.PeTTa.EagerDFS

/-!
# The definition of PeTTa, read from its module files

`PeTTa.module` and the modules it imports are read as CeTTa reads them; no rule is copied here.  Every rule is a rule of
`ModuleReading` (constructor terms, calls and relation queries): its left side applies a judgment, and its right side
and the sources of its calls hold no variable that the left side and the premises before them leave open
(`RangeRestricted`).  `ModuleReading.Derives` therefore gives the definition its meaning: the replies that the
judgments `initial`, `load` and `ask` derive for a program.  `receipt_sound`: a receipt of a run that the checker
`Receipts.replay` accepts proves that the reply is one of them.

That every queried relation is a test (`QueriesBound`) does not hold: a rule of addition reads the sum from the
relation `int-add`.

The rules of the judgments `LocalTransition` and `Transition` are, name for name, the constructors of the two relations of
`PeTTa.EagerDFS`, and four more: three where a match or a collapse is left open, and the end of a run.
-/

@[expose] public section

set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 16000000

namespace Mettapedia.Languages.MeTTa.PeTTaDefinition

open Mettapedia.OSLF.MeTTaIL.Syntax (RewriteRule Pattern)
open Mettapedia.GSLT.LanguageDef.ModuleSource (Block Expr)
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.ModuleReading
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.ModuleReading.SourceBridge

namespace Source
open scoped Mettapedia.GSLT.LanguageDef.ModuleSource.Commands
#module_tree "../../../../../metta/gslt/module/definitions/PeTTaText.module" as Read
end Source

/-- The rules written in the blocks of a theory's body. -/
def blockRules : Expr → List RewriteRule
  | .extend none blocks => blocks.flatMap fun | .rewrites written => written | _ => []
  | .extend (some base) blocks => blockRules base ++ blocks.flatMap fun | .rewrites written => written | _ => []
  | _ => []

/-- The rules written in a module file. -/
def written (m : Mettapedia.GSLT.LanguageDef.ModuleSource.Module) : List RewriteRule :=
  m.theories.flatMap fun theory => blockRules theory.body

/-- Both definitions use the same evaluator. Each adds just its own
rules for the availability and meaning of library operations. -/
def coreRules : List RewriteRule :=
  written Source.Programs.module ++ written Source.Matching.module ++ written Source.PeTTaNames.module ++
    Source.PeTTa.module.theories.flatMap fun t =>
      if t.name == "Definition" then [] else blockRules t.body

def rules : List RewriteRule :=
  coreRules ++ Source.PeTTa.module.theories.flatMap fun t =>
    if t.name == "Definition" then blockRules t.body else []

def textRules : List RewriteRule := coreRules ++ written Source.PeTTaText.module

theorem rules_valid : allRulesValidBool rules = true := by decide +kernel

theorem rules_apply_judgments : ∀ i : Fin rules.length, termHead? (rowRule rules i).lhs ≠ none :=
  allAppLhs_of_bool (by decide +kernel)

theorem rules_rangeRestricted : ∀ i : Fin rules.length, RangeRestricted (rowRule rules i) :=
  allRangeRestricted_of_bool (by decide +kernel)

/-- **A receipt is a proof**: what the checker gives for a call along a receipt, the definition derives. -/
theorem receipt_sound {fuel : ℕ} {call value : Receipts.Closed} {events rest : List ℕ}
    (accepted : Receipts.replay rules.toArray fuel call events = some (value, rest)) :
    Derives (rowRule rules) Receipts.Facts call.term value.term :=
  Receipts.receipt_sound rules_valid accepted

theorem textRules_valid : allRulesValidBool textRules = true := by decide +kernel

theorem textRules_rangeRestricted : ∀ i : Fin textRules.length, RangeRestricted (rowRule textRules i) :=
  allRangeRestricted_of_bool (by decide +kernel)

theorem text_receipt_sound {fuel : ℕ} {call value : Receipts.Closed} {events rest : List ℕ}
    (accepted : Receipts.replay textRules.toArray fuel call events = some (value, rest)) :
    Derives (rowRule textRules) Receipts.Facts call.term value.term :=
  Receipts.receipt_sound textRules_valid accepted

/-! ## Names -/

/-- The names of an inductive type's constructors. -/
elab "constructors_of% " type:ident : term => do
  let name ← Lean.Elab.realizeGlobalConstNoOverloadWithInfo type
  let .inductInfo info ← Lean.getConstInfo name | throwError "{name} is no inductive type"
  return Lean.toExpr (info.ctors.map Lean.Name.getString!)

/-- The names of the rules whose left side applies `judgment`. -/
def ruleNames (judgment : String) : List String :=
  (rules.filter fun rule => match rule.left with | .apply head _ => head == judgment | _ => false).map (·.name)

/-- Every constructor of Lean's depth-first relation is the name of a rule of the file; the two rules beside them say
where a match is left open. -/
theorem localTransition_names :
    (constructors_of% PeTTa.EagerDFS.LocalTransition).all (ruleNames "LocalTransition").contains = true ∧
      (ruleNames "LocalTransition").filter (fun name => !(constructors_of% PeTTa.EagerDFS.LocalTransition).contains name) =
        ["bind_open", "case_open"] := by
  decide +kernel

theorem transition_names :
    (constructors_of% PeTTa.EagerDFS.Transition).all (ruleNames "Transition").contains = true ∧
      (ruleNames "Transition").filter (fun name => !(constructors_of% PeTTa.EagerDFS.Transition).contains name) =
        ["collapse_open", "complete"] := by
  decide +kernel

end Mettapedia.Languages.MeTTa.PeTTaDefinition
