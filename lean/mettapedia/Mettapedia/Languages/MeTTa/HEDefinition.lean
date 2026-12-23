module

public import Mettapedia.GSLT.LanguageDef.ModuleSource.Loader
public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.ModuleReading.Receipts
public meta import Lean.Elab.Command
public import Mettapedia.Languages.MeTTa.HE.EvalSpec

/-!
# The definition of HE, read from its module files

`HE.module` and the modules it imports are read as CeTTa reads them; no rule is copied here.  Every rule is a rule of
`ModuleReading` (constructor terms, calls and relation queries): its left side applies a judgment, and its right side
and the sources of its calls hold no variable that the left side and the premises before them leave open
(`RangeRestricted`).  `ModuleReading.Derives` therefore gives the definition its meaning: the replies that the
judgments `initial`, `load` and `ask` derive for a program.  `receipt_sound`: a receipt of a run that the checker
`Receipts.replay` accepts proves that the reply is one of them.

That every queried relation is a test (`QueriesBound`) does not hold: a rule of addition reads the sum from the
relation `int-add`.

The rules carry the names of the constructors of the relations of `HE.EvalSpec`; `not_stated` lists the constructors
without a rule of their name.
-/

@[expose] public section

set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 16000000

namespace Mettapedia.Languages.MeTTa.HEDefinition

open Mettapedia.OSLF.MeTTaIL.Syntax (RewriteRule Pattern)
open Mettapedia.GSLT.LanguageDef.ModuleSource (Block Expr)
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.ModuleReading
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.ModuleReading.SourceBridge

namespace Source
open scoped Mettapedia.GSLT.LanguageDef.ModuleSource.Commands
#module_tree "../../../../../metta/gslt/module/definitions/HE.module" as Read
end Source

/-- The rules written in the blocks of a theory's body. -/
def blockRules : Expr → List RewriteRule
  | .extend none blocks => blocks.flatMap fun | .rewrites written => written | _ => []
  | .extend (some base) blocks => blockRules base ++ blocks.flatMap fun | .rewrites written => written | _ => []
  | _ => []

/-- The rules written in a module file. -/
def written (m : Mettapedia.GSLT.LanguageDef.ModuleSource.Module) : List RewriteRule :=
  m.theories.flatMap fun theory => blockRules theory.body

/-- The rules of the definition: those of its file and of the files it imports. -/
def rules : List RewriteRule :=
  written Source.Programs.module ++ written Source.Matching.module ++ written Source.HENames.module ++ written Source.HE.module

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

/-! ## Names -/

/-- The names of an inductive type's constructors. -/
elab "constructors_of% " type:ident : term => do
  let name ← Lean.Elab.realizeGlobalConstNoOverloadWithInfo type
  let .inductInfo info ← Lean.getConstInfo name | throwError "{name} is no inductive type"
  return Lean.toExpr (info.ctors.map Lean.Name.getString!)

/-- The names of the rules whose left side applies `judgment`. -/
def ruleNames (judgment : String) : List String :=
  (rules.filter fun rule => match rule.left with | .apply head _ => head == judgment | _ => false).map (·.name)

/-- A rule states the constructor `name`: it carries the name, the name with the kind of atom it is for, or, for the
relation `InterpretTuple`, the name after `tuple.`. -/
def states (name : String) : Bool :=
  [name, name ++ ".symbol", "tuple." ++ name].any (rules.map (·.name)).contains

/-- The constructors of `EvalSpec` that no rule carries the name of: a tuple of one atom is an atom before the empty
tuple here, an incorrect argument has the result of `grounded_no_reduce`, `switch-minimal` is left open, and
`empty_results` needs a match that binds a variable of the call. -/
theorem not_stated :
    (constructors_of% HE.EvalAtom ++ constructors_of% HE.InterpretExpression ++
      constructors_of% HE.InterpretFunction ++ constructors_of% HE.InterpretArgs ++
      constructors_of% HE.InterpretTuple ++ constructors_of% HE.MettaCall ++
      constructors_of% HE.OrdinaryCallReturnRel).filter (fun name => !states name) =
      ["singleton", "singleton_error", "tail_error", "switch_minimal_result", "switch_minimal_bad_shape",
        "grounded_incorrect_arg", "empty_results"] := by
  decide +kernel

end Mettapedia.Languages.MeTTa.HEDefinition
