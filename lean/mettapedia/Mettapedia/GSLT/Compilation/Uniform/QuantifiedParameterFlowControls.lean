module

public import Mettapedia.GSLT.Compilation.Uniform.PremiseVariableControls
public meta import Mettapedia.GSLT.Compilation.Uniform.PremiseVariableControls
public import Mettapedia.OSLF.MeTTaIL.GeneralPremiseAdmission
public meta import Mettapedia.OSLF.MeTTaIL.GeneralPremiseAdmission
public import Mettapedia.OSLF.MeTTaIL.CoreLanguageDef
import all Batteries.Data.Except

/-!
# Controls: a quantified parameter in the premise flow of the general executor

`Witnessed` steps `Check(h, L)` to `Done(h)` when `next(x, w)` for every element `x` of `L`. In the sorted theory the
parameter `x` is local to its premise: the premises are typed over the declared variables less the quantified
parameters (`SortedRewriting.premiseContext`), the body with `x` at the element sort of `L`
(`SortedRewriting.PremiseTyping.forAll`), and the row as sort inference writes it declares `h`, `L` and `w` only. It
is well-formed (`PremiseVariableControls.witnessing_wellFormed`), and the sort inference gives it exactly its
declarations (`witnessed_inferred`).

The premise flow of the general executor (`GeneralPremise.premiseFlow`) admits a universal premise only when the
rule declares its parameter at the element sort with no dependencies. That is the executor's own reading of a
quantified parameter: the executor types the binding of the parameter, at each element, by the rule's declaration and
binding specification (`ConditionalEquationExecution.AssignmentTyped`, `GeneralPremise.TypedAssignment.bindParameter`).
So the flow refuses the row as the sort inference writes it, and admits its core, which declares the parameter at the
element sort with no dependencies (`CoreReduction.coreAt`).
-/


@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Uniform.QuantifiedParameterFlowControls

open Mettapedia.OSLF.MeTTaIL.Syntax
open Mettapedia.OSLF.MeTTaIL.GeneralPremise (ProviderSnapshot rulePremisesAdmitted)
open Mettapedia.OSLF.MeTTaIL.GeneralRuleBindingInference (inferredSpec)
open Mettapedia.OSLF.MeTTaIL.CoreReduction (reduceRewrite canonicalGrammar)
open PremiseVariableControls (witnessed witnessing pSort bagSort)

/-- **The sort inference keeps `x` local**: it gives the row its declarations, `x` among none of them. -/
theorem witnessed_inferred :
    Mettapedia.GSLT.LanguageDef.SchemaSortInference.inferRuleTypeContext witnessing PremiseVariableControls.signatures
      witnessed = .ok [("h", pSort), ("L", bagSort), ("w", pSort)] := by
  decide +kernel

/-- `next` reads its first argument and binds its second. -/
def provider : ProviderSnapshot where
  signatures := [⟨"next", [pSort, pSort], [.input, .output]⟩]
  rows := []

-- The premise flow refuses the row as sort inference writes it: `x` has no declaration.
#guard !rulePremisesAdmitted witnessing provider witnessed (inferredSpec witnessed)

/-- The core of `Witnessed`. -/
def core : Option RewriteRule := (reduceRewrite (canonicalGrammar witnessing) witnessed).toOption

-- The core declares `x` at the element sort of `L`, with no dependencies.
#guard core.map (·.typeContext) == some [("h", pSort), ("L", bagSort), ("w", pSort), ("x", pSort)]
#guard (core.bind (·.bindings)).map (·.dependencies) == some [("h", []), ("L", []), ("w", []), ("x", [])]

-- The premise flow admits the core.
#guard match core with
  | some rule => match rule.bindings with
    | some spec => rulePremisesAdmitted witnessing provider rule spec
    | none => false
  | none => false

end Mettapedia.GSLT.Compilation.Uniform.QuantifiedParameterFlowControls
