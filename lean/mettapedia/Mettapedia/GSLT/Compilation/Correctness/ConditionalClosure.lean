module

public import Mettapedia.GSLT.Compilation.Correctness.ConditionalCalls

/-!
# A library of rewrites and conditional laws

Each rewrite has a vector of premise ports. The two sides of an
equation share its conditions and keep both orientations under a
single law occurrence. The input reading is the same at every port.
The declaration contains neither a bound on proof depth nor an
ordering of conversion, matching and evaluation choices.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.ConditionalClosure

open Mettapedia.OSLF.MeTTaIL Syntax ReferenceStep
open Mettapedia.GSLT.LanguageDef.EquationSemantics (DerivedInstance)
open ScopedPremiseCorrespondence
open PathsModulo (Library)
open ScopedEquationExecution (Orientation orientedRule)
open EquationFirings (Reading declareWith)

variable (input : Inputs) (env : Engine.RelationEnv) (lang : LanguageDef.Source)

def compile : Library lang.rewrites.length :=
  ⟨RequestInputs.translate input env lang, lang.equations.map (declareWith input), DerivedInstance lang⟩

theorem fixed_inputs : compile .literal env lang = PathsModulo.compile env lang := by
  simp only [compile, RequestInputs.fixed, PathsModulo.compile, EquationFirings.declare]

theorem one_law_per_equation :
    (compile input env lang).laws.length = lang.equations.length := List.length_map _

theorem one_rule_per_rewrite (i : Fin lang.rewrites.length) :
    (compile input env lang).image.rules.get i = RequestInputs.encode input (lang.rewrites.get i) :=
  RequestInputs.rule_at input env lang i

/-- The selected orientation can be recovered by index even if two
equations have the same endpoints. -/
theorem law_at (i : Fin lang.equations.length) (dir : Orientation) :
    ((compile input env lang).laws[i.val]?).map (·.atSide dir) =
      some (EquationFirings.orient (lang.equations.get i) dir input) := by
  simp [compile, i.isLt, EquationFirings.atSide_declareWith]

/-- At fixed inputs, stability of the first layer characterizes exactly
when the one-pass computation gives the full equality. -/
theorem one_pass_iff :
    EquationClosure.equality .literal env lang = OnePass.equivalentSetoid env lang ↔
      EquationClosure.Below (EquationClosure.generate .literal env lang
        (OnePass.equivalentSetoid env lang)) (OnePass.equivalentSetoid env lang) := by
  rw [← first_layer, EquationClosure.one_pass]

#print axioms fixed_inputs
#print axioms law_at
#print axioms one_pass_iff

end Mettapedia.GSLT.Compilation.Correctness.ConditionalClosure
