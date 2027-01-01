module

public import Mettapedia.GSLT.Control.StrategyModule
public meta import Mettapedia.GSLT.Control.StrategyModule
public import Mettapedia.GSLT.LanguageDef.ModuleSource.TheoryCommands
public import Mettapedia.GSLT.LanguageDef.ModuleSource.StaticApplicationControls
public meta import Mettapedia.GSLT.LanguageDef.ModuleSource.StaticApplicationControls
public import Mettapedia.GSLT.LanguageDef.ModuleSource.JoinedTheories
public import Mettapedia.GSLT.LanguageDef.ModuleSource.Loader
public meta import Mettapedia.GSLT.LanguageDef.ModuleSource.Loader

/-!
# One jar, two red proofs and a choice of questions

A caller can supply a jar and ask for colours, or supply a colour
and ask for jars. The theory has the same three rules in either case.
The spelling `Look` also names an evaluator in this file.
-/

@[expose] public section
set_option autoImplicit false

namespace Mettapedia.GSLT.Control.StrategyLayer.DrawsExample

open Mettapedia.GSLT.LanguageDef.ModuleSource
open AuthoredEvaluation AuthoredEvaluation.Named
open scoped Commands Judgments

#judgment_module_file "../../../../../metta/gslt/tests/module/Draws.module"
#module_roundtrip Draws

#guard ((Draws.judgments.lookup "Jar").map fun b => b.inferences.map (·.name)) ==
  some ["Ruby","Rose","Sky"]

-- A negative premise is a separate question, even with a first-answer plan.
#guard ((Draws.judgments.lookup "Other").map fun b => b.inferences.map (·.premises)) ==
  some (List.replicate 2 [.call ⟨"not:colour",[.fvar "j"]⟩])

def plan (key : String) (target : Option String := none) : Option QuestionPlan := do
  let d ← (installModule [] Draws.document target).toOption
  (search d key).toOption

#guard (plan "Look").map (·.inputs) == some [⟨"colour",[some "jar",none]⟩]
#guard (plan "Back").map (·.inputs) == some [⟨"colour",[none,some "shade"]⟩]
#guard ((plan "Back").bind fun p => p.rows.lookup (some "Ruby")) == some [.units 7]
#guard ((plan "Look").bind fun p => GivenAnswers.wanted p "colour") == some .all
#guard ((plan "One").bind fun p => GivenAnswers.wanted p "colour") == some .first
#guard ((plan "Look" (some "Other")).bind fun p => GivenAnswers.wanted p "colour") == some .first
#guard (plan "Back" (some "Other")).isNone
#guard (plan "Look" (some "Missing")).isNone
#guard ((installModule [] Draws.document).toOption.map
  fun d => ((evaluation d "Look").isOk,(evaluation d "One").isOk,catalogue d.extension)) ==
    some (true,false,[])

namespace Parameterized
#module_file "../../../../../metta/gslt/tests/module/Draws.module"
#guard Draws.language.isOk
#guard Draws.strategies == DrawsExample.Draws.strategies
end Parameterized

#module_theory "../../../../../metta/gslt/tests/module/Draws.module" Other
#joined_theory "../../../../../metta/gslt/tests/module/Draws.module" Jar
#guard Other.language.isOk && Jar.language.isOk
#guard Other.strategies == Draws.strategies && Jar.strategies == Draws.strategies

/-! A qualified import supplies rules. Only the local declarations are
available to the new caller, even when both documents choose Lambda. -/

#module_tree "../../../../../metta/gslt/examples/evaluation/ImportedStrategies.module" as Imported

#guard (do
  let d ← (installModule Imported.library Imported.document).toOption
  return (d.base.name, (evaluation d "ImportedCBN").isOk, (evaluation d "ByName").isOk)) ==
    some ("base.Lambda",true,false)

#guard (do
  let d ← (installModule [] LocalStrategies.document).toOption
  return StrategyRoles.select d.base.language .evaluation (blocks d.extension) d.base.name "Twice") ==
    some (.error (.ambiguous "Lambda" "Twice" 2))

/-! Each comparison draws on two checked theories. Only the conversion
entry may determine the order in which definitions are unfolded. -/

#module_tree "../../../../../metta/gslt/examples/evaluation/PairsConversion.module" as Pairs
#module_tree "../../../../../metta/gslt/examples/evaluation/MegalodonConversion.module" as Implications

private def order (doc : Document) := do
  let compute ← (installModule [] doc (some "Computation")).toOption
  let convert ← (installModule [] doc (some "Conversion")).toOption
  let comparison ← (compareUsing convert compute "WeakHead" "Lazily" (fun _ => [])).toOption
  return (comparison.first,(evaluation convert "Lazily").isOk)

#guard order Pairs.document == some (.earlier,false)
#guard order Implications.document == some (.later,false)

/-! A choice of field order does not decide whether a theory can be
supplied as an argument. The inclusion policy is a separate input. -/

private def runWith (argument : String) (policy : ApplicationPolicy) : Bool := Id.run do
  let src := StaticApplication.Controls.InterfaceExample.module
  let entry := some (["NeedsBehavior"], [Expr.apply [argument] []])
  let step := StrategyBlock.structural "Step" "NeedsBehavior" []
    (.words .normalForm [("Mark",[.root])])
  let doc : Document := ⟨{ src with entry }, [step]⟩
  let .ok d := installModule [] doc (policy := policy) | return false
  return (evaluation d "Step").isOk

#guard runWith "Behavior" .nominal
#guard !runWith "More" .nominal
#guard !runWith "More" .staticInclusion
#guard runWith "More" .positiveInclusion
#guard !runWith "Changed" .positiveInclusion

end Mettapedia.GSLT.Control.StrategyLayer.DrawsExample
