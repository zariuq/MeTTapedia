module

public import Mettapedia.GSLT.LanguageDef.DeterministicEquations.Computation

/-!
# Constructor evaluation with no host primitives

An undefined ordinary head remains a constructor after its operands are
evaluated in order. A program equation can claim the head and then selects
the applicable computation instead.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.LanguageDef.DeterministicEquations

def constructorHost : Host := ⟨fun _ _ => .unhandled⟩

theorem Evaluates.constructorNode {program : Program} {environment : Env} {head : String}
    {arguments values : List Term}
    (undefined : program.defines head = false)
    (ordinary : ¬ Special head arguments)
    (children : List.Forall₂ (Evaluates program constructorHost environment) arguments values) :
    Evaluates program constructorHost environment (.expr (.sym head :: arguments))
      (.expr (.sym head :: values)) :=
  Evaluates.call ordinary children (Applies.constructor undefined rfl)

theorem Evaluates.node1 {program : Program} {environment : Env} {head : String} {first firstValue : Term}
    (undefined : program.defines head = false) (ordinary : ¬ Special head [first])
    (one : Evaluates program constructorHost environment first firstValue) :
    Evaluates program constructorHost environment (.expr [.sym head, first]) (.expr [.sym head, firstValue]) :=
  Evaluates.constructorNode undefined ordinary (.cons one .nil)

theorem Evaluates.node2 {program : Program} {environment : Env} {head : String} {first second firstValue secondValue : Term}
    (undefined : program.defines head = false) (ordinary : ¬ Special head [first, second])
    (one : Evaluates program constructorHost environment first firstValue)
    (two : Evaluates program constructorHost environment second secondValue) :
    Evaluates program constructorHost environment (.expr [.sym head, first, second])
      (.expr [.sym head, firstValue, secondValue]) :=
  Evaluates.constructorNode undefined ordinary (.cons one (.cons two .nil))

theorem Evaluates.node3 {program : Program} {environment : Env} {head : String}
    {first second third firstValue secondValue thirdValue : Term}
    (undefined : program.defines head = false) (ordinary : ¬ Special head [first, second, third])
    (one : Evaluates program constructorHost environment first firstValue)
    (two : Evaluates program constructorHost environment second secondValue)
    (three : Evaluates program constructorHost environment third thirdValue) :
    Evaluates program constructorHost environment (.expr [.sym head, first, second, third])
      (.expr [.sym head, firstValue, secondValue, thirdValue]) :=
  Evaluates.constructorNode undefined ordinary (.cons one (.cons two (.cons three .nil)))

theorem Evaluates.node4 {program : Program} {environment : Env} {head : String}
    {first second third fourth firstValue secondValue thirdValue fourthValue : Term}
    (undefined : program.defines head = false) (ordinary : ¬ Special head [first, second, third, fourth])
    (one : Evaluates program constructorHost environment first firstValue)
    (two : Evaluates program constructorHost environment second secondValue)
    (three : Evaluates program constructorHost environment third thirdValue)
    (four : Evaluates program constructorHost environment fourth fourthValue) :
    Evaluates program constructorHost environment (.expr [.sym head, first, second, third, fourth])
      (.expr [.sym head, firstValue, secondValue, thirdValue, fourthValue]) :=
  Evaluates.constructorNode undefined ordinary (.cons one (.cons two (.cons three (.cons four .nil))))

private def chooseProgram : Program :=
  [⟨"choose-equation", "choose", [.var "x"], .var "x"⟩]

private theorem choose_computes :
    Applies chooseProgram constructorHost "choose" [.sym "value"] (.sym "value") :=
  Applies.equation (equation := chooseProgram[0]) (environment := [("x", .sym "value")])
    (by rfl) (by rfl) (Evaluates.variable (by rfl))

example :
    ¬ Applies chooseProgram constructorHost "choose" [.sym "value"]
      (.expr [.sym "choose", .sym "value"]) := by
  intro constructorResult
  exact Term.noConfusion (Applies.deterministic choose_computes constructorResult)

end Mettapedia.GSLT.LanguageDef.DeterministicEquations
