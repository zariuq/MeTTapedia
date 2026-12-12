module

public import Mettapedia.GSLT.Compilation.ErlangOperandMachine
import all Mettapedia.GSLT.Compilation.ErlangOperandMachine
public import Batteries.Tactic.OpenPrivate

/-! # Operand-return evidence for the real subtraction arena

Both literal instructions return a single lexical value at any pending
continuation. They supply the child evidence of the general traversal law.
-/

@[expose] public section

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 6000000
namespace Mettapedia.GSLT.Compilation.ErlangOperandMachine.Controls
open Mettapedia.OSLF.MeTTaIL.Syntax
open Mettapedia.Languages.Erlang
open Mettapedia.Languages.Erlang.OperandEvaluationOrder (Order)
open Mettapedia.GSLT.LanguageDef.ModuleFormat
open Mettapedia.OSLF.MeTTaIL.ContextualStep
open Mettapedia.OSLF.MeTTaIL.Match (Bindings applyBindings)
open private instance_step checkRow from Mettapedia.GSLT.Compilation.ErlangOperandMachine
protected abbrev app (name : String) (args : List Pattern := []) : Pattern := .apply name args

open OperandEvaluationOrder.Controls (independent)
open ErlangCompilation (compileInstruction code literal)

def prepared : ErlangCompilation.Prepared := ⟨independent,0,{ErlangCompilation.baseLanguage with
  name := "ErlangIndexedMachine"
  «rewrites» := ErlangCompilation.baseLanguage.rewrites ++
    [compileInstruction 0 (.literal (.integer 11)),compileInstruction 1 (.literal (.integer 4)),
      compileInstruction 2 (.primitive .subtract [0,1])] ++ ErlangCompilation.nonFunctionRules}⟩

private theorem subtraction_valid : prepared.compiled.validate.isEmpty = true := by decide +kernel

/-- All other rows of the real arena compilation are present in this input. -/
theorem actual_subtraction_arena : ErlangCompilation.prepare independent = .ok prepared := by
  have scope : independent.checkScope 0 = true := by decide_cbv
  unfold ErlangCompilation.prepare ErlangCompilation.prepareWith
  rw [scope]
  change (do
    unless prepared.compiled.validate.isEmpty do throw s!"invalid compiled Erlang declarations: {reprStr prepared.compiled.validate}"
    pure prepared : Except String ErlangCompilation.Prepared) = .ok prepared
  rw [subtraction_valid]
  rfl

abbrev compiled := ErlangContinuationRules.install prepared.compiled

/-- The public generator on the concrete subtraction arena succeeds at either
order and preserves the reader's diagnostic on malformed text. -/
theorem subtraction_machine (text : String) :
    derive text independent = (do let o ← read text; pure (install o compiled)) := by
  cases parsed : read text with
  | error msg => simp [derive,parsed,bind,Except.bind]
  | ok o =>
    change derive text independent = .ok (install o compiled)
    apply (derive_iff ..).mpr
    refine ⟨o,prepared,parsed,?_,?_,rfl⟩
    · rw [show ErlangContinuationRules.instruction = compileInstruction from
        funext fun pc => funext (ErlangContinuationRules.instruction_eq pc)]
      exact actual_subtraction_arena
    · cases o <;> decide +kernel

private theorem bound_code (b : Bindings) (n : Nat) :
    applyBindings b (ErlangCompilation.code n) = ErlangCompilation.code n := by
  simp [ErlangCompilation.code,ErlangCompilation.word,ErlangCompilation.node,applyBindings,List.map_map,Function.comp_def]

private theorem bound_integer (b : Bindings) (n : Int) :
    applyBindings b (literal (.integer n)) = literal (.integer n) := by
  simp [literal,ErlangMailbox.integer,ErlangMailbox.node,applyBindings,List.map_map,Function.comp_def]

local macro "read_literal" proof:ident : tactic => `(tactic|
  simpa [compileInstruction,evalAt,returned,applyBindings,ErlangCompilation.rule,
    ErlangCompilation.hole,ErlangCompilation.node,ErlangCompilation.values,ListSort.encode,
    valueList,ErlangCompilation.linked,List.find?,bound_code,bound_integer] using $proof)

private theorem literal_first (o : Order) (base : BasePremiseEvaluator) (environment rest : Pattern) :
    Step base (install o compiled) (evalAt (code 0) environment rest)
      (returned (valueList.encode [literal (.integer 11)]) rest) := by
  let row := compileInstruction 0 (.literal (.integer 11))
  have inBase : row ∈ prepared.compiled.rewrites := by simp [row,prepared]
  have fired := instance_step (inherited o (ErlangContinuationRules.inherited inBase (by rfl)) (by rfl)) (by decide +kernel : checkRow row = true)
    [("er:environment",environment),("er:continuation",rest)] base
  dsimp only [row] at fired
  read_literal fired

private theorem literal_second (o : Order) (base : BasePremiseEvaluator) (environment rest : Pattern) :
    Step base (install o compiled) (evalAt (code 1) environment rest)
      (returned (valueList.encode [literal (.integer 4)]) rest) := by
  let row := compileInstruction 1 (.literal (.integer 4))
  have inBase : row ∈ prepared.compiled.rewrites := by simp [row,prepared]
  have fired := instance_step (inherited o (ErlangContinuationRules.inherited inBase (by rfl)) (by rfl)) (by decide +kernel : checkRow row = true)
    [("er:environment",environment),("er:continuation",rest)] base
  dsimp only [row] at fired
  read_literal fired

/-- Both strategies take the real subtraction call to the consumer with
the same two argument values in lexical order, before any primitive
service is called. The child-return hypothesis is discharged by the two
actual literal instruction rows. -/
theorem subtraction_operands (o : Order) (base : BasePremiseEvaluator) (environment rest : Pattern) :
    ∃ original, Runs base o compiled
      (start (Controls.app "ErBuildPrimitive" [Controls.app "ErSubtract"]) (codeList.encode [code 0,code 1]) environment rest)
      (build (Controls.app "ErBuildPrimitive" [Controls.app "ErSubtract"])
        (valueList.encode [literal (.integer 11),literal (.integer 4)]) environment original rest) := by
  let answer := fun c : Pattern => if c = code 0 then literal (.integer 11) else literal (.integer 4)
  have different : code 1 ≠ code 0 := by decide +kernel
  have fire (c : Pattern) (mem : c ∈ [code 0,code 1]) (frame : Pattern) :
      Runs base o compiled (evalAt c environment frame) (returned (valueList.encode [answer c]) frame) := by
    rcases List.mem_cons.mp mem with rfl | later
    · simpa only [answer,ite_eq_left rfl] using Relation.ReflTransGen.single (literal_first o base environment frame)
    · obtain rfl := List.mem_singleton.mp later
      simpa only [answer,ite_eq_right different] using Relation.ReflTransGen.single (literal_second o base environment frame)
  refine ⟨valueList.encode (((o.visit [code 0,code 1]).map answer).reverse),?_⟩
  simpa only [List.map_cons,List.map_nil,answer,ite_eq_left rfl,ite_true,ite_eq_right different] using
    lexical_operands compiled base o (Controls.app "ErBuildPrimitive" [Controls.app "ErSubtract"]) environment rest answer
      [code 0,code 1] fire
end Mettapedia.GSLT.Compilation.ErlangOperandMachine.Controls
