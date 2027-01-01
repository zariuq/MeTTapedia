module

public import Mettapedia.GSLT.Compilation.EvaluationAdministrationInventory

/-! # The value schema after elaborating one abstraction slot

The ordinary module reader expands a metavariable in a constructor's
abstraction slot into a lambda with a body metavariable. On a canonical
lambda argument the matched body is reinserted at the same binder depth.
The reference rule therefore returns the original operand and continuation.
-/

@[expose] public section

set_option autoImplicit false
namespace Mettapedia.GSLT.Compilation.EvaluationMachineLowering
namespace Administration
open Mettapedia.OSLF.MeTTaIL.Syntax
open Mettapedia.OSLF.MeTTaIL.Match
open Mettapedia.OSLF.MeTTaIL.ReferenceStep

def operand (n : Layout) := register n.forbidden 1 (argName 0)
def continuation (n : Layout) := register n.forbidden 1 "continuation"
private theorem apart (n : Layout) : continuation n ≠ operand n := register_separate n.forbidden (0 : Fin 1)

def binderTransfer (name src dst head x outer : String) : RewriteRule :=
  let term := Pattern.apply head [.lambda none (.fvar x)]
  controlRule name [] (.apply src [term,.fvar outer]) (.apply dst [term,.fvar outer])

def arrowValueRule (n : Layout) (sort head : String) : RewriteRule :=
  let term := Pattern.apply head [.lambda none (.fvar (operand n))]
  controlRule (n.stem ++ "Value_" ++ head) [] (.apply (n.eval sort) [term,.fvar (continuation n)])
    (.apply (n.ret sort) [term,.fvar (continuation n)])

def filled (control head : String) (body k : Pattern) : Pattern :=
  .apply control [.apply head [.lambda none body],k]

/-- Transferring a body under one binder at the same depth retains the body
and continuation for any two distinct register names. -/
theorem binderTransfer_fires (name src dst head x outer : String) (different : outer ≠ x) (body k out : Pattern) :
    Fires (binderTransfer name src dst head x outer) (filled src head body k) out ↔ out = filled dst head body k := by
  let row := binderTransfer name src dst head x outer
  let bs : Bindings := [(outer,k),(x,body)]
  have reverse := Ne.symm different
  have captured : leftByCapture row = true := by
    simp_all [row,leftByCapture,binderTransfer,controlRule,Mettapedia.OSLF.MeTTaIL.CaptureBindingSpec.spineOccurrences,
      Mettapedia.OSLF.MeTTaIL.CaptureBindingSpec.spineOccurrencesList,captureDepth,captureDepthList]
  have matching : matchRule row (filled src head body k) = [bs] := by
    rw [matchRule_eq_matchPattern captured]
    simp_all [row,binderTransfer,controlRule,filled,matchPattern,matchArgs,mergeBindings,bs]
  have keeps : keepsCaptures (captureSites row) row.right = true := by
    simp_all [row,keepsCaptures,binderTransfer,controlRule,captureSites,captureSitesOf,
      Mettapedia.OSLF.MeTTaIL.CaptureBindingSpec.spineOccurrences,
      Mettapedia.OSLF.MeTTaIL.CaptureBindingSpec.spineOccurrencesList,captureDepth,captureDepthList]
  have rebuild : ruleReduct? row bs = some (filled dst head body k) := by
    rw [ruleReduct?_of_undeclared (rule := row) rfl keeps]
    simp_all [row,binderTransfer,controlRule,filled,captureSites,captureSitesOf,applyBindingsScoped,applyBindingsScopedList,
      captureDepth,captureDepthList,bs]
    change Mettapedia.OSLF.MeTTaIL.Substitution.liftBVars 0 0 body = body ∧
      Mettapedia.OSLF.MeTTaIL.Substitution.liftBVars 0 0 k = k
    exact ⟨Mettapedia.OSLF.MeTTaIL.Substitution.liftBVars_zero .., Mettapedia.OSLF.MeTTaIL.Substitution.liftBVars_zero ..⟩
  change Fires row _ _ ↔ _
  simp only [Fires,show row.premises = [] from rfl,eq_self,true_and,matching]
  simp [rebuild,eq_comm]

theorem arrow_value_fires_iff (n : Layout) (sort head : String) (body k out : Pattern) :
    Fires (arrowValueRule n sort head) (.apply (n.eval sort) [.apply head [.lambda none body],k]) out ↔
      out = .apply (n.ret sort) [.apply head [.lambda none body],k] :=
  binderTransfer_fires _ _ _ _ _ _ (apart n) body k out

/-- Detect this eta-expanded row in an actual read module. Elaboration
may infer types for both variables. -/
def readsArrowValue (n : Layout) (sort head : String) (r : RewriteRule) : Bool :=
  let expected := arrowValueRule n sort head
  {r with typeContext := []} == expected

theorem read_arrow_fires_iff {n : Layout} {sort head : String} {r : RewriteRule}
    (read : readsArrowValue n sort head r = true) (body k out : Pattern) :
    Fires r (.apply (n.eval sort) [.apply head [.lambda none body],k]) out ↔
      out = .apply (n.ret sort) [.apply head [.lambda none body],k] := by
  have eq := beq_iff_eq.mp read
  change {r with typeContext := []} = arrowValueRule n sort head at eq
  rw [←fires_ignores_context r,eq]
  exact arrow_value_fires_iff n sort head body k out

def rawArrowRule (n : Layout) (sort head : String) : RewriteRule :=
  let term := Pattern.apply head [.fvar (operand n)]
  controlRule (n.stem ++ "Value_" ++ head) [] (.apply (n.eval sort) [term,.fvar (continuation n)])
    (.apply (n.ret sort) [term,.fvar (continuation n)])

/-- The pre-elaboration operand layout and the actual eta-expanded layout
can be checked together, even though their pattern trees differ. -/
def readsArrowPair (n : Layout) (sort head : String) (raw read : RewriteRule) : Bool :=
  ({raw with typeContext := []} == rawArrowRule n sort head) && readsArrowValue n sort head read

private theorem raw_value (n : Layout) (sort head : String) (arg k out : Pattern) :
    Fires (rawArrowRule n sort head) (.apply (n.eval sort) [.apply head [arg],k]) out ↔
      out = .apply (n.ret sort) [.apply head [arg],k] :=
  layout_fires_iff (n := 1) (avoid := n.forbidden) (.whole (n.eval sort) head) (.whole (n.ret sort) head)
    _ [] (fun _ => arg) k out

/-- On an abstraction with no outer display label, the elaborated row has exactly the
same firings as the raw row on this input, for arbitrary candidate output. -/
theorem arrow_pair_agrees {n : Layout} {sort head : String} {raw read : RewriteRule}
    (checked : readsArrowPair n sort head raw read = true) (body k out : Pattern) :
    Fires read (.apply (n.eval sort) [.apply head [.lambda none body], k]) out ↔
      Fires raw (.apply (n.eval sort) [.apply head [.lambda none body], k]) out := by
  obtain ⟨before,after_⟩ := Bool.and_eq_true_iff.mp checked
  have eq := beq_iff_eq.mp before
  change {raw with typeContext := []} = rawArrowRule n sort head at eq
  rw [read_arrow_fires_iff after_,←fires_ignores_context raw,eq,raw_value]

open LanguageDef.WellSorted (HasType MatchesParameterRepresentation)

/-- Recover the representation guard from ordinary many-sorted typing in
a validated grammar with the specified unary abstraction constructor. -/
theorem typed_arrow_argument {l : LanguageDef.Source} (valid : l.validate = []) {g : GrammarRule}
    (member : g ∈ l.terms) {binder : Option String} {argName : String} {ty : TypeExpr}
    (params : g.params = [.abstractionNamed binder argName ty]) {head : String} (label : g.label = head)
    {free : LanguageDef.WellSorted.FreeTypeContext} {bound : List TypeExpr} {arg : Pattern} {result : TypeExpr}
    (wellTyped : HasType l free bound (.apply head [arg]) result) :
    MatchesParameterRepresentation (.abstractionNamed binder argName ty) arg := by
  cases wellTyped with
  | constructor found _ arguments =>
    have same := List.inj_on_of_nodup_map (LanguageDef.Source.constructorLabels_nodup_of_validate_eq_nil l valid)
      member found label
    cases same
    rw [params] at arguments
    cases arguments with
    | cons repre _ _ _ => exact repre

end Administration
end Mettapedia.GSLT.Compilation.EvaluationMachineLowering
