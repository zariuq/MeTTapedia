module

public import Mettapedia.GSLT.Examples.TypedPremiseOutput
public import Mettapedia.OSLF.NativeTypes.Product.ModuleInput
public meta import Mettapedia.OSLF.NativeTypes.Product.ModuleInput
public meta import Mettapedia.GSLT.Examples.TypedPremiseOutput

/-!
# A sorted conditional rule under a binder

An equality premise copies the payload of `f` to a new variable. Returning
that variable under an abstraction makes its origin observable. Both sides
of the rule have sort Term. Closing the input with another abstraction
makes both candidate results closed and well sorted.

The raw contextual applier has only the left-hand side as a record of
origins. The scoped executor and the generated logic's reference relation
retain the premise's output site. Their results keep the original binder.
-/

@[expose] public section

namespace Mettapedia.GSLT.Examples.ScopedPremiseCapture

open Mettapedia.OSLF.MeTTaIL
open Mettapedia.OSLF.MeTTaIL.Syntax
open Mettapedia.OSLF.MeTTaIL.Engine
open Mettapedia.OSLF.MeTTaIL.ScopedRuleExecution
open Mettapedia.OSLF.MeTTaIL.ScopedRuleRegression
open Mettapedia.OSLF.NativeTypes.Product
open Mettapedia.OSLF.NativeTypes.GeneratedLogic
open Mettapedia.GSLT.LanguageDef
open Mettapedia.GSLT.LanguageDef.WellSorted (FreeTypeContext)
open Mettapedia.GSLT.Examples.TypedPremiseOutput (term)

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1400000

def lam (p : Pattern) := Pattern.apply "Lam" [.lambda none p]

def copy : RewriteRule :=
  { premiseRule with name := "Copy", right := lam (.fvar "Y") }

def underLam : RewriteRule where
  name := "LamCong"
  left := lam (.fvar "B")
  right := lam (.fvar "C")
  premises := [.congruence (.fvar "B") (.fvar "C")]
  typeContext := [("B",term),("C",term)]

def language : LanguageDef.Source :=
  { declaredPremiseLanguage with name := "ScopedOutput", rewrites := [copy, underLam], terms :=
    { label := "Lam", category := "Term", params := [.abstractionNamed none "body" (.arrow term term)],
      syntaxPattern := [.terminal "lam", .nonTerminal "body"] } :: declaredPremiseLanguage.terms }

def source : Pattern := .apply "f" [.bvar 0]
def preserved := lam (.bvar 1)
def captured := lam (.bvar 0)

def innerProof : ReferenceStep.Witness :=
  .rule 0 [("X", .bvar 0)] [.base [("Y", .bvar 0),("X",.bvar 0)]]

def proof : ReferenceStep.Witness :=
  .rule 1 [("B",source)] [.premiseStep innerProof preserved [("C",preserved)]
    [("C",preserved),("B",source)]]

theorem sorted : RestAwareTyping.RewriteHasType language copy ∧
    RestAwareTyping.RewriteHasType language underLam := by
  constructor <;> refine ⟨term,?_,?_⟩ <;>
    exact RestAwareTyping.checkSchemaHasType_sound (by decide +kernel)

theorem closed_typed :
    RestAwareTyping.HasType language FreeTypeContext.empty [] (lam source) term ∧
    RestAwareTyping.HasType language FreeTypeContext.empty [] (lam preserved) term ∧
    RestAwareTyping.HasType language FreeTypeContext.empty [] (lam captured) term := by
  refine ⟨?_,?_,?_⟩ <;> exact RestAwareTyping.checkSchemaHasType_sound (by decide +kernel)

theorem raw_captures :
    applyRuleWithPremisesUsing RelationEnv.empty language copy source = [captured] ∧
    ContextualStep.reducts language 2 (lam source) = [lam captured] := by
  decide +kernel

theorem scoped_preserves : applyRuleAt RelationEnv.empty language 1 copy source = [preserved] := by
  decide +kernel

theorem reference_preserves :
    ReferenceStep.checkStep RelationEnv.empty language (lam source) proof = some (lam preserved) := by
  decide +kernel

theorem reference_step :
    ReferenceStep.StepValid RelationEnv.empty language (lam source) proof (lam preserved) :=
  (ReferenceStep.checkStep_eq_some_iff _ _ _).mp reference_preserves

theorem reference_disagrees :
    ∃ src dst, ReferenceStep.Step RelationEnv.empty language src dst ∧
      dst ∉ ContextualStep.reducts language 2 src := by
  exact ⟨lam source,lam preserved,⟨proof,reference_step⟩,by rw [raw_captures.2]; decide⟩

def sees (out : Pattern) : Formula 0 := .possibly .any (.is (lam out))

theorem generated_preserves :
    answerWith {} language (sees preserved) (lam source) 4 = .proved (.exploration 4) := by
  decide +kernel

theorem generated_excludes_capture :
    answerWith {} language (sees captured) (lam source) 4 = .refuted .decided := by
  decide +kernel

theorem modal_separation :
    let M := referenceStructure RelationEnv.empty language (formsReading (formsOf (flattenScoped language) 2))
    M.sat Env.closed (sees preserved) (lam source) ∧ ¬ M.sat Env.closed (sees captured) (lam source) :=
  ⟨answerWith_proved generated_preserves (RuleReading.eq_reference (by decide +kernel)),
   answerWith_refuted generated_excludes_capture (RuleReading.eq_reference (by decide +kernel))⟩

open Mettapedia.GSLT.LanguageDef.ModuleSource.Commands
#module_file "../../../artifacts/oslf-languages/ScopedOutput.module"

def loaded : Option LanguageDef.Source :=
  ((moduleInput ScopedOutput.library ScopedOutput.module none).toOption.bind fun input =>
    match input with
    | .observation _ => none
    | .ordinary reading => some reading.presentation)

def fromFile (i : Nat) : Option Answer :=
  (readQuestion (moduleInput ScopedOutput.library ScopedOutput.module none)
    s!"(dia (is (Lam (lam (Lam (lam (bvar {i})))))))" "(Lam (lam (f (bvar 0))))" []).toOption.map
      fun (l,s,f,t) => answerWith s l f t 4

/-- The file leaves variable occurrences implicit. Its core installs the
occurrences explicitly, including the scope of the congruence premise. -/
def authored : LanguageDef.Source :=
  { language with «rewrites» := [{ copy with «bindings» := none }, underLam] }

/-- The legacy path also captures when the surface leaves the binding
declaration implicit. -/
theorem authored_raw_captures :
    ContextualStep.reducts authored 2 (lam source) = [lam captured] := by
  decide +kernel

open ContextualStep ReflectiveCanonical Match in
/-- Enlarging the legacy premise budget cannot recover the missing binder. -/
theorem raw_saturated (fuel : ℕ) :
    ContextualStep.reducts language (fuel + 2) (lam source) = [lam captured] := by
  let base := engineBasePremises RelationEnv.empty
  have rows : language.rewrites = [copy,underLam] := rfl
  have misses : matchPatternForRule language underLam source = [] := by decide +kernel
  have lhs : matchPatternForRule language copy (lam source) = [] := by decide +kernel
  have rhs : matchPatternForRule language underLam (lam source) = [[("B",source)]] := by decide +kernel
  have pr : underLam.premises = [.congruence (.fvar "B") (.fvar "C")] := rfl
  have sub : applyBindings [("B",source)] (.fvar "B") = source := by decide +kernel
  have inner : rewriteAt base language (fuel + 1) source = [captured] := by
    rw [rewriteAt,rows]
    simp only [List.flatMap_cons,List.flatMap_nil,applyRuleUsing,misses,List.append_nil]
    have pm : copy.premises = [.relationQuery "eq" [.fvar "X",.fvar "Y"]] := rfl
    simp only [pm,premisesUsing,premiseStepUsing]
    decide +kernel
  change rewriteAt base language (fuel + 2) (lam source) = _
  rw [rewriteAt,rows]
  simp only [List.flatMap_cons,List.flatMap_nil,applyRuleUsing,lhs,rhs,List.append_nil,List.nil_append,
    pr,premisesUsing,premiseStepUsing,sub,inner]
  decide +kernel

open ContextualStep in
/-- The disagreement persists in the union over all premise budgets. -/
theorem raw_not_preserved :
    ¬ ContextualStep.Step (engineBasePremises RelationEnv.empty) language
      (lam source) (lam preserved) := by
  intro step
  obtain ⟨fuel,mem⟩ := exists_mem_rewriteAt_iff_step.mpr step
  have later : lam preserved ∈ reducts language (fuel + 2) (lam source) :=
    rewriteAt_mono_fuel _ _ (Nat.le_add_right fuel 2) _ mem
  rw [raw_saturated] at later
  exact (by decide : lam preserved ∉ [lam captured]) later

def core : Option LanguageDef.Source := authored.toCore.toOption.map (·.language)

-- These controls exercise the file reader and both public query spellings.
#guard loaded == core && loaded.isSome
#guard language.validate.isEmpty && authored.validate.isEmpty
#guard ScopedOutput.language.toOption.any fun l =>
  ContextualStep.reducts l 2 (lam source) == [lam captured]
#guard fromFile 1 == some (.proved (.exploration 4))
#guard fromFile 0 == some (.refuted .decided)

/-- The generated verdicts also hold after core elaboration. -/
theorem core_preserves :
    core.map (fun l => answerWith {} l (sees preserved) (lam source) 4) =
      some (.proved (.exploration 4)) := by decide +kernel

theorem core_excludes_capture :
    core.map (fun l => answerWith {} l (sees captured) (lam source) 4) =
      some (.refuted .decided) := by decide +kernel

#print axioms core_preserves
#print axioms core_excludes_capture
#print axioms reference_disagrees
#print axioms raw_not_preserved
#print axioms modal_separation

end Mettapedia.GSLT.Examples.ScopedPremiseCapture
