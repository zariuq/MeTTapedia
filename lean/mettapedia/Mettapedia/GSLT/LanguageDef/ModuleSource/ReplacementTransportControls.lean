module

public import Mettapedia.GSLT.LanguageDef.ModuleSource.ReplacementTransport
public import Mettapedia.GSLT.LanguageDef.ModuleSource.ReplacementTypingControls
public import Mettapedia.GSLT.LanguageDef.ModuleSource.Commands
public import Mettapedia.OSLF.MeTTaIL.CoreLanguageDef
public import Mettapedia.OSLF.MeTTaIL.CollectionOccurrenceAdmission
public meta import Mettapedia.OSLF.MeTTaIL.CollectionOccurrenceAdmission

/-!
# Whole-pattern replacement controls and a text-authored execution consumer

The generic transport theorem is instantiated from the actual replacement
producer (`elaborateReplacement`). Nested terms and open binder bodies use that
theorem. The separate authored module exercises inference and execution after a
heterogeneous argument permutation.
-/


@[expose] public section

set_option autoImplicit false
open Mettapedia.GSLT.LanguageDef.ModuleSource.Commands
#module_file "../../../../../../metta/gslt/module/NamedReplacementControl.module"

namespace Mettapedia.GSLT.LanguageDef.ModuleSource.ReplacementTransportControls

open Mettapedia.OSLF.MeTTaIL Syntax WellSorted ReplacementTransport
open Mettapedia.GSLT.LanguageDef.ModuleSource.SignatureInterpretation
open Mettapedia.GSLT.LanguageDef.ModuleSource.InterpretationAgreement

def row : Replacement := ⟨"K", ReplacementTypingControls.reordered⟩
def result : Value := (elaborateReplacement ReplacementTypingControls.value row).toOption.getD ReplacementTypingControls.value
def source : LanguageDef.Source := flattenRaw "Source" ReplacementTypingControls.value
def target : LanguageDef.Source := flattenRaw "Target" result

theorem accepted : elaborateReplacement ReplacementTypingControls.value row = .ok result := by
  have hOk : (elaborateReplacement ReplacementTypingControls.value row).isOk = true := by decide +kernel
  cases h : elaborateReplacement ReplacementTypingControls.value row with
  | error e => rw [h] at hOk; cases hOk
  | ok v => simp [result, h, Except.toOption]

theorem source_coherent : TermLabelsCoherent ReplacementTypingControls.value :=
  (checkTermLabelsCoherent_iff _).mp (by decide +kernel)
theorem source_valid : ModuleAlgebra.Valid ReplacementTypingControls.value.entries.toFinset := by decide +kernel

private theorem selected_original {rule : GrammarRule} (member : rule ∈ source.terms)
    (label : rule.label = "K") : rule = ReplacementTypingControls.original := by
  change rule ∈ [ReplacementTypingControls.atom "A0" "A", ReplacementTypingControls.atom "B0" "B", ReplacementTypingControls.original] at member
  simp only [List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl
  · simp [ReplacementTypingControls.atom] at label
  · simp [ReplacementTypingControls.atom] at label
  · rfl

/-- This instance obtains its whole signature comparison from `elaborateReplacement`,
rather than supplying the preservation conclusion as a certificate. -/
theorem all_patterns_typed {free : FreeTypeContext} {bound : List TypeExpr}
    {pattern : Pattern} {type : TypeExpr}
    (plan : ReplacementPlan ReplacementTypingControls.original ReplacementTypingControls.reordered)
    (original : HasType source free bound pattern type) :
    HasType target free bound (specPattern plan pattern) type := by
  obtain ⟨old, plan', oldLabel, signature⟩ :=
    signature_of_elaborateReplacement ReplacementTypingControls.value row accepted source_coherent source_valid "Source" "Target"
  have oldEq : old = ReplacementTypingControls.original := selected_original signature.selected oldLabel
  subst old
  have hPlanEq : plan' = plan := ReplacementPlan.eq plan' plan
  subst hPlanEq
  exact typed signature plan' (by decide +kernel) bound original

def nested : Pattern := .apply "K" [.apply "K" [.apply "A0" [], .apply "B0" []], .apply "B0" []]
def underBinder : Pattern := .lambda none (.apply "K" [.bvar 0, .apply "B0" []])

theorem nested_source_typed : HasType source FreeTypeContext.empty [] nested ReplacementTypingControls.a :=
  checkHasType_sound (by decide +kernel)

theorem nested_target_typed :
    HasType target FreeTypeContext.empty []
      (.apply "L" [.apply "B0" [], .apply "L" [.apply "B0" [], .apply "A0" []]]) ReplacementTypingControls.a := by
  have hPlan : (buildReplacementPlan ReplacementTypingControls.original ReplacementTypingControls.reordered).isSome = true := by
    decide +kernel
  cases h : buildReplacementPlan ReplacementTypingControls.original ReplacementTypingControls.reordered with
  | none => simp [h] at hPlan
  | some plan =>
      have hEval : specPattern plan nested =
          .apply "L" [.apply "B0" [], .apply "L" [.apply "B0" [], .apply "A0" []]] := by
        have hArg : ∀ a b, planArgAction plan [a, b] = [b, a] := fun a b => by
          rw [planArgAction_named_eq plan (by decide +kernel) [a, b] rfl Pattern.fvar]; rfl
        have hK : ∀ a b, specPattern plan (.apply "K" [a, b]) = .apply "L" [specPattern plan b, specPattern plan a] := by
          intro a b; rw [specPattern]; simp only [List.map_cons, List.map_nil, hArg]; rfl
        have hA0 : specPattern plan (.apply "A0" []) = .apply "A0" [] := by
          rw [specPattern]; simp [ReplacementTypingControls.original]
        have hB0 : specPattern plan (.apply "B0" []) = .apply "B0" [] := by
          rw [specPattern]; simp [ReplacementTypingControls.original]
        simp [nested, hK, hA0, hB0]
      rw [← hEval]
      exact all_patterns_typed plan nested_source_typed

theorem binder_source_typed : HasType source FreeTypeContext.empty [] underBinder (.arrow ReplacementTypingControls.a ReplacementTypingControls.a) :=
  checkHasType_sound (by decide +kernel)

theorem binder_target_typed :
    HasType target FreeTypeContext.empty [] (.lambda none (.apply "L" [.apply "B0" [], .bvar 0])) (.arrow ReplacementTypingControls.a ReplacementTypingControls.a) := by
  have hPlan : (buildReplacementPlan ReplacementTypingControls.original ReplacementTypingControls.reordered).isSome = true := by
    decide +kernel
  cases h : buildReplacementPlan ReplacementTypingControls.original ReplacementTypingControls.reordered with
  | none => simp [h] at hPlan
  | some plan =>
      have hEval : specPattern plan underBinder = .lambda none (.apply "L" [.apply "B0" [], .bvar 0]) := by
        have hArg : ∀ a b, planArgAction plan [a, b] = [b, a] := fun a b => by
          rw [planArgAction_named_eq plan (by decide +kernel) [a, b] rfl Pattern.fvar]; rfl
        have hK : ∀ a b, specPattern plan (.apply "K" [a, b]) = .apply "L" [specPattern plan b, specPattern plan a] := by
          intro a b; rw [specPattern]; simp only [List.map_cons, List.map_nil, hArg]; rfl
        have hB0 : specPattern plan (.apply "B0" []) = .apply "B0" [] := by
          rw [specPattern]; simp [ReplacementTypingControls.original]
        have hBv : specPattern plan (.bvar 0) = .bvar 0 := by rw [specPattern]
        rw [underBinder, specPattern, hK, hB0, hBv]
      rw [← hEval]
      exact all_patterns_typed plan binder_source_typed

theorem wrong_order_refused :
    checkHasType target FreeTypeContext.empty [] (.apply "L" [.apply "A0" [], .apply "B0" []]) ReplacementTypingControls.a = false := by
  decide +kernel

def badLabels : Value :=
  { ReplacementTypingControls.value with entries := ReplacementTypingControls.value.entries.map fun item =>
      if item.label = (.term, "K") then { item with label := (.term, "Wrong") } else item }

theorem bad_label_check_refused : checkTermLabelsCoherent badLabels = false := by decide +kernel

def authored : LanguageDef.Source := NamedReplacementControl.language.toOption.getD (LanguageDef.Source.empty "")
def language : LanguageDef.Source := (authored.toCore.toOption.map (·.language)).getD (LanguageDef.Source.empty "")

#guard NamedReplacementControl.language.isOk
#guard authored.toCore.isOk
#guard language.terms.any (fun rule => rule.label == "L" && rule.params.map paramName == ["y", "x"])
#guard !language.terms.any (fun rule => rule.label == "K")
#guard language.rewrites.map (fun rule => (rule.left, rule.right)) ==
  [(.apply "L" [.fvar "y", .fvar "x"], .fvar "x")]

def plan : GeneralExecutionAdmission.Plan :=
  GeneralExecutionAdmission.compile ⟨language, [], ⟨[], [], []⟩⟩
    { sites := .all, includeDerivedEquations := false }

#guard CollectionOccurrenceAdmission.check plan

end Mettapedia.GSLT.LanguageDef.ModuleSource.ReplacementTransportControls
