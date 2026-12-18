module

public import Mettapedia.GSLT.Compilation.Correctness.CoherentReplacementMaps
public import Mettapedia.GSLT.Compilation.Correctness.CoherentInterpretationControls

/-!
# Separating cases for the replacement square

The permutation moves a whole binder slot. Packing changes the observable
address. Two declarations can share an installed position. A conflicting
arity or a source label that disagrees with its body changes the outcome.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.CoherentInterpretations.Replacement.Controls

open Mettapedia.OSLF.MeTTaIL.Syntax
open Mettapedia.OSLF.Binding (Term)
open Mettapedia.GSLT.LanguageDef.ModuleSource (Value elaborateReplacement termRules)
open Mettapedia.GSLT.LanguageDef.ModuleSource.SignatureInterpretation
open Mettapedia.GSLT.LanguageDef.ModuleSource.InterpretationControls
open Mettapedia.GSLT.LanguageDef.ModuleSource.ReplacementTransport (checkTermLabelsCoherent)
open Mettapedia.GSLT.Control.OperatorTemplates (Linear position)
open CoherentInterpretations.Controls (joined env obj T)

theorem inside_binder :
    let L : Layout nestedMidRules nestedTgtRules nestedPairRule nestedSwapRule :=
      check_iff.mp (by decide +kernel)
    let I := L.interpretation nestedPairToSwapPlan
    pattern (v := env) (act I.typed joined) =
      .apply "Bind" [.lambda (some "u") (.apply "Swap" [.bvar 1, .bvar 0])] ∧
      I.applyPattern (pattern joined) = .ok (pattern (v := env) (act I.typed joined)) := by
  intro L I
  obtain ⟨image,agree⟩ := L.atTerm nestedPairToSwapPlan joined
  exact ⟨image,agree⟩

def hold : GrammarRule :=
  { label := "Hold", category := "T", syntaxPattern := []
    params := [.abstraction "scope" (.arrow T T), .simple "arg" T] }

def move : GrammarRule :=
  { hold with label := "Move", params := [.simple "arg" T, .abstraction "scope" (.arrow T T)] }

def movePlan := (buildReplacementPlan hold move).get (by decide +kernel)

def under : Term (Scoped [hold] env) [obj] obj :=
  let body : Term (Scoped [hold] env) [obj] (.abs T T) :=
    .op (.inl (.lam (some "u") T T)) (.cons (.var (.succ .zero)) .nil)
  .op (.inl (.ctor ⟨0,by decide⟩ [.abs T T,obj] rfl))
    (.cons body (.cons (.var .zero) .nil))

/-- The first argument binds u. Its body continues to reference the
outer variable after moving to the second argument. -/
theorem move_scope :
    let L : Layout [hold] [move] hold move := check_iff.mp (by decide +kernel)
    let I := L.interpretation movePlan
    pattern (v := env) (act I.typed under) =
      .apply "Move" [.bvar 0, .lambda (some "u") (.bvar 1)] ∧
    I.applyPattern (pattern under) = .ok (pattern (v := env) (act I.typed under)) ∧
    I.childPath "Hold" 0 = some [1] ∧
    position (ReplacementInterpretations.Image.action movePlan) "Hold" 2 0 = [1] := by
  intro L I
  obtain ⟨image,agree⟩ := L.atTerm movePlan under
  exact ⟨image,agree,rfl,rfl⟩

theorem wrong_slot_kind :
    (buildReplacementPlan hold
      { move with params := [.simple "arg" T, .simple "scope" (.arrow T T)] }).isSome = false := by
  decide +kernel

def packPlan := (buildReplacementPlan parBinaryRule parBagRule).get (by decide +kernel)

abbrev P : ValueSort := .expr (.base "P")

def pair : Term (Scoped [parBinaryRule] env) [P,P] P :=
  .op (.inl (.ctor ⟨0,by decide⟩ [P,P] rfl))
    (.cons (.var .zero) (.cons (.var (.succ .zero)) .nil))

theorem pack :
    let L : Layout [parBinaryRule] [parBagRule] parBinaryRule parBagRule :=
      check_iff.mp (by decide +kernel)
    let I := L.interpretation packPlan
    pattern (v := env) (act I.typed pair) =
      .apply "Par" [.collection .hashBag [.bvar 0, .bvar 1] none] ∧
      I.applyPattern (pattern pair) = .ok (pattern (v := env) (act I.typed pair)) ∧
      I.childPath "Par" 1 = some [0,1] ∧ ¬ Linear (ReplacementInterpretations.Image.action packPlan) := by
  intro L I
  obtain ⟨image,agree⟩ := L.atTerm packPlan pair
  refine ⟨image,agree,rfl,?_⟩
  rw [linear_iff]
  decide +kernel

def shared : Value := mkValue [mkTermItem cRule, mkTermItem cRule]

def rename : LanguageDef.ModuleSource.Replacement := ⟨"c",eRule⟩

def after : Value := mkValue [{ mkTermItem cRule with label := (.term,"e"), body := .term eRule }]

theorem rechecked : elaborateReplacement shared rename = .ok after := by rfl

def nullary := (buildReplacementPlan cRule eRule).get (by decide +kernel)

def constant (i : Fin 2) : Term (Scoped (termRules shared.entries) env) [] (.expr (.base "A")) := by
  cases i using Fin.cases with
  | zero => exact .op (.inl (.ctor ⟨0,by decide⟩ [] rfl)) .nil
  | succ i =>
    cases i using Fin.cases with
    | zero => exact .op (.inl (.ctor ⟨1,by decide⟩ [] rfl)) .nil
    | succ i => exact Fin.elim0 i

/-- A successful edit shares identical declarations. The resulting grammar
does not have the same length as the list before rechecking. -/
theorem shared_nullary :
    (termRules after.entries).length ≠
        (replaceRules (termRules shared.entries) cRule eRule).length ∧
    ∃ L : Layout (termRules shared.entries) (termRules after.entries) cRule eRule,
      ∀ i : Fin 2,
        let I := L.interpretation nullary
        pattern (v := env) (act I.typed (constant i)) = .apply "e" [] ∧
        I.applyPattern (pattern (constant i)) = .ok (.apply "e" []) := by
  obtain ⟨old,_,name,_,L⟩ := from_reader rechecked (by decide +kernel)
  have picked := L.selected ⟨0,by decide⟩ name.symm
  change cRule = old at picked
  subst old
  refine ⟨by decide, L, ?_⟩
  intro i I
  obtain ⟨image,agree⟩ := L.atTerm nullary (constant i)
  have read : pattern (v := env) (act I.typed (constant i)) = .apply "e" [] := by
    refine image.trans ?_
    fin_cases i <;> rfl
  exact ⟨read, agree.trans (congrArg Except.ok read)⟩

def conflicting : GrammarRule := { dRule with params := [.simple "arg" (.base "A")] }

theorem arity_collision :
    (buildReplacementPlan cRule eRule).isSome ∧
    ¬ Declares [cRule,dRule,conflicting] (replacementSourceArities [cRule,dRule,conflicting] cRule eRule) ∧
    checkPatternArity (replacementSourceArities [cRule,dRule,conflicting] cRule eRule)
      (.apply "d" []) = .error ("d",1,0) := by
  refine ⟨by decide, ?_, rfl⟩
  rw [source_iff (by decide +kernel)]
  decide +kernel

/-- A corrupted declaration key leaves a second copy of c in the
result. The edit can succeed, but its target is outside the plan. -/
def mislabeled : Value :=
  mkValue [mkTermItem cRule, { mkTermItem dRule with body := .term cRule }]

theorem wrong_key :
    let actual := elaborateReplacement mislabeled rename
    actual.isOk ∧ checkTermLabelsCoherent mislabeled = false ∧
    actual.toOption.map (fun v => termRules v.entries) = some [eRule,cRule] ∧
    check (termRules mislabeled.entries) [eRule,cRule] cRule eRule = false := by
  decide +kernel

#print axioms inside_binder
#print axioms move_scope
#print axioms wrong_slot_kind
#print axioms pack
#print axioms shared_nullary
#print axioms arity_collision
#print axioms wrong_key

end Mettapedia.GSLT.Compilation.Correctness.CoherentInterpretations.Replacement.Controls
