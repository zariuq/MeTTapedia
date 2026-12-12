module

public import Mettapedia.Languages.MeTTa.PeTTa.StableIntrinsicTypeQuery

/-! Shared-alias and query-policy controls for the corrected stable boundary. -/

@[expose] public section

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 1500000

namespace Mettapedia.Languages.MeTTa.PeTTa.StableIntrinsicTypeQuery.Controls

open Mettapedia.Logic.LP
open IntrinsicTypeFacts (TypeTerm Declaration named undefinedType)
open IndependentTypeOutput (Result row matched freshSupply callerName)

def library : List Declaration := [⟨0, .symbol "Number", named "Type"⟩]
def subject : TypeTerm := row [.const (.number "1"), .var (callerName 0)]
def required : TypeTerm := row [.var (callerName 0), named "String"]

def fieldNames : TypeTerm → Option (List String)
  | .app _ fields =>
      (List.ofFn fields).mapM fun field => match field with
        | .const (.symbol name) => some name
        | _ => none
  | _ => none

def observations (result : Result) : Option (List (Option (List String))) :=
  result.map (List.map fieldNames)

theorem shared_subject_is_rejected :
    run library freshSupply 3 [] subject (some required) = some [] := by
  let f0 := freshSupply [3] 0
  let f1 := freshSupply [3] 1
  let c0 := callerName 0
  have hf0c0 : f0 ≠ c0 := IndependentTypeOutput.fresh_supply_separate [3] 0 0
  have hf1c0 : f1 ≠ c0 := IndependentTypeOutput.fresh_supply_separate [3] 1 0
  have hf0f1 : f0 ≠ f1 := by
    intro h
    have h01 := (IndependentTypeOutput.fresh_supply_injective [3] [3] 0 1).mp h
    exact Nat.zero_ne_one h01.2
  have hf1f0 : f1 ≠ f0 := hf0f1.symm
  let initial : Subst IntrinsicTypeFacts.signature :=
    (Subst.id IntrinsicTypeFacts.signature ∘ₛ Subst.single f1 (named "String")) ∘ₛ
      Subst.single f0 (.var c0)
  have hunify1 : unifyTotal [(row [.var f0, .var f1], required)] = some initial := by
    simp only [required, row, unifyTotal, finPairsToList, List.append_nil]
    change unifyTotal [(.var f0, .var c0), (.var f1, named "String")] = some initial
    simp [unifyTotal, hf0c0, hf1f0, Subst.applyEqs, Subst.applyTerm, Subst.single,
      Term.occursIn, named, initial]
  have hquery1 :
      run library freshSupply 2 [0, 0, 4] (.const (.number "1")) (some (.var c0)) =
        some [named "Number"] := by
    simp [run, step, candidates, IndependentTypeOutput.isVariable,
      IndependentTypeOutput.literal, IntrinsicTypeFacts.primitiveType,
      IndependentTypeOutput.select]
  have hunify2 :
      unifyTotal [(named "Number", .var c0)] =
        some (Subst.id IntrinsicTypeFacts.signature ∘ₛ Subst.single c0 (named "Number")) := by
    simp [named, unifyTotal, Subst.applyEqs]
  have hquery2 :
      run library freshSupply 2 [0, 1, 4] (named "Number") (some (named "String")) =
        some [] := by
    simp [run, step, candidates, isUndefined, IndependentTypeOutput.isVariable,
      IndependentTypeOutput.literal, IndependentTypeOutput.elements,
      IndependentTypeOutput.select, IndependentTypeOutput.matched,
      IndependentTypeOutput.declarations, library, named, IntrinsicTypeFacts.primitiveType,
      UnificationRenaming.rename, Subst.applyTerm, unifyTotal]
  have hinit_f0 : initial.applyTerm (.var f0) = .var c0 := by
    simp [initial, Subst.applyTerm, Subst.comp, Subst.single, Subst.id, hf1c0.symm]
  have hinit_c0 : initial.applyTerm (.var c0) = .var c0 := by
    simp [initial, Subst.applyTerm, Subst.comp, Subst.single, Subst.id, hf0c0.symm, hf1c0.symm]
  have hinit_f1 : initial.applyTerm (.var f1) = named "String" := by
    simp [initial, Subst.applyTerm, Subst.comp, Subst.single, Subst.id, hf1f0, named]
  let store1 : Subst IntrinsicTypeFacts.signature :=
    (Subst.id IntrinsicTypeFacts.signature ∘ₛ Subst.single c0 (named "Number")) ∘ₛ initial
  have hargs2 :
      IndependentTypeOutput.arguments (run library freshSupply 2) [4] 1
        [(.var c0, .var f1)] (row [.var f0, .var f1]) store1 = some [] := by
    have hstep_c0 : store1.applyTerm (.var c0) = named "Number" := by
      rw [show store1 = _ from rfl, Subst.applyTerm_comp, hinit_c0]
      simp [Subst.applyTerm, Subst.comp, Subst.single, Subst.id, named]
    have hstep_f1 : store1.applyTerm (.var f1) = named "String" := by
      rw [show store1 = _ from rfl, Subst.applyTerm_comp, hinit_f1]
      simp [named]
    have hnotvar : IndependentTypeOutput.isVariable (named "Number") = false := rfl
    rw [IndependentTypeOutput.arguments.eq_def]
    dsimp only
    rw [hstep_c0, hstep_f1, hnotvar]
    simp only [Bool.false_eq_true, ↓reduceIte, bind, Option.bind, hquery2,
      IndependentTypeOutput.collect]
  have hargs :
      IndependentTypeOutput.arguments (run library freshSupply 2) [4] 0
        [(.const (.number "1"), .var f0), (.var c0, .var f1)]
        (row [.var f0, .var f1]) initial = some [] := by
    have hinit_num : initial.applyTerm (.const (.number "1")) = .const (.number "1") := rfl
    rw [IndependentTypeOutput.arguments.eq_def]
    simp only [hinit_num, hinit_f0, IndependentTypeOutput.isVariable, Bool.false_eq_true,
      ↓reduceIte, hquery1, bind, Option.bind, IndependentTypeOutput.collect, hunify2,
      Option.pure_def, List.append_nil]
    change (IndependentTypeOutput.arguments (run library freshSupply 2) [4] 1
      [(.var c0, .var f1)] (row [.var f0, .var f1]) store1 >>= fun first => some first) = some []
    rw [hargs2]
    rfl
  have hcands :
      candidates library freshSupply (run library freshSupply 2) [] subject (some required) =
        some [] := by
    have hel : IndependentTypeOutput.elements subject =
        some [.const (.number "1"), .var c0] := by
      simp [subject, IndependentTypeOutput.elements, row, c0]
    have hfn1 :
        functions library freshSupply (run library freshSupply 2) []
          [.const (.number "1"), .var c0] (some required) = some [] := by
      simp [functions, IndependentTypeOutput.declarations, IndependentTypeOutput.collect]
    have hfn2 :
        functions library freshSupply (run library freshSupply 2) []
          [.const (.number "1"), .var c0] none = some [] := by
      simp [functions, IndependentTypeOutput.declarations, IndependentTypeOutput.collect]
    have hstruct :
        IndependentTypeOutput.structural freshSupply (run library freshSupply 2) []
          [.const (.number "1"), .var c0] (some required) = some [] := by
      rw [IndependentTypeOutput.structural]
      have hfields :
          (List.range ([.const (.number "1"), .var c0] : List TypeTerm).length).map
            (fun index => (Term.var (freshSupply [3] index) : TypeTerm)) =
          [.var f0, .var f1] := rfl
      simp only [hfields, hunify1]
      exact hargs
    have hvar : IndependentTypeOutput.isVariable subject = false := rfl
    have hlit : IndependentTypeOutput.literal subject = none := rfl
    have hallow : IndependentTypeOutput.allowsRow (some required) = true := rfl
    rw [candidates, hvar, hlit, hel]
    simp only [Bool.false_eq_true, ↓reduceIte, bind, Option.bind, Option.pure_def,
      hfn1, List.isEmpty_nil, hallow, Bool.and_self, hfn2, hstruct]
    rfl
  change step library freshSupply (run library freshSupply 2) [] subject (some required) = some []
  have hnotundef : isUndefined required = false := rfl
  rw [step]
  · change (candidates library freshSupply (run library freshSupply 2) [] subject (some required) >>=
      fun answers =>
        if (isUndefined required && answers.isEmpty) = true then
          candidates library freshSupply (run library freshSupply 2) [] subject none >>=
            fun all => pure (if all.isEmpty = true then [undefinedType] else [])
        else pure answers) = some []
    rw [hcands, hnotundef]
    rfl
  · intro _ h
    cases h

theorem fresh_then_late_match_is_different :
    observations ((run library freshSupply 3 [] subject none).map (matched required)) =
      some [some ["Number", "String"]] := by
  cbv

theorem number_has_no_undefined_answer :
    run [] freshSupply 1 [] (.const (.number "1")) (some undefinedType) = some [] := by
  cbv

theorem undeclared_symbol_has_undefined_answer :
    run [] freshSupply 1 [] (named "unregistered") (some undefinedType) = some [undefinedType] := by
  cbv

theorem incomplete_query_is_not_empty :
    run [] freshSupply 0 [] (.const (.number "1")) (some undefinedType) = none := rfl

theorem root_alias_requirement_still_uses_fresh_mode :
    run library freshSupply 3 [] subject (some (.var (callerName 0))) =
      run library freshSupply 3 [] subject none := rfl

def variableDomainLibrary : List Declaration :=
  [⟨0, .symbol "V", row [named "->", .var 0, .var 0]⟩]

theorem instantiated_undefined_does_not_remove_domain_guard :
    run variableDomainLibrary freshSupply 3 []
      (row [named "V", .const (.number "1")]) (some undefinedType) = some [] := by cbv

def uncheckedDomainLibrary : List Declaration :=
  [⟨0, .symbol "U", row [named "->", undefinedType, named "Tag"]⟩]

theorem literal_undefined_domain_skips_its_query :
    run uncheckedDomainLibrary freshSupply 1 []
      (row [named "U", .const (.number "1")]) (some (named "Tag")) = some [named "Tag"] := by cbv

end Mettapedia.Languages.MeTTa.PeTTa.StableIntrinsicTypeQuery.Controls
