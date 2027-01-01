module

public import Mettapedia.GSLT.LanguageDef.ModuleSource.Elaborate

/-! # Checking both public views of an elaborated entry

A source certificate can share its evaluated syntax across sort inference,
binding installation and both projections. The stages agree with the
ordinary elaborator for every library, application policy and module.
-/

@[expose] public section

set_option autoImplicit false
namespace Mettapedia.GSLT.LanguageDef.ModuleSource.CheckedViews
open Mettapedia.OSLF.MeTTaIL.Syntax

def rows (name : String) (value : Value) : Except Error LanguageDef.Source :=
  match BinderArity.first? (flattenRaw name value) with
  | some fault => .error (.binderArity fault)
  | none => .ok (represent name value)

def inferOutput (language : LanguageDef.Source) : Option (LanguageDef.Source × List LogicRelationDecl) :=
  (inferSorts language).toOption.bind fun v =>
    (CheckedBindingRead.install v.2.1.relationDeclarations v.1).toOption.map (·,v.2.1.relationDeclarations)

def views (lib : List (String × «Module»)) (m : «Module») (policy : ApplicationPolicy := .nominal) :=
  (elaborateWithLogic lib m policy).toOption.map (fun v => (v.1,v.2.1.relationDeclarations))

/-- The public stage reads applications before inferring the sorts
of their result positions. The source remains available to compare
each application with the addresses in the final declaration. -/
def readOutput (language : LanguageDef.Source) : Option (LanguageDef.Source × List LogicRelationDecl) := do
  let addressed ← (ContextualApplications.language language).toOption
  let total ← (inferSorts (interpreted language addressed)).toOption
  let sigs := total.2.1.relationDeclarations
  let output ← (AppliedDeclarations.install sigs language total.1).toOption
  return (output,sigs)

private theorem unchanged {l : LanguageDef.Source} {total : LogicExtension.layer.Total}
    (sorted : inferSorts l = .ok total) :
    AppliedDeclarations.install total.2.1.relationDeclarations l total.1 =
      CheckedBindingRead.install total.2.1.relationDeclarations total.1 := by
  obtain ⟨_,middle,_,eqs,rs,_⟩ := inferSorts_spec sorted
  obtain ⟨first,laws⟩ := inferEquationSorts_spec eqs
  obtain ⟨last,rules⟩ := inferRuleSorts_spec rs
  refine AppliedDeclarations.unchanged ?_ ?_
  · have same : middle.rewrites = l.rewrites := by rw [first]
    rw [← same]
    exact rules.imp (by rintro r _ ⟨_,_,rfl⟩; rfl)
  · have same : total.1.equations = middle.equations := by rw [last]
    rw [same]
    exact laws.imp (by rintro r _ ⟨_,_,rfl⟩; rfl)

theorem ordinary {l : LanguageDef.Source} (unchangedSites : ContextualApplications.language l = .ok l) :
    readOutput l = inferOutput l := by
  simp only [readOutput,unchangedSites,Except.toOption,bind,Option.bind,interpreted,↓reduceIte]
  unfold inferOutput
  cases h : inferSorts l with
  | error err => rfl
  | ok pair =>
    simp only [Except.toOption,unchanged h,Option.bind]
    cases CheckedBindingRead.install pair.2.1.relationDeclarations pair.1 <;> rfl

theorem source_projection (l : LanguageDef.Source) :
    (readSource l).toOption.map (fun v => (v.1,v.2.1.relationDeclarations)) =
      readOutput l := by
  unfold readSource readOutput
  cases e : ContextualApplications.language l with
  | error msg => rfl
  | ok addressed =>
    have ready : (Except.ok addressed : Except String _).toOption = some addressed := rfl
    simp only [ready,bind,Option.bind,Except.bind]
    cases h : inferSorts (interpreted l addressed) with
    | error err => rfl
    | ok pair =>
      rcases pair with ⟨language,program,evidence⟩
      have sorted : (Except.ok ⟨language,program,evidence⟩ :
          Except Error LogicExtension.layer.Total).toOption = some ⟨language,program,evidence⟩ := rfl
      simp only [sorted]
      split
      · rename_i reason fixed
        conv_rhs => rw [fixed]
        rfl
      · rename_i out fixed
        conv_rhs => rw [fixed]
        rfl

theorem projectedValue (name : String) (value : Value) (arity : BinderArity.first? (flattenRaw name value) = none) :
    (elaborateValue name value).toOption.map (fun v => (v.1,v.2.1.relationDeclarations)) =
      readOutput (represent name value) := by
  simp only [elaborateValue,arity,source_projection]

theorem value_views (name : String) (value : Value) :
    (elaborateValue name value).toOption.map (fun v => (v.1,v.2.1.relationDeclarations)) =
      (rows name value).toOption.bind readOutput := by
  unfold rows
  cases h : BinderArity.first? (flattenRaw name value) with
  | none =>
    conv_rhs => simp only [Except.toOption, Option.bind_some]
    exact projectedValue name value h
  | some fault => simp [elaborateValue,h,Except.toOption]

theorem stages (lib : List (String × «Module»)) (m : «Module») (policy : ApplicationPolicy := .nominal) :
    views lib m policy = (withEntry lib m rows policy).toOption.bind readOutput := by
  unfold views elaborateWithLogic withEntry
  cases he : m.entry with
  | none => rfl
  | some e =>
    rcases e with ⟨path,args⟩
    cases ha : applyTheory lib m path args policy with
    | error err => simp only [ha, bind, Except.bind]; rfl
    | ok selected =>
      rcases selected with ⟨name,value⟩
      simpa only [ha, bind, Except.bind] using value_views name value

theorem projections (lib : List (String × «Module»)) (m : «Module») (policy : ApplicationPolicy := .nominal) :
    (elaborate lib m policy).toOption = (views lib m policy).map Prod.fst ∧
    ((elaborateWithLogic lib m policy).map (fun v => v.2.1.relationDeclarations)).toOption =
      (views lib m policy).map Prod.snd := by
  unfold elaborate views
  cases elaborateWithLogic lib m policy <;> exact ⟨rfl,rfl⟩

theorem of_rows {lib : List (String × «Module»)} {m : «Module»} {policy : ApplicationPolicy}
    {raw language : LanguageDef.Source} {sigs : List LogicRelationDecl}
    (source : (withEntry lib m rows policy).toOption = some raw)
    (inferred : readOutput raw = some (language,sigs)) :
    (elaborate lib m policy).toOption = some language ∧
    ((elaborateWithLogic lib m policy).map (fun v => v.2.1.relationDeclarations)).toOption = some sigs := by
  have pair : views lib m policy = some (language,sigs) := by
    rw [stages lib m policy,source,Option.bind_some,inferred]
  obtain ⟨left,right⟩ := projections lib m policy
  rw [left,right,pair]
  exact ⟨rfl,rfl⟩

end Mettapedia.GSLT.LanguageDef.ModuleSource.CheckedViews
