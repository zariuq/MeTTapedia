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

def rows (name : String) (value : Value) : Except Error LanguageDef :=
  match BinderArity.first? (flattenRaw name value) with
  | some fault => .error (.binderArity fault)
  | none => .ok (represent name value)

def inferOutput (language : LanguageDef) : Option (LanguageDef × List LogicRelationDecl) :=
  (inferSorts language).toOption.bind fun v =>
    (CheckedBindingRead.install v.2.1.relationDeclarations v.1).toOption.map (·,v.2.1.relationDeclarations)

def views (lib : List (String × «Module»)) (m : «Module») (policy : ApplicationPolicy := .nominal) :=
  (elaborateWithLogic lib m policy).toOption.map (fun v => (v.1,v.2.1.relationDeclarations))

theorem projectedValue (name : String) (value : Value) (arity : BinderArity.first? (flattenRaw name value) = none) :
    (elaborateValue name value).toOption.map (fun v => (v.1,v.2.1.relationDeclarations)) =
      inferOutput (represent name value) := by
  unfold elaborateValue inferOutput
  rw [arity]
  cases h : inferSorts (represent name value) with
  | error err => rfl
  | ok pair =>
    rcases pair with ⟨l,program,evidence⟩
    simp only [bind,Except.bind]
    split
    · rename_i reason fixed
      change none = (CheckedBindingRead.install program.relationDeclarations l).toOption.map (·,program.relationDeclarations)
      rw [fixed]
      rfl
    · rename_i out fixed
      change some (out,program.relationDeclarations) =
        (CheckedBindingRead.install program.relationDeclarations l).toOption.map (·,program.relationDeclarations)
      rw [fixed]
      rfl

theorem value_views (name : String) (value : Value) :
    (elaborateValue name value).toOption.map (fun v => (v.1,v.2.1.relationDeclarations)) =
      (rows name value).toOption.bind inferOutput := by
  unfold rows
  cases h : BinderArity.first? (flattenRaw name value) with
  | none =>
    conv_rhs => simp only [Except.toOption, Option.bind_some]
    exact projectedValue name value h
  | some fault => simp [elaborateValue,h,Except.toOption]

theorem stages (lib : List (String × «Module»)) (m : «Module») (policy : ApplicationPolicy := .nominal) :
    views lib m policy = (withEntry lib m rows policy).toOption.bind inferOutput := by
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
    {raw language : LanguageDef} {sigs : List LogicRelationDecl}
    (source : (withEntry lib m rows policy).toOption = some raw)
    (inferred : inferOutput raw = some (language,sigs)) :
    (elaborate lib m policy).toOption = some language ∧
    ((elaborateWithLogic lib m policy).map (fun v => v.2.1.relationDeclarations)).toOption = some sigs := by
  have pair : views lib m policy = some (language,sigs) := by
    rw [stages lib m policy,source,Option.bind_some,inferred]
  obtain ⟨left,right⟩ := projections lib m policy
  rw [left,right,pair]
  exact ⟨rfl,rfl⟩

end Mettapedia.GSLT.LanguageDef.ModuleSource.CheckedViews
