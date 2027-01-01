module

public import Mettapedia.GSLT.Compilation.Correctness.CarrierChoices
public import Mettapedia.GSLT.Compilation.Correctness.ModuleEntries

/-!
# Collection carriers at an authored module entry

A written application K(M) fixes its display carrier K, even when the
underlying pattern is the collection M. A literal M by itself can use
any declared carrier of its kind. The two readings agree on the
underlying pattern at every premise, endpoint and remainder argument.

The language of a module keeps its source index. Checking a choice
uses the same source position before and after the projection of
collection labels. Typed reconstruction checks the sorts separately.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.ModuleGrammar.Entry

open Mettapedia.OSLF.MeTTaIL
open Syntax
open Mettapedia.GSLT.LanguageDef.ModuleSource
open CarrierChoices (Prepared Selection parts)

variable (e : Entry) (l : LanguageDef.Source)

/-- Both views normalize the same declarations, including binder names.
The first keeps the explicit head K of a bare collection K(M). -/
def labelled : LanguageDef.Source := normalizeSyntax (presented e.name e.value)

theorem projection :
    ContextualApplications.language (normalizeSyntax
      (CoreReduction.unwrapLanguage (presented e.name e.value))) = .ok e.language :=
  e.checked

def labelledAt (source : LanguageDef.Source) (i : Nat) : Option Prepared := do
  let r ← source.rewrites[i]?
  let t ← (ContextualApplications.lower r).toOption
  (DeclaredApplications.prepare t).toOption

abbrev sourceAt (i : Nat) : Option Prepared := labelledAt e.labelled i

def rawAt (i : Nat) : Option Prepared := do
  let r ← e.language.rewrites[i]?
  (DeclaredApplications.prepare r).toOption

def permitsAt (source : LanguageDef.Source) (i : Nat) (cs : List (CollectionViews.Choice l)) : Bool :=
  match labelledAt source i, e.rawAt i with
  | some source, some raw =>
    match CollectionViews.apply (l := l) raw cs with
    | .error _ => false
    | .ok chosen => CarrierChoices.selects (CoreReduction.bareLabels l) source raw chosen
  | _,_ => false

abbrev retainsAt (i : Nat) (cs : List (CollectionViews.Choice l)) : Bool :=
  e.permitsAt l e.labelled i cs

def RespectsAt (i : Nat) (cs : List (CollectionViews.Choice l)) : Prop :=
  ∃ source raw chosen, e.sourceAt i = some source ∧ e.rawAt i = some raw ∧
    CollectionViews.apply (l := l) raw cs = .ok chosen ∧
    Selection (CoreReduction.bareLabels l) source raw chosen

/-- The selected carrier list can be replayed and reconstructs the
application at every written head. Its erased terms are precisely
the ones at the same occurrence of the module. -/
theorem retainsAt_iff (i : Nat) (cs : List (CollectionViews.Choice l)) :
    e.retainsAt l i cs ↔ e.RespectsAt l i cs := by
  unfold retainsAt permitsAt RespectsAt sourceAt
  cases h : labelledAt e.labelled i with
  | none => simp
  | some source =>
    cases raw : e.rawAt i with
    | none => simp
    | some p =>
      cases selected : CollectionViews.apply (l := l) p cs with
      | error msg => simp [selected]
      | ok v => simp [selected,CarrierChoices.selects_iff]

theorem chosen_at {i : Nat} {cs : List (CollectionViews.Choice l)}
    (ok : e.retainsAt l i cs) {source : Prepared} (found : e.sourceAt i = some source)
    {j : Nat} {label : String} {xs : List Pattern}
    (fixed : (parts source)[j]? = some (.apply label xs)) :
    ∃ raw chosen ys, e.rawAt i = some raw ∧
      CollectionViews.apply (l := l) raw cs = .ok chosen ∧
      (parts chosen)[j]? = some (.apply label ys) ∧
      xs.map (CoreReduction.unwrap (CoreReduction.bareLabels l)) =
        ys.map (CoreReduction.unwrap (CoreReduction.bareLabels l)) := by
  obtain ⟨_,raw,chosen,original,view,selected,h⟩ := (e.retainsAt_iff l i cs).mp ok
  obtain rfl := Option.some.inj (original.symm.trans found)
  obtain ⟨ys,position,inside⟩ := CarrierChoices.fixed_at _ h fixed
  refine ⟨raw,chosen,ys,view,selected,position,?_⟩
  simpa only [CoreReduction.unwrapList_eq_map] using CarrierChoices.erased_list _ inside

end Mettapedia.GSLT.Compilation.Correctness.ModuleGrammar.Entry

#print axioms Mettapedia.GSLT.Compilation.Correctness.ModuleGrammar.Entry.chosen_at
