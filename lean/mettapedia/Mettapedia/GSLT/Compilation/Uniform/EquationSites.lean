module

public import Mettapedia.GSLT.LanguageDef.SortedEquationInstance
public import Mettapedia.GSLT.LanguageDef.WellSortedFillInversion
public import Mettapedia.OSLF.MeTTaIL.GeneralTypedSitesGenerator

/-!
# Equation moves through generated typed sites

The site generator retains the occurrence address and declaration choices.
A root equation fires at the site's binder context and type. The site's
zipper determines the result, and the same typed descent reads the move back.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Uniform.EquationSites

open Mettapedia.GSLT.LanguageDef.EquationSemantics
open Mettapedia.GSLT.LanguageDef.GeneralTypedOccurrence (Licensed)
open Mettapedia.GSLT.LanguageDef.WellSorted
open Mettapedia.OSLF.MeTTaIL.Syntax
open Mettapedia.OSLF.MeTTaIL.ContextualStep (BasePremiseEvaluator)
open Mettapedia.OSLF.MeTTaIL.DerivedContexts (OneHoleContext)
open Mettapedia.OSLF.MeTTaIL.GeneralTypedSites (OperationalPermissions SiteData generate generate_spec generate_typedAt_iff)

universe u

abbrev RootStep (Witness : Type u) := Witness → List TypeExpr → TypeExpr → Pattern → Pattern → Prop

variable {Witness : Type u}

/-- A generated typed site and a witnessed firing of the root equation relation. -/
def Fires (root : RootStep Witness) (language : LanguageDef.Source) (permissions : OperationalPermissions)
    (bound : List TypeExpr) (type : TypeExpr) (source : Pattern)
    (site : SiteData) (witness : Witness) (contractum : Pattern) : Prop :=
  site ∈ generate language FreeTypeContext.empty permissions bound type source ∧
    root witness site.focusBound site.focusType site.focus contractum

variable {root : RootStep Witness} {base : BasePremiseEvaluator} {language : LanguageDef.Source}
  {permissions : OperationalPermissions} {bound : List TypeExpr} {type : TypeExpr}

/-- Each choice uses exactly the carrier and address licensed by its site. -/
theorem fires_iff_licensed {source contractum : Pattern} {site : SiteData} {witness : Witness} :
    Fires root language permissions bound type source site witness contractum ↔
      Licensed language FreeTypeContext.empty permissions bound type source site ∧
        root witness site.focusBound site.focusType site.focus contractum :=
  (generate_spec language FreeTypeContext.empty permissions bound type source site).and Iff.rfl

/-- Read a move at a generated site back through the formation of that site. -/
theorem readback
    (rootSound : ∀ w b ty p q, root w b ty p q →
      RepresentationCompatible p q ∧ SortedEquationGenerator base language b ty p q)
    {source : Pattern} {site : SiteData} {witness : Witness} {contractum : Pattern}
    (firing : Fires root language permissions bound type source site witness contractum) :
    SortedEquationContextStep base language bound type source (site.context.fill contractum) := by
  obtain ⟨licensed, rooted⟩ := fires_iff_licensed.mp firing
  obtain ⟨compatible, generator⟩ := rootSound _ _ _ _ _ rooted
  rw [← licensed.source_eq]
  exact .inContext site.context licensed.typedAt compatible generator

/-- A permitted typed descent gives a generated site of exactly the same
occurrence and focus. The root relation supplies the local move at that site. -/
theorem realize
    (rootComplete : ∀ b ty p q, RepresentationCompatible p q →
      SortedEquationGenerator base language b ty p q → ∃ witness, root witness b ty p q)
    {redex contractum : Pattern} {context : OneHoleContext} {focusBound : List TypeExpr}
    {focusType : TypeExpr}
    (selected : TypedAt language FreeTypeContext.empty redex context bound type focusBound focusType)
    (object : isObjectPattern (context.fill redex) = true)
    (permitted : permissions.permitsContext context = true)
    (compatible : RepresentationCompatible redex contractum)
    (generator : SortedEquationGenerator base language focusBound focusType redex contractum) :
    ∃ site witness, Fires root language permissions bound type (context.fill redex) site witness contractum ∧
      site.context = context ∧ site.focus = redex ∧ site.focusBound = focusBound ∧ site.focusType = focusType := by
  obtain ⟨site, member, contextEq, focusEq, boundEq, typeEq⟩ :=
    (generate_typedAt_iff language FreeTypeContext.empty permissions bound focusBound type focusType redex context).mpr
      ⟨selected, object, permitted⟩
  obtain ⟨witness, rooted⟩ := rootComplete _ _ _ _ compatible generator
  refine ⟨site, witness, ⟨member, ?_⟩, contextEq, focusEq, boundEq, typeEq⟩
  rw [focusEq, boundEq, typeEq]
  exact rooted

private theorem all_permits_of_object (context : OneHoleContext) {focus : Pattern}
    (object : isObjectPattern (context.fill focus) = true) :
    OperationalPermissions.all.permitsContext context = true := by
  induction context with
  | hole => rfl
  | apply label before inner after ih =>
      have child := isObjectPatternList_append_cons (before := before) (after := after)
        (middle := inner.fill focus) (by simpa only [OneHoleContext.fill, isObjectPattern] using object)
      simpa [OperationalPermissions.permitsContext, OperationalPermissions.all, OperationalPermissions.permitsArgument]
        using ih child
  | lambda binder inner ih =>
      have child : isObjectPattern (inner.fill focus) = true := by
        simpa only [OneHoleContext.fill, isObjectPattern] using object
      simpa [OperationalPermissions.permitsContext, OperationalPermissions.all] using ih child
  | multiLambda arity binders inner ih =>
      have child : isObjectPattern (inner.fill focus) = true := by
        simpa only [OneHoleContext.fill, isObjectPattern] using object
      simpa [OperationalPermissions.permitsContext, OperationalPermissions.all] using ih child
  | substBody _ _ _ => simp [OneHoleContext.fill, isObjectPattern] at object
  | substReplacement _ _ _ => simp [OneHoleContext.fill, isObjectPattern] at object
  | collection kind before inner after rest ih =>
      simp only [OneHoleContext.fill, isObjectPattern, Bool.and_eq_true] at object
      have child := isObjectPatternList_append_cons object.2
      cases kind <;>
        simpa [OperationalPermissions.permitsContext, OperationalPermissions.all, object.1] using ih child

/-- With an exact root relation and all object contexts permitted, generated
sites realize exactly the sorted contextual equations. -/
theorem move_iff
    (rootExact : ∀ b ty p q, (∃ witness, root witness b ty p q) ↔
      RepresentationCompatible p q ∧ SortedEquationGenerator base language b ty p q)
    {source target : Pattern} (object : isObjectPattern source = true) :
    (∃ site witness contractum, Fires root language .all bound type source site witness contractum ∧
      target = site.context.fill contractum) ↔
    SortedEquationContextStep base language bound type source target := by
  constructor
  · rintro ⟨site, witness, contractum, firing, rfl⟩
    exact readback (fun w b ty p q rooted => (rootExact b ty p q).mp ⟨w, rooted⟩) firing
  · intro step
    cases step with
    | inContext context selected compatible generator =>
        obtain ⟨site, witness, firing, contextEq, _, _, _⟩ := realize
          (permissions := .all) (fun b ty p q rep gen => (rootExact b ty p q).mpr ⟨rep, gen⟩)
          selected object (all_permits_of_object context object) compatible generator
        exact ⟨site, witness, _, firing, by rw [contextEq]⟩

#print axioms fires_iff_licensed
#print axioms readback
#print axioms realize
#print axioms move_iff

end Mettapedia.GSLT.Compilation.Uniform.EquationSites
