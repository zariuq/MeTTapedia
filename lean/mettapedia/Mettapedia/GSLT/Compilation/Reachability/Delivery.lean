module

public import Mettapedia.GSLT.LanguageDef.LayeredDefinition
public import Mettapedia.GSLT.LanguageDef.ModuleSource.DeclaredApplications
public import Mettapedia.OSLF.MeTTaIL.ExplicitSubstitution
public import Mettapedia.OSLF.MeTTaIL.ReflectiveSubstitution

/-!
# Reflective delivery through a named continuation and a resource layer

An input binds a name. The matching continuation may be recorded as its
body or as a function of precisely that bound name. Applying the function
to the delivered quotation gives the same reflective substitution as
opening the body explicitly. Nothing here dequotes arbitrary literals.

The selection is local to the rule. Pairing its result with a purse
preserves the selection and instantiates the resource by ordinary binding
application when the price contains no substitution sites.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Reachability.Delivery

open Mettapedia.OSLF.MeTTaIL
open Syntax Match Reflection ReflectiveSubstitution
open Mettapedia.GSLT.LanguageDef.LayeredDefinition
open Mettapedia.GSLT.LanguageDef.WellSorted (isObjectPattern isObjectPatternList)
open Mettapedia.GSLT.LanguageDef.ModuleSource.DeclaredApplications (applyAt)

variable (d : ReflectivePresentationDecl)

mutual
/-- Reflection changes binding application only at explicit substitutions. -/
theorem object : ∀ p : Pattern, isObjectPattern p = true →
    applyBindingsReflective d [] p = p ∧
    ∀ bs, applyBindingsReflective d bs p = applyBindings bs p
  | .bvar _, _ => by simp [applyBindingsReflective,applyBindings]
  | .fvar x, _ => by
    simp [applyBindingsReflective,applyBindings]
    intro bs
    cases bs.find? (·.1 == x) <;> rfl
  | .apply f xs, h => by
    obtain ⟨stable,same⟩ := objects xs h
    simp [applyBindingsReflective,applyBindings,stable,same]
  | .lambda name b, h => by
    obtain ⟨stable,same⟩ := object b h
    simp [applyBindingsReflective,applyBindings,stable,same]
  | .multiLambda n names b, h => by
    obtain ⟨stable,same⟩ := object b h
    simp [applyBindingsReflective,applyBindings,stable,same]
  | .subst _ _, h => by cases h
  | .collection k xs none, h => by
    obtain ⟨stable,same⟩ := objects xs (Bool.and_eq_true_iff.mp h).2
    simp [applyBindingsReflective,applyBindings,stable,same]
  | .collection _ _ (some _), h => by cases h

theorem objects : ∀ xs : List Pattern, isObjectPatternList xs = true →
    applyBindingsReflectiveList d [] xs = xs ∧
    ∀ bs, applyBindingsReflectiveList d bs xs = xs.map (applyBindings bs)
  | [], _ => by simp [applyBindingsReflectiveList]
  | x :: xs, h => by
    obtain ⟨one,many⟩ := Bool.and_eq_true_iff.mp h
    obtain ⟨stable,same⟩ := object x one
    obtain ⟨stableRest,sameRest⟩ := objects xs many
    constructor
    · rw [applyBindingsReflectiveList,stable,stableRest]
    · intro bs
      rw [applyBindingsReflectiveList,same,sameRest,List.map_cons]
end

/-- The selected argument must be the immediate binder. This also covers
shadowing of an older name. An outer dependency never passes this test. -/
theorem local_argument (outer : List (Option String)) (binder argument : String) :
    CoreReduction.bindNames (some binder :: outer) (.fvar argument) = .bvar 0 ↔
      binder = argument := by
  rw [CoreReduction.bindNames,List.findIdx?_cons]
  by_cases same : binder = argument
  · simp [same]
  · simp only [beq_iff_eq, Option.some.injEq, ite_eq_right same]
    cases outer.findIdx? (· == some argument) <;> simp [same]

/-- Expose the application at the chosen site after matching. -/
def site : Pattern → Pattern
  | .apply label args => CoreReduction.applicationOf label args
  | t => t

/-- The selected function has one dependency. Its argument is the
selected quotation, with the payload still visible to substitution. -/
theorem named {p q : String} (different : q ≠ p) (binder : Option String)
    {body payload : Pattern} (hb : isObjectPattern body = true) (hq : isObjectPattern payload = true) :
    applyBindingsReflective d []
      (site (applyBindings [(p,.lambda binder body),(q,payload)]
        (applyAt p [.apply d.quoteConstructor [.fvar q]]))) =
    applyBindingsReflective d [(p,body),(q,payload)]
      (.subst (.fvar p) (.apply d.quoteConstructor [.fvar q])) := by
  have cmp : (p == q) = false := by simp [Ne.symm different]
  have got := (object d body hb).1
  have sent := (object d payload hq).1
  simp [site, applyAt, applyBindings, cmp, CoreReduction.applicationOf_evalHead,
    CoreReduction.applicationSubst?, applyBindingsReflective, applyBindingsReflectiveList,got,sent]

/-- The very same selection survives the layer's extra parameters and
premises, since the clause keeps its identity. -/
theorem under_layer (profile : ReflectionProfile) (w : Purse) (toll : Toll) (r : RewriteRule)
    (selected : substitutionPresentationForRule? profile r = some d) (bs : Bindings)
    (plain : isObjectPattern (toll.leaves.fill (.fvar (w.var (stepCount r.premises)))) = true) :
    applyBindingsForRuleUsing profile (withPurse w toll r) bs =
      w.beside (applyBindingsForRuleUsing profile r bs)
        (applyBindings bs (toll.leaves.fill (.fvar (w.var (stepCount r.premises))))) := by
  have keep : substitutionPresentationForRule? profile (withPurse w toll r) = some d := by
    simpa only [substitutionPresentationForRule?,reflectiveRuleForRule?,withPurse] using selected
  rw [applyBindingsForRuleUsing,applyBindingsForRuleUsing,keep,selected]
  simp only [withPurse,Purse.beside,applyBindingsReflective,applyBindingsReflectiveList,
    (object d _ plain).2 bs]

end Mettapedia.GSLT.Compilation.Reachability.Delivery
