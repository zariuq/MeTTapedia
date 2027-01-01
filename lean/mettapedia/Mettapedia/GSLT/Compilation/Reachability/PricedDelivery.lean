module

public import Mettapedia.GSLT.Compilation.Reachability.Delivery
public import Mettapedia.GSLT.LanguageDef.ReflectionExtension

/-!
# An applied receiver in the priced communication rule

Compare the rule from the ρ presentation, paired with a layer by
`withPurse`, with applying the captured continuation directly. The
rest of the soup, the matched purse and any extra parameters are
arbitrary. The premise concerns just the price left by this step.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Reachability.Delivery.Rho

open Mettapedia.OSLF.MeTTaIL
open Syntax Match ReflectiveSubstitution
open Mettapedia.GSLT.LanguageDef.LayeredDefinition
open Mettapedia.GSLT.LanguageDef.ReflectionExtension (rhoReflectionProfile)
open Mettapedia.GSLT.LanguageDef.WellSorted (isObjectPattern)
open Mettapedia.GSLT.LanguageDef.ModuleSource.DeclaredApplications (applyAt)

abbrev profile := rhoReflectivePresentation.toReflectivePresentationDecl

def applied (binder : Option String) (body payload : Pattern) : Pattern :=
  applyBindingsReflective profile []
    (site (applyBindings [("p",.lambda binder body),("q",payload)]
      (applyAt "p" [.apply "NQuote" [.fvar "q"]])))

def supply (body payload : Pattern) (others : List Pattern) (extra : Bindings) : Bindings :=
  ("p",body) :: ("q",payload) :: ("rest",.collection .hashBag others none) :: extra

theorem paid_application (w : Purse) (toll : Toll) (binder : Option String)
    {body payload : Pattern} (hb : isObjectPattern body = true) (hq : isObjectPattern payload = true)
    (others : List Pattern) (extra : Bindings)
    (plain : isObjectPattern (toll.leaves.fill (.fvar (w.var 0))) = true) :
    applyBindingsForRuleUsing rhoReflectionProfile (withPurse w toll rhoCommRewrite)
        (supply body payload others extra) =
      w.beside (.collection .hashBag (applied binder body payload :: others) none)
        (applyBindings (supply body payload others extra) (toll.leaves.fill (.fvar (w.var 0)))) := by
  have selected : substitutionPresentationForRule? rhoReflectionProfile rhoCommRewrite =
      some profile := by decide +kernel
  have beta := named profile (p := "p") (q := "q") (by decide) binder hb hq
  rw [under_layer profile _ _ _ _ selected _ plain]
  congr 1
  change _ = Pattern.collection .hashBag
    (applyBindingsReflective profile []
      (site (applyBindings [("p",.lambda binder body),("q",payload)]
        (applyAt "p" [.apply profile.quoteConstructor [.fvar "q"]]))) :: others) none
  rw [beta,applyBindingsForRuleUsing,selected]
  simp [rhoCommRewrite,applyBindingsReflective,applyBindingsReflectiveList,supply,profile,
    rhoReflectivePresentation]

def nil : Pattern := .apply "PZero" []
def drop (p : Pattern) : Pattern := .apply "PDrop" [p]
def literal : Pattern := drop (.apply "NQuote" [nil])

theorem delivered_only :
    applied (some "x") (drop (.bvar 0)) nil = nil ∧
    applied (some "x") literal nil = literal ∧ literal ≠ nil := by
  decide +kernel

theorem under_binder :
    applied (some "x") (.lambda (some "y") (drop (.bvar 1))) nil = .lambda (some "y") nil ∧
    applied (some "x") (.lambda (some "y") (drop (.bvar 0))) nil =
      .lambda (some "y") (drop (.bvar 0)) := by
  decide +kernel

end Mettapedia.GSLT.Compilation.Reachability.Delivery.Rho
