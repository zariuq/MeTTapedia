module

public import Mettapedia.GSLT.LanguageDef.ModuleSource.StaticApplication
public import Mettapedia.GSLT.LanguageDef.ModuleSource.Commands

/-! # Identity inclusions during theory application

An independently authored signature can be passed intact. A different
argument sort, a required behavioral rule, and a collision introduced by
the receiving body each produce a distinct observable boundary.
-/

@[expose] public section

set_option autoImplicit false
namespace Mettapedia.GSLT.LanguageDef.ModuleSource.StaticApplication.Controls

open Mettapedia.OSLF.MeTTaIL.Syntax
open scoped Commands

open Mettapedia.OSLF.MeTTaIL.LanguageDefDSL in
Module InterfaceExample {
  Theory Required() { Types { A; } Terms { Mark . a:A |- "m" a : A; } }
  Theory Independent() { Types { A; B; } Terms { Mark . a:A |- "m" a : A; } }
  Theory Wrong() { Types { A; B; } Terms { Mark . a:B |- "m" a : A; } }
  Theory Behavior() { Required() Rewrites { Stay : (Mark x) ~> (Mark x); } }
  Theory More() { Independent() Rewrites { Stay : (Mark x) ~> (Mark x); Strip : (Mark x) ~> x; } }
  Theory Changed() { Independent() Rewrites { Stay : (Mark x) ~> x; } }
  Theory TextContract() { Required() Terms { comment "--"; } }
  Theory UsesText(base: TextContract) { base }
  Theory Reads(base: Required) { base }
  Theory NeedsBehavior(base: Behavior) { base }
  Theory Conflicts(base: Required) { base Terms { Mark . a:A |- "m" a : A; } }
  theory Reads(Independent())
}

def apply (atTheory argument : String) (p : ApplicationPolicy) :=
  applyTheory [] InterfaceExample.module [atTheory] [.apply [argument] []] p

def included := (apply "Reads" "Independent" .staticInclusion).toOption.map Prod.snd
def original := (applyTheory [] InterfaceExample.module ["Independent"] []).toOption.map Prod.snd

theorem nominal_and_structural :
    ((apply "Reads" "Independent" .nominal) matches .error (.notInstance _ "base" "InterfaceExample.Required")) = true ∧
    included.isSome = true := by decide_cbv

/-- Declarations retain their exact origin identities. Only the invoked
body is a new nominal instance; the independent actual does not acquire
the formal's nominal brand. -/
theorem origins_and_instances :
    (included.map (·.entries)) = (original.map (·.entries)) ∧
    included.map (·.instanceOf) = some ["InterfaceExample.Reads","InterfaceExample.Independent"] := by decide +kernel

theorem different_domain :
    ((apply "Reads" "Wrong" .staticInclusion) matches .error (.notInstance _ "base" "InterfaceExample.Required")) = true := by
  decide_cbv

theorem behavior_requires_its_evidence :
    ((apply "NeedsBehavior" "Independent" .staticInclusion) matches .error (.notInstance _ "base" "InterfaceExample.Behavior")) = true ∧
    (apply "NeedsBehavior" "Behavior" .nominal).toOption.isSome = true := by decide_cbv

/-- The declarations admit the identity inclusion, but that proof does
not supply the tokenizer required by the formal. -/
theorem lexical_requirement :
    (do
      let (label,r) ← (applyTheory [] InterfaceExample.module ["TextContract"] []).toOption
      let (_,s) ← (applyTheory [] InterfaceExample.module ["Independent"] []).toOption
      return StaticInterface.check (represent label r) (represent label s)) = some true ∧
    ((apply "UsesText" "Independent" .staticInclusion) matches .error (.notInstance _ "base" _)) = true := by
  decide_cbv

/-- The extra Strip rule is permitted alongside the required self-step.
Replacing the required self-step by Strip, even under its original label,
fails the positive interface check. -/
theorem extra_or_replaced_rule :
    (apply "NeedsBehavior" "More" .positiveInclusion).toOption.isSome = true ∧
    ((apply "NeedsBehavior" "More" .staticInclusion) matches .error (.notInstance _ "base" _)) = true ∧
    ((apply "NeedsBehavior" "Changed" .positiveInclusion) matches .error (.notInstance _ "base" _)) = true := by
  decide_cbv

theorem collision_and_arity :
    ((apply "Conflicts" "Independent" .staticInclusion) matches .error (.collision _)) = true ∧
    ((applyTheory [] InterfaceExample.module ["Reads"] [] .staticInclusion) matches .error (.arity _ 1 0)) = true := by
  decide_cbv

end Mettapedia.GSLT.LanguageDef.ModuleSource.StaticApplication.Controls
