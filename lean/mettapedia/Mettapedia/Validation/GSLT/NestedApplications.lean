module

public import Mettapedia.GSLT.Compilation.Correctness.TypedOccurrenceReader
public import Mettapedia.GSLT.LanguageDef.ModuleSource.Commands
meta import Mettapedia.GSLT.Compilation.Correctness.TypedOccurrenceReader

/-!
# Applications below a formal's argument

Compose calls f with the result of g, and g requires two arguments.
Keeping only one argument, omitting both or supplying the wrong type
is an error even though the outer occurrence of f has the right shape.
-/

@[expose] public section

set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

namespace Mettapedia.Validation.GSLT.NestedApplications

open Mettapedia.OSLF.MeTTaIL
open Syntax
open Mettapedia.GSLT.LanguageDef.ModuleSource
open Mettapedia.GSLT.Compilation.Correctness
open ContextualApplications (lower addressed)
open DeclaredApplications (applyAt)

section
open scoped Mettapedia.GSLT.LanguageDef.ModuleSource.Commands
#module_file "../../../../../metta/gslt/examples/ContextualArguments.module"
end

def input : Option LanguageDef.Source :=
  (withEntry ContextualArguments.library ContextualArguments.module
    (fun name v => .ok (represent name v))).toOption

def t := TypeExpr.base "T"
def n := Pattern.fvar "n"
def m := Pattern.fvar "m"
def nested := applyAt "g" [n,m]
def scope := Pattern.lambda (some "x") (applyAt "f" [.bvar 0])
def pair := Pattern.lambda (some "u") (.lambda (some "v") (applyAt "g" [.bvar 0,.bvar 1]))
def lhs := Pattern.apply "Mix" [scope,pair,m,n]
def condition (p : Pattern) := Premise.congruence (.apply "Same" [applyAt "f" [p],n]) n
def compose (p : Pattern) : RewriteRule :=
  ⟨"Compose",[("f",.arrow t t),("g",.arrow t (.arrow t t)),("m",t),("n",t)],
   [condition p],lhs,.apply "A" [],none⟩

theorem written : (input.bind (fun l => l.rewrites[3]?)) = some (compose nested) := by
  decide +kernel

def accepted (p : Pattern) := (lower (compose p)).toOption.isSome

theorem full : accepted nested ∧ accepted n ∧ accepted (applyAt "g" [n,n]) := by
  decide +kernel

theorem omitted : ¬ accepted (.fvar "g") ∧ ¬ accepted (applyAt "g" [n]) ∧
    ¬ accepted (applyAt "g" [n,m,n]) ∧ ¬ accepted (.fvar "z") := by
  decide +kernel

theorem deeper :
    ¬ accepted (.apply "Pair" [n,applyAt "g" [m]]) ∧
    ¬ accepted (.subst n (applyAt "g" [n])) ∧
    ¬ accepted (.collection .hashBag [applyAt "g" [m]] none) := by
  decide +kernel

def ascribed (p : Pattern) : RewriteRule :=
  let r := compose p
  {r with
    typeContext := ("z",.base "Other") :: r.typeContext
    premises := [.relationQuery "Given" [.fvar "z"],condition p]}

theorem wrong_argument : (lower (ascribed (applyAt "g" [n,.fvar "z"]))).toOption = none := by
  decide +kernel

/-- Bypassing the surface and supplying an already addressed rule
does not bypass validation of arguments in its substitutions. -/
def submitted (p : Pattern) : Option (Bool × Bool) := do
  let r ← (addressed .rewrite (compose p)).toOption
  return ((lower r).toOption.isSome, (TypedOccurrenceReader.written r).toOption.isSome)

theorem direct :
    submitted nested = some (true,true) ∧
    submitted (applyAt "g" [n]) = some (false,false) ∧
    submitted (.fvar "g") = some (false,false) := by
  decide +kernel

def quantified (p : Pattern) :=
  let r := compose p
  {r with
    typeContext := ("xs",.collection .hashBag t) :: r.typeContext
    left := .apply "Pack" [.fvar "xs",lhs]
    premises := [.forAll "xs" "g" (condition p)]}

theorem shadow :
    (lower (quantified (.fvar "g"))).toOption.isSome ∧
    (lower (quantified nested)).toOption.isNone := by decide +kernel

end Mettapedia.Validation.GSLT.NestedApplications

#print axioms Mettapedia.Validation.GSLT.NestedApplications.direct
#print axioms Mettapedia.Validation.GSLT.NestedApplications.shadow
