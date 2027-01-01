module

public import Mettapedia.GSLT.Compilation.Correctness.ParametricVisits
meta import Mettapedia.GSLT.Compilation.Correctness.ParametricVisits

/-!
# An inherited step and an opaque path in one declaration family

An inferred variable captures one binder on each side of an ordinary
step. A path at another ordinal retains its own claim and telescope.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.ParametricVisits.Examples

open Mettapedia.OSLF.MeTTaIL Syntax
open Mettapedia.GSLT.LanguageDef.ModuleSource

open Mettapedia.GSLT.LanguageDef.Parametric
open ParametricDecode (Rule Context)

def term := TypeExpr.base "Term"
def setOf := TypeExpr.collection .hashSet term

def op (label : String) (params : List TermParam) (category : String := "Term") : GrammarRule where
  label := label
  category := category
  params := params
  syntaxPattern := []

def lit := Pattern.collection .hashSet [] (some "xs")

def grammar := LanguageDef.Source.ofRows "Scoped"
  [.plain "Term",.plain "Pool",.plain "Other"]
  [op "A" [],op "Box" [.abstractionNamed (some "v") "body" (.arrow term term)],
    op "Tray" [.simple "items" setOf] "Pool",op "Shelf" [.simple "items" setOf] "Other",
    op "Take" [.simple "p" (.base "Pool")]]
  []
  [⟨"Beneath",[],[.congruence (.fvar "P") (.fvar "Q")],
    .apply "Box" [.lambda none (.fvar "P")],.apply "Box" [.lambda none (.fvar "Q")],none⟩,
   ⟨"Pick",[("xs",setOf)],[],.apply "Take" [lit],.apply "A" [],none⟩,
   ⟨"Open",[("xs",setOf)],[],lit,.apply "A" [],none⟩]

/-- An unrelated sort parameter on a declaration does not prevent
use of a field whose complete type is available. -/
def quantify {H : Sorts} : Scheme H Rule → Scheme H Rule
  | ⟨[],_,r⟩ => ⟨["t"],by decide,extend r⟩
  | s => s

def observe (H : Sorts) (claim : Judgments.Claim) : Scheme H Rule :=
  let t : Ty H (Parameter ["t"]) := .param ⟨"t",by simp⟩
  Scheme.mk ["t"] (by decide)
    {label := "Observe", context := [("z",t)],
     hypotheses := [.proving claim [t] (some (t,t)) (.bvar 0) (.bvar 0)],
     goal := .rewriting (.fvar "z") (.fvar "z")}

def context : Option Context := do
  let c ← (CollectionViews.vocabulary grammar).toOption
  let rs := c.signature.rules.map quantify ++ [observe _ .path]
  return ⟨c.families,{c.signature with rules := rs}⟩

def captured {H : Sorts} (s : Scheme H Rule) : Option (Scheme H Rule) := do
  let [.proving (.holds .step) [_] ends p q] := s.body.hypotheses | none
  guard (p = DeclaredApplications.applyAt "P" [.bvar 0])
  guard (q = DeclaredApplications.applyAt "Q" [.bvar 0])
  let some spec := s.body.bindings | none
  guard (spec.dependencies = [("P",[term]),("Q",[term])])
  return ⟨s.names,s.distinct,{s.body with hypotheses := [.proving (.holds .step) [] ends p q]}⟩

/-- A failed constraint extraction or inconsistent system excludes
the unaltered candidate at every depth. -/
def impossible {H : Sorts} (d : ParametricDecode.Declarations H) (s : Scheme H Rule) :=
  match SortInference.constraints d s.body with
  | .error _ => true
  | .ok p => (Unification.solve p.constraints).isNone

theorem excluded {fs : List ParametricDecode.Family}
    {d : ParametricDecode.Declarations (ParametricDecode.heads fs)} {i : FamilyFormation.Position d}
    (bad : impossible d (d.rules.get i)) (n : Nat) :
    SortEnumeration.sites fs d i n = [] := by
  unfold impossible at bad
  unfold SortEnumeration.sites
  split at bad <;> rename_i read <;> simp only [read]
  simp only [SortEnumeration.inconsistent _ (Option.isNone_iff_eq_none.mp bad),List.filterMap_nil]

def inspect : Option Bool := do
  let c ← context
  let d := c.signature
  let fs := c.families
  let [u,p,o,t] := List.finRange d.rules.length | none
  let [under] := atLevel fs d u 0 | none
  let [pick] := atLevel fs d p 0 | none
  let many := atLevel fs d o 0
  let [path] := atLevel fs d t 0 | none
  let lost ← captured under.rule
  let step := observe _ (.holds .step)
  let heads := many.map fun visit => visit.rule.body.goal
  let alternatives := [lit,.apply "Tray" [lit],.apply "Shelf" [lit]].map
    fun x => ParametricDecode.Goal.rewriting x (.apply "A" [])
  return complete fs d 0 && impossible d (d.rules.get u) && impossible d lost &&
    impossible d (d.rules.get p) &&
    decide (pick.rule.body.goal = .rewriting (.apply "Take" [.apply "Tray" [lit]]) (.apply "A" [])) &&
    decide (heads.Perm alternatives) && many.all (fun v => v.site.position.val == o.val) &&
    (SortEvidence.ruleGroups d step).isOk && decide (path.rule ≠ step) &&
    decide (path.rule = d.rules.get t) && (restore path.rule).isNone

#guard inspect == some true

/-- Here even the field view is available. The only change is the
kind of observation. The path never enters the ordinary step reader. -/
def claims : Option Bool := do
  let c ← context
  let H := ParametricDecode.heads c.families
  let t ← (ParametricImports.ordinarySort H term).toOption
  let row (claim : Judgments.Claim) : Scheme H Rule :=
    Scheme.mk [] .nil
      {label := "Ground", context := [],
       hypotheses := [.proving claim [t] (some (t,t)) (.bvar 0) (.bvar 0)],
       goal := .rewriting (.apply "A" []) (.apply "A" [])}
  return (restore (row .path)).isNone && (restore (row (.holds .step))).isSome &&
    (SortEvidence.ruleGroups c.signature (row .path)).isOk &&
    (SortEvidence.ruleGroups c.signature (row (.holds .step))).isOk

#guard claims == some true

#print axioms excluded

end Mettapedia.GSLT.Compilation.Correctness.ParametricVisits.Examples
