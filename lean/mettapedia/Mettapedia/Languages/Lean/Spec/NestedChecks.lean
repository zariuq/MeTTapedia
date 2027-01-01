module

public import Mettapedia.Languages.Lean.Spec.NestedClaims
public import Mettapedia.Languages.Lean.Spec.NestedProjection
public import Mettapedia.Languages.Lean.Spec.NestedRealization
public import Mettapedia.Languages.Lean.Spec.DeclarationFinality

/-!
# Checking a nested source declaration

An ordinary mutual declaration is checked in a temporary environment.
Its public image is checked separately, starting again from the base.
No equation of the new declaration is available for any of the checks.
The checker distinguishes failure to expand, refusal, and exhaustion
while checking. An ordinary source remains the province of the ordinary
declaration checker.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.Lean.Spec.Nested

open Lean4Lean

open Block
open Check (Res)

/-- Run checks in order, preserving the first non-successful answer. -/
def each {α : Type} (test : α → Res Unit) : List α → Res Unit
  | [] => .ok ()
  | x :: xs => (test x).bind fun _ => each test xs

theorem each_iff {α : Type} {test : α → Res Unit} {xs : List α} :
    each test xs = .ok () ↔ ∀ x ∈ xs, test x = .ok () := by
  induction xs with
  | nil => simp [each]
  | cons x xs ih =>
    rw [each, List.forall_mem_cons, ← ih]
    cases test x <;> simp [Res.bind]

/-- The extension is computed with structural name equality. -/
def headers (E : Env) (d : InductDecl) : Env :=
  (typeInfos d false).foldl Check.extendN E

def published (E : Env) (d : InductDecl) : Env :=
  (blockInfos d false).foldl Check.extendN E

theorem headers_eq (E : Env) (d : InductDecl) :
    headers E d = (typeInfos d false).foldl Env.extend E := by
  rw [headers, Check.extendN_eq]

theorem published_eq (E : Env) (d : InductDecl) :
    published E d = (blockInfos d false).foldl Env.extend E := by
  rw [published, Check.extendN_eq]

def freshB (E : Env) (d : InductDecl) : Bool :=
  (blockInfos d false).all (fun ci => !Check.quotNameB ci.name && (E.lookup ci.name).isNone) &&
    namesNodupB ((blockInfos d false).map ConstInfo.name)

def checkStaged (ext : Bool) (pg : ProjGuardPolicy) (E : Env) (eqL : List Equation)
    (prior : List InductDecl) (fuel : Nat) (d : InductDecl) : Res Unit :=
  let ET := headers E d
  (stagedClaims (inEnvOfB E eqL .safe) prior
    (Check.sortOf ext pg E eqL .safe fuel) (Check.fieldOracle ext pg ET eqL .safe fuel) d).bind
    fun (cs,ts) => (each (Check.claimRes ext pg E eqL .safe fuel) cs).bind fun _ =>
      each (Check.claimRes ext pg ET eqL .safe fuel) ts

/-- Universe scope is required by the constant and equation rules
at their later uses, even for terms whose type is inferred. -/
def checkRecord (ext : Bool) (pg : ProjGuardPolicy) (E : Env) (eqL : List Equation)
    (fuel : Nat) (ci : ConstInfo) : Res Unit :=
  (Res.guard (Check.levelWFB ci.uvars ci.type)).bind fun _ =>
    (Check.sortRes ext pg E eqL [] ci.uvars .safe fuel ci.type).map fun _ => ()

def checkEquation (ext : Bool) (pg : ProjGuardPolicy) (E : Env) (eqL : List Equation)
    (fuel : Nat) (df : Equation) : Res Unit :=
  let typed := fun t => Check.checkRes ext pg E eqL [] df.uvars .safe fuel [] t t df.type
  (Res.guard (Check.levelWFB df.uvars df.lhs && Check.levelWFB df.uvars df.rhs &&
    Check.levelWFB df.uvars df.type)).bind fun _ =>
      (Check.sortRes ext pg E eqL [] df.uvars .safe fuel df.type).bind fun _ =>
        (typed df.lhs).bind fun _ => typed df.rhs

/-- Check the complete record types and type both sides of each rule
in the public environment before adding the rule to conversion. -/
def checkOutput (ext : Bool) (pg : ProjGuardPolicy) (E : Env) (eqL : List Equation)
    (fuel : Nat) (d : InductDecl) : Res Unit :=
  let EP := published E d
  (each (checkRecord ext pg EP eqL fuel) (blockInfos d false)).bind fun _ =>
    each (checkEquation ext pg EP eqL fuel) (blockEqns d false)

/-- Public projection is certified only when substitution preserves
occurrences throughout the written telescopes. Missing evidence leaves
the expansion undecided. -/
def checkDomains (p : Expansion) : Res Unit :=
  if domainViews (restore p) = domainViews p.auxiliary ∧ RawUniform (restore p) then
    .ok ()
  else .out

theorem checkDomains_ok {p : Expansion} {x} (ok : checkDomains p = .ok x) :
    domainViews (restore p) = domainViews p.auxiliary ∧ RawUniform (restore p) := by
  unfold checkDomains at ok
  split at ok
  · assumption
  · cases ok

/-- Check the candidate computed by expansion. This alone gives no
identification of the candidate with a source declaration. -/
def checkExpansion (E : Env) (eqL : List Equation) (prior : List InductDecl) (p : Expansion)
    (fuel : Nat := 160) (ext : Bool := true) (pg : ProjGuardPolicy := .strictNeverZero) :
    Res Unit :=
  let d := restore p
  (Res.guard (decide (0 < p.copies.length) && freshB E d && parametersB p.auxiliary)).bind fun _ =>
    (checkDomains p).bind fun _ =>
      (Check.verdict ext pg {} E eqL [] fuel (.inductDecl false p.auxiliary)).bind fun _ =>
        (checkStaged ext pg E eqL prior fuel d).bind fun _ =>
          checkOutput ext pg E eqL fuel d

/-- The source entry point. The generated copies and their declaration
come exclusively from expansion in the current environment. -/
def check (E : Env) (eqL : List Equation) (prior : List InductDecl) (src : InductDecl)
    (fuel : Nat := 160) (ext : Bool := true) (pg : ProjGuardPolicy := .strictNeverZero) :
    Except Error (Res Expansion) :=
  (expand E fuel src ext .safe eqL pg).map fun p =>
    (checkExpansion E eqL prior p fuel ext pg).map fun _ => p

theorem check_iff {E : Env} {eqL : List Equation} {prior : List InductDecl}
    {src : InductDecl} {p : Expansion} {fuel : Nat} {ext : Bool} {pg : ProjGuardPolicy} :
    check E eqL prior src fuel ext pg = .ok (.ok p) ↔
      expand E fuel src ext .safe eqL pg = .ok p ∧ checkExpansion E eqL prior p fuel ext pg = .ok () := by
  unfold check
  cases h : expand E fuel src ext .safe eqL pg with
  | error => simp [Except.map]
  | ok q =>
    cases g : checkExpansion E eqL prior q fuel ext pg <;>
      simp [Except.map, Res.map, Res.bind] <;> grind

end Mettapedia.Languages.Lean.Spec.Nested
