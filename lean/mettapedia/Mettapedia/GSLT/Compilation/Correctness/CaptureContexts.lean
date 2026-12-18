module

public import Mettapedia.OSLF.MeTTaIL.ReferenceStep
public import Mettapedia.GSLT.LanguageDef.ModuleSource.ParametricImports

/-!
# Contexts of calls at a captured variable

If a rule matches a variable inside a binder, reducing that variable
in place asks for a child derivation inside the same binder. A variable
first bound by the reply is stored there, and can itself be the subject
of a later call. An input first supplied by the caller is bound outside
the call. These choices follow the actual order of the premises.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.CaptureContexts

open Mettapedia.OSLF.MeTTaIL
open Syntax ReferenceStep
open Mettapedia.GSLT.LanguageDef.Parametric
open Mettapedia.GSLT.LanguageDef.ModuleSource
open ParametricDecode (Rule Hypothesis)
open LbnfDecode (Decode)
open CaptureBindingSpec (spineOccurrences SpineOccurrence)

abbrev Context := List (String × List TypeExpr)

/-- Only free formals contribute binding sites. A binder's own name is
resolved inside the binder before recording child addresses. -/
def term (names : List String) (site : RulePatternSite) (p : Pattern) :
    List MetavariableOccurrence :=
  (spineOccurrences (fun _ => 0) site [] 0 (CoreReduction.bindNames [] p)).filterMap fun entry =>
    if entry.occurrence.name ∈ names then some entry.occurrence else none

def premise (i q : Nat) (names : List String) : Premise → List MetavariableOccurrence
  | .congruence s t =>
    term names (.premise i q 0) s ++ term names (.premise i q 1) t
  | .scopedStep p =>
    term names (.premise i q 0) p.source ++ term names (.premise i q 1) p.target
  | .freshness c => term names (.premise i q 0) c.term
  | .relationQuery _ args => args.zipIdx.flatMap fun (p,n) => term names (.premise i q n) p
  | .forAll _ x body => premise i (q+1) (x :: names) body

/-- This order is the order in which the source allocates its sort
variables. Binding order is given separately by the reference step. -/
def sites (names : List String) (r : RewriteRule) : List MetavariableOccurrence :=
  (r.premises.zipIdx.flatMap fun (p,i) => premise i 0 names p) ++
    term names .left r.left ++ term names .right r.right

def atSubject (ctx : Context) : Pattern → List TypeExpr
  | .fvar x => (ctx.lookup x).getD []
  | _ => []

/-- A new reply formal is scoped by its immediate enclosing binders
followed by those of the in-place call. A scoped call already carries
its binders in its endpoints. -/
def scopeAt (r : RewriteRule) (ctx : Context)
    (position : MetavariableOccurrence × List TypeExpr) : Option (List TypeExpr) := do
  let (v,scope) := position
  let .premise i 0 port := v.site | none
  match ← r.premises[i]? with
  | .congruence s _ => return if port = 0 then [] else scope ++ atSubject ctx s
  | .scopedStep _ => return if port = 0 then [] else scope
  | .relationQuery .. => return scope
  | _ => none

def receive (r : RewriteRule) (ctx : Context)
    (position : MetavariableOccurrence × List TypeExpr) : Context :=
  if (ctx.lookup position.1.name).isSome then ctx
  else (scopeAt r ctx position).elim ctx fun bs => (position.1.name,bs) :: ctx

theorem receive_known {x : String} {ctx : Context} {bs} (found : ctx.lookup x = some bs)
    (r : RewriteRule) (v : MetavariableOccurrence × List TypeExpr) :
    (receive r ctx v).lookup x = some bs := by
  by_cases same : x = v.1.name
  · subst x
    simp [receive,found]
  · unfold receive
    split
    · exact found
    · have ne : (x == v.1.name) = false := by simpa using same
      cases scopeAt r ctx v <;> simp [List.lookup,ne,found]

theorem keeps {x : String} {ctx : Context} {bs} (found : ctx.lookup x = some bs)
    (r : RewriteRule) (xs : List (MetavariableOccurrence × List TypeExpr)) :
    (xs.foldl (receive r) ctx).lookup x = some bs := by
  induction xs generalizing ctx with
  | nil => exact found
  | cons v vs ih => exact ih (receive_known found r v)

variable {H : Sorts}

/-- A table and a quantified premise share the actual scope of the
collection. An enclosing telescope remains in force when the inner
collection is closed. -/
def combine (active home : List TypeExpr) : Decode (List TypeExpr) :=
  if active <:+ home then return home
  else if home <:+ active then return active
  else throw "incompatible local contexts"

def under (H : Sorts) (frame : ReferenceStep.Frame) (ctx : Context) (active : List TypeExpr) :
    Premise → Hypothesis (Ty H (Parameter [])) → Decode (Hypothesis (Ty H (Parameter [])))
  | .congruence s t, .proving (.holds .step) [] ends left right => do
    let n := Inputs.schematic.level frame (.congruence s t)
    let bs ← combine active (if n = 0 then [] else atSubject ctx s)
    unless bs.length = n do throw "the call and its capture have different scopes"
    return .proving (.holds .step) (← bs.mapM (ParametricImports.ordinarySort H)) ends left right
  | .scopedStep p, .proving (.holds .step) bs ends left right => do
    unless bs.length + active.length = Inputs.schematic.level frame (.scopedStep p) do
      throw "the local call and its declaration have different scopes"
    return .proving (.holds .step) (bs ++ (← active.mapM (ParametricImports.ordinarySort H))) ends left right
  | .forAll c x p, .each name y q => do
    let home := (ctx.lookup c).getD []
    unless home.length = (Match.captureDepth c 0 frame.sites).getD 0 do
      throw "the collection and its binding have different scopes"
    return .each name y (← under H (Inputs.schematic.localSites frame c x p)
      ((x,home)::ctx) (← combine active home) p q)
  | _,q => return q

def hypotheses (H : Sorts) (frame : ReferenceStep.Frame) (ctx : Context) :
    List Premise → List (Hypothesis (Ty H (Parameter []))) →
    Decode (List (Hypothesis (Ty H (Parameter []))))
  | [], [] => return []
  | p :: ps, h :: hs => return (← under H frame ctx [] p h) ::
      (← hypotheses H (Inputs.schematic.next frame) ctx ps hs)
  | _,_ => throw "different premise counts in the source and its typing"

end Mettapedia.GSLT.Compilation.Correctness.CaptureContexts
