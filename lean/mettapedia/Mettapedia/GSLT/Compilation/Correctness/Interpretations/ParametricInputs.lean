module

public import Mettapedia.GSLT.Compilation.Correctness.JudgmentViews
public import Mettapedia.GSLT.LanguageDef.ModuleSource.ParametricRemainders
public import Mettapedia.GSLT.LanguageDef.ModuleSource.ParametricJoins
public import Mettapedia.GSLT.LanguageDef.ModuleSource.MovementDeclarations

/-!
# Collection literals in a sort scheme

A literal at a judgment argument may stand for a carrier of the theory,
including when a different argument uses a parameterized sort. Every
combination of literal readings is checked against the *same* complete
scheme. The collection tail stays in the scope of its enclosing rule.
-/

@[expose] public section
set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.ParametricInputs

open Mettapedia.OSLF.MeTTaIL.Syntax (LanguageDef.Source Pattern TypeExpr)
open Mettapedia.GSLT.LanguageDef
open ModuleSource
open ParametricDecode (Rule Hypothesis Goal)
open ParametricDeclarations (Written)
open LbnfDecode (Decode)
open CollectionViews (term)
open JudgmentViews (views)
open Mettapedia.OSLF.MeTTaIL.CoreReduction (nestBinders wrapBinders)

def applied (needed : List String) : Pattern → Bool
  | .apply f xs =>
    let active := match xs with
      | .fvar x :: _ :: _ => f == Pattern.evalHead && needed.contains x
      | .lambda .. :: _ :: _ | .multiLambda .. :: _ :: _ =>
        f == Pattern.evalHead && (xs.flatMap ParametricRemainders.free).any needed.contains
      | _ => false
    active || xs.any (applied needed)
  | .lambda _ t | .multiLambda _ _ t => applied needed t
  | .collection _ xs _ => xs.any (applied needed)
  | .subst t a => (ParametricRemainders.free (.subst t a)).any needed.contains
  | _ => false

/-- In a use such as `^x.?F[x]` the sort of the body and the domain
of the binder constrain the sort of `F` together. For an explicit
opening the actual argument types the binder and conversely each
occurrence of the binder constrains the argument. All applications
in the clause contribute to the same set of equations. -/
def ordinary (l : LanguageDef.Source) (m : Movements.Movement) (needed : List String) :
    Decode (List (String × TypeExpr)) := do
  let r : Rule TypeExpr :=
    {label := m.label, context := m.context, hypotheses := m.premises,
     goal := if m.producesEquation then .equation m.left m.right else .rewriting m.left m.right}
  unless (ParametricReplacements.operands r).any (applied needed) do
    throw "no applied parameter needs a sort"
  let d ← CollectionViews.vocabulary l
  let written ← ParametricDeclarations.rule (fun t =>
    pure (Parametric.SortExpr.ofTypeExpr (V := Parametric.Parameter []) t)) r
  let filled ← ParametricRemainders.extend d ⟨[],by simp,written⟩
  needed.mapM fun x => do
    let some t := filled.body.context.lookup x | throw s!"missing sort for {x}"
    let some ty := t.toTypeExpr? | throw "dependent sort for an ordinary declaration"
    return (x,ty)

def grammar (d : ParametricDecode.Context) : LanguageDef.Source :=
  let b := ParametricJoins.contents d
  let cs := b.constructors.filterMap fun c => do
    guard c.names.isEmpty
    ParametricReplacements.profile c
  .mk "" (b.sorts.map (·.head)) cs [] []

variable {S : Type}

/-- In a section represented by dependent operations, the ordinary
grammar has no constructor rows. Resolve the names already identified
as nullary constructors before inserting the explicit sort arguments.
The scope is the term telescope alone. A sort parameter with the same
spelling cannot hide a constant in the body. -/
def resolve (d : ParametricDecode.Context) (r : Rule S) : Rule S :=
  let visible := d.signature.constructors.filterMap fun op =>
    if op.names.isEmpty && op.body.fields.isEmpty then some op.body.label else none
  let bound := r.context.map Prod.fst
  let read := Lexical.term visible bound
  if visible.isEmpty then r else
    {r with hypotheses := r.hypotheses.map (Movements.resolvePremise visible bound)
            goal := match r.goal with
              | .judgment c => .judgment (Lexical.call visible bound c)
              | .equation x y => .equation (read x) (read y)
              | .rewriting x y => .rewriting (read x) (read y)}

theorem resolve_scope (d : ParametricDecode.Context) (r : Rule S) :
    (resolve d r).label = r.label ∧ (resolve d r).context = r.context ∧
      (resolve d r).hypotheses.length = r.hypotheses.length := by
  simp only [resolve]
  split <;> simp

section Traversal
variable {M : Type → Type} [Monad M] (visit : Pattern → M Pattern)

def call (c : Judgments.Call) : M Judgments.Call := do
  return {c with args := ← c.args.mapM visit}

mutual
def condition : Hypothesis S → M (Hypothesis S)
  | .call c => return .call (← call visit c)
  | .fresh x a body => return .fresh x a (← conditions body)
  | .assuming h body => return .assuming (← call visit h) (← conditions body)
  | .proving k bs ends x y => return .proving k bs ends (← visit x) (← visit y)
  | .absent x t => return .absent x (← visit t)
  | .each c x p => return .each c x (← condition p)
termination_by structural p => p

def conditions : List (Hypothesis S) → M (List (Hypothesis S))
  | [] => return []
  | p :: ps => return (← condition p) :: (← conditions ps)
termination_by structural ps => ps
end

def conclusion : Goal → M Goal
  | .judgment c => return .judgment (← call visit c)
  | .equation x y => return .equation (← visit x) (← visit y)
  | .rewriting x y => return .rewriting (← visit x) (← visit y)

end Traversal

/-- A telescope with exactly `k` fixed binders asks the sort solver for
`k` arrow domains. A variadic field has no such telescope. Its width
stays at the occurrence even during sort inference. -/
def fixed (depth : Nat) (p : Pattern) : Pattern := Id.run do
  let .multiLambda k ns t := p | return p
  unless k == depth && 0 < k do return p
  if ns.isEmpty then return wrapBinders k t
  unless ns.length == k && decide ns.Nodup do return p
  return nestBinders ns t

def forFields (slots : ParametricDeclarations.Slots) : Pattern → Pattern
  | .apply op args =>
    let fields := args.map (forFields slots)
    match slots.lookup op with
    | none => .apply op fields
    | some depths => .apply op (fields.mapIdx fun i p => fixed (depths[i]?.getD 0) p)
  | .lambda name b => .lambda name (forFields slots b)
  | .multiLambda k names b => .multiLambda k names (forFields slots b)
  | .subst b x => .subst (forFields slots b) (forFields slots x)
  | .collection k xs r => .collection k (xs.map (forFields slots)) r
  | p => p

def forSorts (d : ParametricDecode.Context) (r : Rule S) : Rule S := Id.run do
  let slots := ParametricAssembly.slots [d]
  unless slots.any (fun row => row.2.any (0 < ·)) do return r
  let visit := fun p => pure (f := Id) (forFields slots p)
  return {r with hypotheses := ← conditions visit r.hypotheses,goal := ← conclusion visit r.goal}

variable (l : LanguageDef.Source)

def readings (w : Written Rule) : List (Written Rule) :=
  if l.terms.any (fun c => (CollectionViews.kind c).isSome) then
    let visit := term (views l)
    (conditions visit w.body.hypotheses).flatMap fun ps =>
      (conclusion visit w.body.goal).map fun goal =>
        {w with body := {w.body with hypotheses := ps,goal}}
  else [w]

theorem same_parameters {w v : Written Rule} (ok : v ∈ readings l w) :
    v.names = w.names ∧ v.body.label = w.body.label ∧
      v.body.context.map Prod.fst = w.body.context.map Prod.fst := by
  unfold readings at ok
  split at ok
  · obtain ⟨_,_,h⟩ := List.mem_flatMap.mp ok
    obtain ⟨_,_,rfl⟩ := List.mem_map.mp h
    exact ⟨rfl,rfl,rfl⟩
  · obtain rfl := List.mem_singleton.mp ok
    exact ⟨rfl,rfl,rfl⟩

variable {α : Type} (test : Written Rule → Decode α)

def formed (w : Written Rule) : Decode (List α) :=
  let choices := (readings l w).filterMap fun v => (test v).toOption
  if choices.isEmpty then
    .error (match test w with
      | .error msg => msg
      | .ok _ => "no collection reading for this declaration")
  else .ok choices

theorem formed_iff {w : Written Rule} {xs : List α} (ok : formed l test w = .ok xs) (a : α) :
    a ∈ xs ↔ ∃ v ∈ readings l w, test v = .ok a := by
  simp only [formed] at ok
  split at ok
  · contradiction
  · cases ok
    have opt (v) : (test v).toOption = some a ↔ test v = .ok a := by
      cases test v <;> simp [Except.toOption]
    simp [List.mem_filterMap,opt]

#print axioms formed_iff
#print axioms same_parameters
#print axioms resolve_scope

end Mettapedia.GSLT.Compilation.Correctness.ParametricInputs
