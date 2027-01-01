module

public import Mettapedia.GSLT.Compilation.Correctness.ResolvedEquationJoint
public import Mettapedia.GSLT.Compilation.Correctness.LocalCompletion

/-! # Substitutions at a use of an equation

The equation's intrinsic conclusion supplies the common endpoint sort.
Each body is checked where the matcher stores it. A scoped match stores
the body over its dependency telescope. A capture-based match stores a
value at the binder of its first occurrence. The two need not coincide.

The receipt keeps the input assignment, the answers after the guards
and the actual assignment used in the other endpoint. The object
judgment is a parameter, as for typed occurrences of rewrites.
-/

@[expose] public section

set_option autoImplicit false
namespace Mettapedia.GSLT.Compilation.Correctness.ResolvedEquations.Use

open Mettapedia.OSLF.MeTTaIL Syntax Match ReferenceStep
open Mettapedia.GSLT.LanguageDef.ModuleSource
open Mettapedia.GSLT.LanguageDef.Parametric (Sorts Scheme Occurrence)
open ScopedEquationExecution (Orientation)
open ScopedRuleMatching (Assignment bodies)
open TypedOccurrences (Context Typing)
open TypedOccurrenceReader (Reading original)
open OpenTypingSearch (Test)
open OpenTypingSearch.Test (exactTest impossible)
open LbnfDecode (Decode)

variable {notationLanguage l : LanguageDef.Source} {R : Reading l}
  (v : Visit notationLanguage R) (side : Orientation)

/-- A declaration has one result sort shared by both matchers, even
when only the second endpoint supplies an argument of the first. -/
def commonSort {H : Sorts} {V : Type} {js : List (Scheme H ParametricDecode.Judgment)}
    (name : String) (head : Occurrence (ParametricSource.relationTable js) V) : Decode TypeExpr := do
  match head with
  | ⟨.inr (.holds .equation),σ⟩ =>
    let a ← original (σ ParametricSource.before)
    let b ← original (σ ParametricSource.after)
    unless a = b do throw s!"unlike equation sorts in {name}"
    return a
  | _ => throw s!"expected an equation at {name}"

def endpoint : Decode TypeExpr := commonSort v.law.name v.formation.choice.site.body.2.head

def scopes : CaptureContexts.Context :=
  EquationFormation.table v.active (EquationFormation.relative v.first side)
    v.formation.choice.occurrences

def locals : Decode Context := do
  let site := v.formation.choice.site
  let rows ← TypedOccurrenceReader.locals
    (FamilyFormation.Scope (EquationFormation.declarations R v.formation.choice.schema)
      site.position site.arguments)
  return rows.map fun (x,Δ,a) => (x,((scopes v side).lookup x).getD Δ,a)

def formation : Decode TypedOccurrences.Formation := do
  let a ← endpoint v
  return ⟨a,a,← locals v side,(v.direction side).demands⟩

theorem formation_iff (f : TypedOccurrences.Formation) :
    formation v side = .ok f ↔
      endpoint v = .ok f.input ∧ f.output = f.input ∧
      locals v side = .ok f.locals ∧ (v.direction side).demands = f.premises := by
  obtain ⟨a,b,c,ds⟩ := f
  cases h : endpoint v <;> cases k : locals v side <;>
    simp [formation,h,k,bind,Except.bind,pure,Except.pure]
  grind

/-- A direct scoped match has no guards. Its middle assignment is
exactly the list of captured bodies, and its final assignment is
the capture. These constraints are enforced by the matcher. -/
inductive Receipt where
  | rule (initial final : Bindings)
  | declared (captured : Assignment) (final : Bindings) (actual : Assignment)
  deriving DecidableEq

namespace Receipt

def initial : Receipt → Bindings
  | .rule bs _ => bs
  | .declared xs _ _ => bodies xs

def final : Receipt → Bindings
  | .rule _ bs | .declared _ bs _ => bs

def output : Receipt → Bindings
  | .rule _ bs => bs
  | .declared _ _ xs => bodies xs

end Receipt

/-- Coverage rules out extra variables and hidden shadow entries.
The ordinary assignment judgment then checks every stored value. -/
def Covered (ctx : Context) (bs : Bindings) : Prop :=
  ∀ p ∈ bs, p.1 ∈ ctx.map Prod.fst ∧ bs.lookup p.1 = some p.2

def InScope (Γ : List TypeExpr) (ctx : Context) (xs : Assignment) : Prop :=
  ∀ p ∈ xs, p.2.ambient = Γ.length ∧
    (p.1,p.2.dependencies) ∈ ctx.map fun row => (row.1,row.2.1)

variable (judge : Typing) (Γ : List TypeExpr)

def Assigned (ctx : Context) (bs : Bindings) : Prop :=
  Covered ctx bs ∧ TypedOccurrences.WithTyping.Assigned judge Γ ctx bs

theorem assigned_value {ctx bs} (ok : Assigned judge Γ ctx bs)
    {x : String} {t : Pattern} (present : (x,t) ∈ bs) :
    ∃ Δ a, (x,Δ,a) ∈ ctx ∧ judge (Δ ++ Γ) t a := by
  obtain ⟨key,read⟩ := ok.1 _ present
  obtain ⟨⟨y,Δ,a⟩,inside,e⟩ := List.mem_map.mp key
  change y = x at e
  subst y
  exact ⟨Δ,a,inside,ok.2 x Δ a inside _ read⟩

def Contextual (ctx : Context) (xs : Assignment) : Prop :=
  InScope Γ ctx xs ∧ Assigned judge Γ ctx (bodies xs)

theorem contextual_value {ctx xs} (ok : Contextual judge Γ ctx xs)
    {x : String} {w : RuleBinding.ContextualValue} (present : (x,w) ∈ xs) :
    w.ambient = Γ.length ∧
      ∃ a, (x,w.dependencies,a) ∈ ctx ∧ judge (w.dependencies ++ Γ) w.body a := by
  obtain ⟨length,key⟩ := ok.1 _ present
  obtain ⟨⟨y,Δ,a⟩,inside,e⟩ := List.mem_map.mp key
  change (y,Δ) = (x,w.dependencies) at e
  cases e
  have seen : (x,w.body) ∈ bodies xs := List.mem_map.mpr ⟨_,present,rfl⟩
  exact ⟨length,a,inside,ok.2.2 _ _ _ inside _ (ok.2.1 _ seen).2⟩

def Substitutes (ctx : Context) : Receipt → Prop
  | .rule initial final => Assigned judge Γ ctx initial ∧ Assigned judge Γ ctx final
  | .declared captured final actual =>
    Contextual judge Γ ctx captured ∧ Assigned judge Γ ctx final ∧ Contextual judge Γ ctx actual

def Typed (f : TypedOccurrences.Formation) (s t : Pattern) (data : Receipt) : Prop :=
  judge Γ s f.input ∧ judge Γ t f.output ∧ Substitutes judge Γ f.locals data ∧
    TypedOccurrences.Residual judge Γ f.locals data.output

/-- A receipt may leave unused slots implicit only if its output
extends to a single typed substitution for every declared local. -/
theorem Typed.completion {f : TypedOccurrences.Formation} {s t d}
    (used : Typed judge Γ f s t d) (unique : (f.locals.map Prod.fst).Nodup) :
    TypedOccurrences.Completion judge Γ f.locals d.output := by
  obtain ⟨_,_,values,rest⟩ := used
  refine (TypedOccurrences.completion_iff unique).mpr ⟨?_,rest⟩
  cases d with
  | rule => exact values.2.2
  | declared => exact values.2.2.2.2

variable {judge} (inspect : ∀ Δ p a, Test (judge Δ p a))

def assignments (ctx : Context) (bs : Bindings) : Test (Assigned judge Γ ctx bs) :=
  (exactTest (∀ p ∈ bs, p.1 ∈ ctx.map Prod.fst ∧ bs.lookup p.1 = some p.2)).both
    (ModuleReplay.bindings inspect Γ bs ctx)

def contextual (ctx : Context) (xs : Assignment) : Test (Contextual judge Γ ctx xs) := by
  unfold Contextual InScope
  exact (exactTest _).both (assignments Γ inspect ctx (bodies xs))

def substitutions (ctx : Context) : (d : Receipt) → Test (Substitutes judge Γ ctx d)
  | .rule initial final => (assignments Γ inspect ctx initial).both (assignments Γ inspect ctx final)
  | .declared captured final actual => (contextual Γ inspect ctx captured).both
      ((assignments Γ inspect ctx final).both (contextual Γ inspect ctx actual))

def typed (f : TypedOccurrences.Formation) (s t : Pattern) (d : Receipt) : Test (Typed judge Γ f s t d) :=
  (inspect Γ s f.input).both ((inspect Γ t f.output).both
    ((substitutions Γ inspect f.locals d).both
      (TypedOccurrences.residualTest inspect Γ d.output f.locals)))

#print axioms formation_iff
#print axioms contextual_value
#print axioms typed

end Mettapedia.GSLT.Compilation.Correctness.ResolvedEquations.Use
