module

public import Mettapedia.GSLT.Compilation.Correctness.JudgmentFormation
public import Mettapedia.GSLT.LanguageDef.ModuleSource.ClauseTerms
public import Mettapedia.GSLT.LanguageDef.ModuleSource.JudgmentTelescopes

/-!
# The sort of a word in several fields

A production with a single field and no terminals can insert a
constructor at an occurrence. If a name must be a Name in one place
and an Atom in another, the grammar can supply Name → Basic → Atom.
A function parameter also supplies the domains of its applications.
An ambiguous conversion must never be selected by declaration order.
-/

@[expose] public section
set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.FieldConversions

open Mettapedia.GSLT.LanguageDef
open ModuleSource
open Mettapedia.OSLF.MeTTaIL
open Syntax
open LbnfDecode (Decode)

abbrev Types := List (String × TypeExpr)

structure Edge where
  head : String
  source : String
  target : String
  deriving DecidableEq

def edges (l : LanguageDef.Source) := l.terms.filterMap fun f => do
  let shape ← (ClauseWords.shape f).toOption
  let source ← shape.injection
  let [.simple _ (.base a)] := f.params | none
  guard (source == a)
  return Edge.mk f.label a f.category

/-- Each path is simple in the sort graph. The original constructor remains
the innermost application. -/
def paths (arrows : List Edge) (target : String) : Nat → List String → String → List (List String)
  | 0,_,s => if s == target then [[]] else []
  | n+1,visited,s =>
    if s == target then [[]] else
    arrows.flatMap fun e =>
      if e.source == s && !visited.contains e.target then
        (paths arrows target n (e.target :: visited) e.target).map (e.head :: ·)
      else []

def via (arrows : List Edge) (a b : TypeExpr) : Option (List String) := do
  if a == b then return []
  let .base x := a | none
  let .base y := b | none
  let [route] := paths arrows y arrows.length [x] x | none
  return route

def insert (arrows : List Edge) (a b : TypeExpr) (p : Pattern) : Pattern :=
  match via arrows a b with
  | none => p
  | some steps => steps.foldl (fun x f => .apply f [x]) p

theorem stays (arrows : List Edge) (a : TypeExpr) (p : Pattern) : insert arrows a a p = p := by
  simp [insert,via]

def common (arrows : List Edge) (uses : Types) : Types :=
  (uses.map Prod.fst).eraseDups.filterMap fun x => do
    let types := (uses.filterMap fun (y,t) => if y == x then some t else none).eraseDups
    let [t] := types.filter fun t => types.all fun u => (via arrows t u).isSome | none
    return (x,t)

def slots (l : LanguageDef.Source) (f : String) : List TypeExpr :=
  (CoreReduction.paramsOf l f).filterMap WellSorted.parameterType?

def domain (ctx : Types) (scope : List TypeExpr) : Pattern → Option TypeExpr
  | .bvar i => scope[i]?
  | .fvar x => ctx.lookup x
  | _ => none

mutual
def applied (l : LanguageDef.Source) (ctx : Types) (scope : List TypeExpr) :
    Pattern → TypeExpr → Types
  | .apply f (.fvar x :: args),t =>
    if f == Pattern.evalHead then
      match args.mapM (domain ctx scope) with
      | some ts => [(x,ts.foldr TypeExpr.arrow t)]
      | none => []
    else arguments l ctx scope (.fvar x :: args) (slots l f)
  | .apply f xs,_ => arguments l ctx scope xs (slots l f)
  | .lambda _ b,.arrow a c => applied l ctx (a :: scope) b c
  | _,_ => []
termination_by structural p _ => p

def arguments (l : LanguageDef.Source) (ctx : Types) (scope : List TypeExpr) :
    List Pattern → List TypeExpr → Types
  | p :: ps,t :: ts => applied l ctx scope p t ++ arguments l ctx scope ps ts
  | _,_ => []
termination_by structural ps _ => ps
end

def domains : TypeExpr → List TypeExpr
  | .arrow a b => a :: domains b
  | _ => []

variable (l : LanguageDef.Source) (arrows : List Edge) (ctx : Types)

/-- The domain of a formal application becomes known only when its
function is typed. Ordinary argument positions have already been read
at their declared sorts. Inserting a constructor there would silently
change an explicitly written application. -/
def operand (scope : List TypeExpr) (p : Pattern) (wanted : TypeExpr) : Pattern :=
  let actual : Option TypeExpr := match p with
    | .apply f _ => (EquationSortInference.constructorRule? l f).map fun (g : GrammarRule) => .base g.category
    | _ => domain ctx scope p
  insert arrows (actual.getD wanted) wanted p

mutual
def term (scope : List TypeExpr) : Pattern → TypeExpr → Pattern
  | .apply f (.fvar x :: args),_ =>
    if f == Pattern.evalHead then
      let types := ((ctx.lookup x).map domains).getD []
      let next := fields scope args types
      .apply f (.fvar x :: next.mapIdx fun i p =>
        (types[i]?).elim p (operand l arrows ctx scope p))
    else .apply f (fields scope (.fvar x :: args) (slots l f))
  | .apply f args,_ =>
    .apply f (fields scope args (slots l f))
  | .lambda x b,.arrow a c => .lambda x (term (a :: scope) b c)
  | p,_ => p
termination_by structural p _ => p

def fields (scope : List TypeExpr) : List Pattern → List TypeExpr → List Pattern
  | p :: ps,t :: ts => term scope p t :: fields scope ps ts
  | ps,_ => ps
termination_by structural ps _ => ps
end

variable (js : List LogicRelationDecl)

def call (c : Judgments.Call) : Judgments.Call := Id.run do
  let some j := js.find? (·.name == c.head) | return c
  return {c with args := fields l arrows ctx [] c.args j.argTypes}

def premise (ctx : Types) : Judgments.Premise → Judgments.Premise
  | .fresh x t body => .fresh x t (body.map (premise ((x,t) :: ctx)))
  | .assuming c body => .assuming (call l arrows ctx js c) (body.map (premise ctx))
  | .call c => .call (call l arrows ctx js c)
  | .proving k s t a b => .proving k s t (term l arrows ctx [] a s) (term l arrows ctx [] b t)
termination_by p => sizeOf p
decreasing_by all_goals simp_wf; decreasing_tactic

example : via [⟨"Word","Name","Basic"⟩,⟨"Basic","Basic","Atom"⟩] (.base "Name") (.base "Atom") =
    some ["Word","Basic"] := by decide
example : via [⟨"L","Name","Atom"⟩,⟨"R","Name","Atom"⟩] (.base "Name") (.base "Atom") =
    none := by decide

end Mettapedia.GSLT.Compilation.Correctness.FieldConversions
