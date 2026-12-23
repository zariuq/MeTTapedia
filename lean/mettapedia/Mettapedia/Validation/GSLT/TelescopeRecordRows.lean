module

public import Mettapedia.Validation.GSLT.TelescopeRecordBinders
import Mettapedia.Data.List.ExceptMapM

/-!
# Ordered observations of typed inference and movement rows

Read the conclusion and the child sequents of the installed scheme in
its own telescope. Each field type is instantiated by the actual call,
so a later index may mention a constructed value supplied earlier.

At a quantified premise the open collection cannot yet be traversed.
Display the typed body under one symbolic member at that original
position. An unknown carrier therefore keeps its premise in the record.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Validation.GSLT.TelescopeRecord

open Lean (Json toJson)
open Mettapedia.OSLF.MeTTaIL.Syntax (CollType)
open Mettapedia.Languages.MeTTa.OSLFCore (Atom)
open Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation
open Mettapedia.GSLT.LanguageDef.ModuleSource
open Mettapedia.GSLT.Compilation.Correctness
open DependentJudgments
open FamilyRecord (array tag kind)
open LbnfDecode (Decode)
open ModuleGrammar (Files)

open Mettapedia.OSLF.MeTTaIL.Syntax (TypeExpr)
open ParametricDecode (Hypothesis)

variable {ds : Signature} {n : Nat}

def fieldTypes (q : Call ds n) : List (Term n) :=
  let decl := ds.get q.index
  List.ofFn fun i : Fin decl.count => subst q.values (decl.telescope.lookup i.rev)

/-- The displayed field types and arguments are exactly the ordered
checks that the receiving telescope places on this call. -/
theorem requirements (q : Call ds n) (Γ : Context n) :
    q.requirements Γ = .scope Γ ::
      (forward q.values).zipWith (Check.field Γ) (fieldTypes q) := by
  simp only [Call.requirements,slots,fieldTypes,forward]
  apply congrArg (List.cons (Check.scope Γ))
  apply List.ext_getElem <;> simp

variable (e : Symbols)

def relation (scope : Scope) (q : Call ds n) : Decode Json := do
  let fields ← (fieldTypes q).mapM (sort e scope)
  let args ← (forward q.values).mapM (term e scope)
  return tag "relation" [.str (ds.get q.index).header.name,array fields,array args]

def endpoints (scope : Scope) (name : String) (a b x y : Term n) : Decode Json := do
  return tag name [← sort e scope a,← sort e scope b,← term e scope x,← term e scope y]

def movement (scope : Scope) (name : String) (x y : Motion.Endpoint n) : Decode Json :=
  endpoints e scope name x.type y.type x.value y.value

def goal (scope : Scope) : Motion.Goal ds n → Decode Json
  | .judgment c => relation e scope c
  | .step x y => movement e scope "step" x y
  | .path x y => movement e scope "path" x y
  | .equation a x y => movement e scope "equation" ⟨a,x⟩ ⟨a,y⟩
  | .apart a x y => movement e scope "apart" ⟨a,x⟩ ⟨a,y⟩
  | .absent .. => throw "freshness must be displayed at a premise"

def binders (scope : Scope) (Γ : Context n) : Decode Json := do
  unless scope.length = n do throw "the displayed scope has the wrong depth"
  let slots := (List.finRange n).filter fun i => match scope[i.val]? with
    | some .bound => true
    | _ => false
  return array (← slots.mapM fun i => sort e scope (Γ.lookup i))

def child (outer : Scope) (q : Motion.Sequent ds) : Decode Json := do
  let scope := List.replicate (q.depth - outer.length) .bound ++ outer
  let localTypes ← binders e scope q.context
  match q.goal with
  | .absent x t =>
    unless q.assumptions.isEmpty do throw "freshness has local assumptions"
    return tag "fresh" [localTypes,← term e scope x.value,← term e scope t.value]
  | g =>
    let facts ← q.assumptions.mapM (relation e scope)
    return tag "call" [localTypes,array facts,← goal e scope g]

variable (active : Entry) (guess : Motion.Suggestions)

mutual
def symbolic : {k : Nat} → Motion.Scope k → Scope → List (Call ds k) →
    Hypothesis TypeExpr → Decode (List Json)
  | _,s,scope,hs,.each c x body => do
    let some (xs,k,a) := s.collection c | throw "unresolved member domain"
    let children ← symbolic (s.bind (some x) a) (.member :: scope) (hs.map Call.weaken) body
    return [tag "each" [← binders e scope s.context,← sort e scope (ConstructorNames.collTy k a),
      ← term e scope xs,array children]]
  | _,s,scope,hs,.fresh x a body => do
    let some domain := s.sort a | throw "unresolved local parameter"
    symbolicList (s.bind (some x) domain) (.bound :: scope) (hs.map Call.weaken) body
  | _,s,scope,hs,.assuming h body => do
    let some fact := readCall active ds s.names h | throw "unresolved hypothesis"
    symbolicList s scope (fact :: hs) body
  | _,s,scope,hs,p => do
    let some branch := Motion.premise active ds guess s p | throw "unresolved member body"
    let requests := branch ids s.context hs
    unless requests.waiting.isEmpty do throw "unvisited member binder"
    requests.children.mapM (child e scope)
termination_by structural _ _ _ _ p => p

def symbolicList : {k : Nat} → Motion.Scope k → Scope → List (Call ds k) →
    List (Hypothesis TypeExpr) → Decode (List Json)
  | _,_,_,_,[] => return []
  | _,s,scope,hs,p :: ps => return (← symbolic s scope hs p) ++ (← symbolicList s scope hs ps)
termination_by structural _ _ _ _ ps => ps
end

/-- Scope groups on a movement conclusion belong to the written endpoint.
    A judgment argument uses its declared telescope instead. -/
def conclusion (s : Scope) (written : ParametricDecode.Goal) (g : Motion.Goal ds n) :
    Decode Json := do
  match written,g with
  | .rewriting l r,.step x y =>
    let (a,t) ← paired e s l x
    let (b,u) ← paired e s r y
    return tag "step" [a,b,t,u]
  | .equation l r,.equation a x y =>
    let (b,t) ← paired e s l ⟨a,x⟩
    let (c,u) ← paired e s r ⟨a,y⟩
    return tag "equation" [b,c,t,u]
  | .judgment _,.judgment _ => goal e s g
  | _,_ => throw "written and checked conclusions have different forms"

variable (owner : String) (c : Checked)

def instruction (i : c.theory.Index) : Decode String := do
  let t := c.theory
  let original := t.original i
  let r := t.atIndex i
  let some written := Motion.clause original.statement | throw "unreadable checked declaration"
  let names := written.arguments.map (·.name)
  let scope := roles names
  let vocabulary := symbols t.entry
  let ctx ← fields vocabulary names r.telescope
  let firing := Motion.applyAt r r.telescope [] ids
  let head ← conclusion vocabulary scope written.outcome firing.result.goal
  let calls ← if firing.obligations.waiting.isEmpty then
      firing.obligations.children.mapM (child vocabulary scope)
    else do
      let some current := t.entry.atPosition (some original.afterObjects)
        | throw "unresolved declaration position"
      let some p := parameters current written.arguments | throw "unresolved parameter context"
      let inner : Motion.Scope p.size := ⟨p.context,p.names,p.sorts⟩
      symbolicList vocabulary current (t.advice t.entry original) (ds := t.judgments)
        inner scope [] written.premises
  return (array [.str owner,toJson i.val,.str original.statement.name,ctx,head,array calls]).compress

def rows : Decode (List String) :=
  (List.finRange c.theory.source.sites.length).mapM (instruction owner c)

theorem ordered {lines : List String} (done : rows owner c = .ok lines) :
    List.Forall₂ (fun i s => instruction owner c i = .ok s)
      (List.finRange c.theory.source.sites.length) lines :=
  Mettapedia.Data.List.mapM_success_forall₂ _ _ _ done

theorem count {lines : List String} (done : rows owner c = .ok lines) :
    lines.length = c.theory.source.sites.length := by
  simpa using (ordered owner c done).length_eq.symm

#print axioms requirements
#print axioms ordered
#print axioms count

end Mettapedia.Validation.GSLT.TelescopeRecord
