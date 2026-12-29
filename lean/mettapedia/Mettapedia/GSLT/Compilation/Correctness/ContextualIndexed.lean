module

public import Mettapedia.GSLT.Compilation.Correctness.ContextualOrdinary
public import Mettapedia.GSLT.Compilation.Correctness.IndexedSourceAdmission
public import Mettapedia.GSLT.Compilation.Correctness.InheritedHeads

/-!
# Opening the inferred telescope of a supplied indexed signature

The dependent reader discovers the type of each operand under its
earlier operands. Read those types back in that order. The ordinary
contextual elaborator then checks the named endpoints and all premises
in the recovered telescope. Explicit application notation is supplied
by the caller and checked against the selected operation vocabulary.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.IndCompiler.Contextual.Indexed

open Mettapedia.GSLT.LanguageDef
open Mettapedia.Languages.MeTTa.OSLFCore (Atom)
open Mettapedia.OSLF.MeTTaIL.Syntax (Pattern TypeExpr RewriteRule)
open Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation
open ModuleSource
open LbnfDecode (Decode)
open MovementTelescopes (Site Selection)

open DependentJudgments.ConstructorNames (universeName markedUniverse)

def level (us bound : List String) : InductiveSyntax.Term → InductiveSyntax.Term
  | .name x =>
    if us.contains x && !bound.contains x then .name (markedUniverse (us.idxOf x) x) else .name x
  | .app f a => .app (level us bound f) (level us bound a)
  | .arrow a b => .arrow (level us bound a) (level us bound b)
  | .pi x a b => .pi x (level us bound a) (level us (x::bound) b)
  | .project owner i x => .project owner i (level us bound x)

theorem level_at {us bound : List String} {x : String}
    (declared : x ∈ us) (unbound : x ∉ bound) :
    level us bound (.name x) = .name (markedUniverse (us.idxOf x) x) := by
  simp [level,declared,unbound]

def locals (us bound : List String) : List InductiveSyntax.Binder → List InductiveSyntax.Binder
  | [] => []
  | b::bs => {b with type := level us bound b.type} :: locals us (b.name::bound) bs

open ContextualOperationDeclarations (Argument Operation)

def arguments (us bound : List String) : List Argument → List Argument
  | [] => []
  | a::rest =>
    let fields := locals us bound a.locals
    let final := level us (a.locals.map (·.name) ++ bound) a.result
    {a with locals := fields, result := final} :: arguments us (a.name::bound) rest

def atLevels (us : List String) (op : Operation) : Operation :=
  if us.isEmpty then op else
    {op with
     arguments := arguments us [] op.arguments
     result := level us (op.arguments.map (·.name)) op.result}

def typeTerm (reserved : List String) : {n : Nat} → List String → IndexedSource.Expr n →
    Decode InductiveSyntax.Term
  | _,names,.var i => do
    let some x := names[i.val]? | throw "variable is outside the inferred context"
    return .name x
  | _,_,.const (.str .anonymous name) => return .name name
  | _,_,.head (.sort (.param i)) => return .name (universeName i)
  | _,_,.head (.sort u) => do
    unless u == Tower.zero do throw "expected the declared type universe"
    return .name "Type"
  | _,names,.app f a => return .app (← typeTerm reserved names f) (← typeTerm reserved names a)
  | _,names,.pi a b => do
    let x := FormationLaws.fresh (names ++ reserved) "i"
    return .pi x (← typeTerm reserved names a) (← typeTerm reserved (x::names) b)
  | _,_,_ => throw "the inferred type requires another declaration form"

def fields (reserved : List String) (f : IndexedSource.Frame) :
    Decode (List (String × (TypeExpr ⊕ InductiveSyntax.Term))) := do
  let names := f.slots.map Prod.fst
  unless names.Nodup do throw "a recovered telescope repeats a parameter"
  (List.finRange f.slots.length).reverse.mapM fun i => do
    let x := (f.slots.get i).1
    let t ← typeTerm reserved names (f.context.lookup i)
    return (x,.inr t)

/-- Use the scope recorded by the indexed checker. Its telescope
introduces dependent indices outermost first. The explicit function
position of an application already has its supplied spine. -/
def expand (forms : IndexedSource.Notation) (slots : List (String × Nat))
    (scope : List (Option String)) : Pattern → Pattern
  | .fvar x =>
    let width := (slots.lookup x).getD 0
    if width == 0 || scope.contains (some x) then .fvar x
    else .apply Pattern.evalHead (.fvar x :: (List.range width).reverse.map Pattern.bvar)
  | .apply f xs =>
    let ys := xs.map (expand forms slots scope)
    if f = Pattern.evalHead || forms.applications.contains (f,xs.length-1) then
      match xs with
      | .fvar x :: _ => .apply Pattern.evalHead (.fvar x :: ys.drop 1)
      | _ => .apply Pattern.evalHead ys
    else
      match forms.abstractions.lookup f,ys with
      | some k,[body] => Mettapedia.OSLF.MeTTaIL.CoreReduction.wrapBinders k
          (Mettapedia.OSLF.MeTTaIL.Substitution.liftBVars 0 k body)
      | _,_ => .apply f ys
  | .lambda name b => .lambda name (expand forms slots (name :: scope) b)
  | .multiLambda n ns b =>
    let bound := if ns.isEmpty then List.replicate n none else ns.reverse.map some
    .multiLambda n ns (expand forms slots (bound ++ scope) b)
  | .subst b x => .subst (expand forms slots (none :: scope) b) (expand forms slots scope x)
  | .collection k xs r => .collection k (xs.map (expand forms slots scope)) r
  | other => other

def site (p : IndexedSource.Program) {k : IndexedSource.Kind}
    (law : Bool) (x : Item × Nat) (r : IndexedSource.Rule p.entry k p.forms p.fuel) : Decode Site := do
  let same : Bool := match x.1.body with
    | .rewrite row => !law && row == r.written
    | .equation row => law && ReplacementOccurrences.asRule row == r.written
    | _ => false
  unless same do throw "an indexed clause lost its issuing declaration"
  let origin : MovementTelescopes.Origin := {
    imports := [], instanceIndex := x.1.origin.inst, owner := x.1.origin.name
    block := if law then 0 else 1, position := x.2 }
  let read := Mettapedia.OSLF.MeTTaIL.CoreReduction.resolve [] ∘ expand p.forms r.clause.frame.slots []
  let ps ← r.written.premises.mapM fun
    | .congruence a b => pure (ParametricDecode.Hypothesis.proving (.holds .step)
        [] none (read a) (read b) : ParametricDecode.Hypothesis TypeExpr)
    | _ => throw "a specialized movement needs a step premise"
  let raw := MovementTelescopes.Movement.mk x.1.origin.name [] ps law
    (read r.written.left) (read r.written.right) []
  let original := Site.mk origin (.movement raw) 1
  if (position original).isSome && r.written.typeContext.isEmpty then return original
  let args ← fields (p.entry.operations.map (·.name)) r.clause.frame
  return {original with statement := .movement {raw with context := args}}

def selection (target : ModuleSource.Path) (p : IndexedSource.Program) : Decode Selection := do
  let ops := p.entry.operations.map (atLevels p.entry.toSource.levels)
  let rows := p.entry.value.entries.zipIdx
  let steps := rows.filter fun x => match x.1.body with | .rewrite _ => true | _ => false
  let laws := rows.filter fun x => match x.1.body with | .equation _ => true | _ => false
  unless steps.length = p.rewrites.length && laws.length = p.equations.length do
    throw "the issued indexed program has a different number of rows"
  let rs ← (steps.zip p.rewrites).mapM fun (x,r) => do return (x.2,← site p false x r)
  let es ← (laws.zip p.equations).mapM fun (x,r) => do return (x.2,← site p true x r)
  let sites := ((rs ++ es).mergeSort (fun a b => a.1 ≤ b.1)).map Prod.snd
  if h : (sites.map Site.origin).Nodup then
    let src : Selection := ⟨⟨[.objects (.operations ops)],sites⟩,target,h⟩
    let e ← DependentJudgments.assemble src.parts (DependentJudgments.Motion.collections src)
    let key := fun (x : DeclName × DependentSignatures.Profile Tower.Head) =>
      (x.1,x.2.arity,x.2.type)
    unless e.registration.profiles.map key == (p.entry.registration.profiles ++ e.collections).map key do
      throw "an operation changed its name, type or arity during universe elaboration"
    return src
  else throw "duplicated occurrence in the supplied signature"

def select (library : JudgmentTelescopes.Library) (root : Atom) (name : Option String)
    (forms : IndexedSource.Notation) : Decode Selection := do
  unless (library.map Prod.fst).Nodup do throw "duplicate dependency key"
  let m ← LbnfDecode.decode root
  let target := name.map (fun x => ([x],[]))
  let some (path,_) := target <|> m.entry | throw "missing indexed entry"
  let lib ← library.mapM fun (key,file) => do return (key,← LbnfDecode.decode file)
  let p ← IndexedSource.prepare lib m target .staticInclusion forms
  DependentFormation.Inherited.checkScopes library root name
  selection path p

/-- The declarations identifying a sort family can share a module
with inductive families. Hand the actual indexed blocks to the same
indexed compiler. Only the sort-scheme projection uses their heads. -/
def mixed (library : JudgmentTelescopes.Library) (root : Atom) (pick : Option String) :
    Decode Selection := do
  let src ← ParametricAssembly.decompose root
  let spine := match pick with
    | none => src.spine
    | some name => {src.spine with entry := some ([name],[])}
  let (target,plan) ← ParametricAssembly.applications spine
  let chosen := ({src with spine} : ParametricAssembly.Source Atom).restrict plan
  let blocks ← chosen.blocks.mapM fun (name,rows) => do
    let parts ← rows.mapM fun b => do
      if let ("BInductives",_) := ← LbnfDecode.node b then
        let .inductives fs ← (LbnfDecode.block b).run' (name,0) | throw "missing indexed family"
        return Sum.inl fs
      return Sum.inr (← ParametricScopes.sectionOf b)
    return (name,parts)
  unless blocks.any fun b => b.2.any Sum.isLeft do throw "expected an indexed family"
  DependentFormation.Inherited.check library root pick
  let lib ← library.mapM fun (key,file) => do return (key,← LbnfDecode.decode file)
  let deps := lib.map fun (name,m) => (name,ParametricAssembly.Dependency.ordinary m lib)
  let p ← IndexedSchemes.compile ⟨spine,blocks⟩ deps lib
  selection target p.program

open DependentJudgments
open Mettapedia.OSLF.MeTTaIL.Syntax (CollType)

mutual
/-- A later field can depend on the actual value at an earlier
position. Read that field with the instantiated telescope, including
the collection element and the sort of a remainder. The resulting
types remain proposals until the whole movement passes formation. -/
def inputsAt {n : Nat} (e : Entry) (scope : Names n) :
    Option (Term n) → Pattern → Option (List (String × Term n))
  | some t,.fvar x => some [(x,t)]
  | some t,.collection k items rest => do
    let (j,a) ← collElement? t
    guard (k = j)
    let rows ← memberInputs e scope a items
    return rows ++ rest.toList.map (·,t)
  | _,.apply label args => do
    let op ← constructor e label
    fieldInputs e scope op.before.arguments Fin.elim0 args
  | _,_ => some []
termination_by structural _ p => p

def memberInputs {n : Nat} (e : Entry) (scope : Names n) (ty : Term n) :
    List Pattern → Option (List (String × Term n))
  | [] => some []
  | x :: xs => return (← inputsAt e scope (some ty) x) ++ (← memberInputs e scope ty xs)
termination_by structural ps => ps

def fieldInputs {n k : Nat} (e : Entry) (scope : Names n) (Δ : Context k) :
    {j : Nat} → Assignment j n → List Pattern → Option (List (String × Term n))
  | _,_,[] => some []
  | j,σ,x::xs => do
    let t := subst σ (← slotTypeAt Δ j)
    let earlier ← inputsAt e scope (some t) x
    let arg ← expressionAt e (some t) scope x
    let later ← fieldInputs e scope Δ (Fin.cases arg σ) xs
    return earlier ++ later
termination_by structural _ _ ps => ps
end

def inputSort {n : Nat} (reserved names : List String) (t : Term n) :
    Decode InductiveSyntax.Term := do
  if let some (k,elem) := collElement? t then
    return .app (.name (JudgmentTelescopes.collTypeName k)) (← typeTerm reserved names elem)
  typeTerm reserved names t

def completeFields (e : Entry) (s : Site) : Decode Site := do
  let .movement m := s.statement | return s
  let names := m.context.map Prod.fst
  let missing := m.left.freeFvarNames.eraseDups.filter (!names.contains ·)
  if missing.isEmpty || (position s).isSome then return s
  let some current := e.atPosition (some s.afterObjects) | throw "missing object declaration"
  let env := (names ++ missing).reverse
  let scope : Names env.length := fun x => do
    let i := env.idxOf x
    if h : i < env.length then some (.var ⟨i,h⟩) else none
  let some typed := inputsAt current scope none m.left | return s
  let mut fields := m.context
  for x in missing do
    let some t := typed.lookup x | continue
    let a ← inputSort (current.view.map (·.source.label)) env t
    fields := fields ++ [(x,.inr a)]
  return {s with statement := .movement {m with context := fields}}

def collections (src : Selection) : Decode Selection := do
  let e ← assemble src.parts (Motion.collections src)
  let sites ← src.sites.mapM (completeFields e)
  if same : sites.map Site.origin = src.sites.map Site.origin then
    return ⟨⟨src.parts,sites⟩,src.target,by rw [same]; exact src.distinct⟩
  else throw "an inferred field changed its occurrence"

end Mettapedia.GSLT.Compilation.Correctness.IndCompiler.Contextual.Indexed
