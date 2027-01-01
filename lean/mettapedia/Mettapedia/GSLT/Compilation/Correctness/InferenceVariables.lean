module

public import Mettapedia.GSLT.Compilation.Correctness.ContextualCaptures
public import Mettapedia.GSLT.Compilation.Correctness.JudgmentFormation
public import Mettapedia.GSLT.Compilation.Correctness.Binding.FieldConversions
public import Mettapedia.GSLT.Compilation.Correctness.Interpretations.ParametricInputs
public import Mettapedia.GSLT.LanguageDef.ModuleSource.DeclarationBinding

/-!
# The arguments left implicit in an inference

Every occurrence has an expected sort and a list of surrounding binders,
nearest first. A condition is asked where its inputs are available. Its
outputs can determine where other conditions have to be asked. Sorting and
opening are separate operations. In particular a use of an already
abstracted parameter at explicit arguments supplies no new binding site.
-/

@[expose] public section
set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.IndCompiler.Contextual.InferenceVariables

open Mettapedia.GSLT.LanguageDef
open Mettapedia.GSLT.LanguageDef.ModuleSource
open Mettapedia.OSLF.MeTTaIL
open Syntax
open LbnfDecode (Decode)
open JudgmentTelescopes (Header Rule)

abbrev Slot := Option String × TypeExpr
abbrev Scope := List Slot
abbrev Fields := List (Pattern × TypeExpr)

structure Use where
  name : String
  sort : TypeExpr
  scope : Scope
  deriving DecidableEq

structure Question where
  scope : Scope
  inputs : Fields
  outputs : Fields

def Scope.labels (scope : Scope) := scope.map Prod.fst

def names (p : Pattern) := (CoreReduction.sites .left [] [] p).map (·.name)

def arguments (js : List LogicRelationDecl) (c : Judgments.Call) : Fields := Id.run do
  let some decl := js.find? (·.name == c.head) | return []
  return c.args.zip decl.argTypes

def split (headers : List Header) (js : List LogicRelationDecl) (c : Judgments.Call) :
    Fields × Fields :=
  let fields := arguments js c
  let n := ((headers.find? (·.name == c.head)).map (·.inputs.length)).getD fields.length
  (fields.take n, fields.drop n)

def ports (headers : List Header) (js : List LogicRelationDecl) :
    Judgments.Premise → Fields × Fields
  | .call c => split headers js c
  | .assuming c _ => (arguments js c, [])
  | .fresh .. => ([],[])
  | .proving (.holds .step) s t a b | .proving .path s t a b => ([(a,s)],[(b,t)])
  | .proving _ s t a b => ([(a,s),(b,t)],[])

/-- The positions whose enclosing declaration supplies a sort, including collection rests. -/
def uses (l : LanguageDef.Source) (fields : Fields) : List Use := fields.flatMap fun (p,t) =>
  (Captures.implicitSites [] p).filterMap fun site => do
    let o ← EquationSortInference.occurrenceAt? l [] t p site.path
    guard (site.names.length == o.binders.length)
    return ⟨site.name,o.sort,site.names.zip o.binders⟩

def fieldNames (fields : Fields) := (fields.flatMap fun (p,_) => names p).eraseDups

def binding (scope : Scope) (x : String) := scope.any (·.1 == some x)

def closest (seen : List Use) (x : String) : Option Use :=
  (seen.filter (·.name == x)).foldr (fun p prior =>
    match prior with
    | none => some p
    | some q => if p.scope.length ≤ q.scope.length then some p else some q) none

theorem closest_name {seen : List Use} {x : String} {u : Use} (h : closest seen x = some u) :
    u ∈ seen ∧ u.name = x := by
  induction seen generalizing u with
  | nil => simp [closest] at h
  | cons a rest ih =>
    simp only [closest, List.filter_cons] at h
    split at h
    · rename_i yes
      rw [List.foldr_cons] at h
      cases eq : closest rest x with
      | none =>
        unfold closest at eq
        rw [eq] at h
        cases h
        exact ⟨List.mem_cons_self,beq_iff_eq.mp yes⟩
      | some q =>
        have ok := ih eq
        unfold closest at eq
        rw [eq] at h
        dsimp only at h
        split at h
        · cases h; exact ⟨List.mem_cons_self,beq_iff_eq.mp yes⟩
        · cases h; exact ⟨List.mem_cons_of_mem _ ok.1,ok.2⟩
    · exact ⟨List.mem_cons_of_mem _ (ih h).1,(ih h).2⟩

def enclosing (seen : List Use) : Scope := (seen.flatMap Use.scope).eraseDups

def addNeeded (scope own extra need : Scope) : Scope :=
  let available := own ++ extra ++ scope
  if (Captures.positional (Scope.labels need) (Scope.labels available)).isSome then extra
  else (need.filter fun (n,_) => n.isSome && !(Scope.labels available).contains n) ++ extra

def needed (l : LanguageDef.Source) (bounds : Scope) (seen : List Use) (scope : Scope)
    (inputs : Fields) : Scope :=
  (uses l inputs).foldl (fun extra u =>
    if binding scope u.name then extra
    else match bounds.find? (·.1 == some u.name) with
    | some slot => if binding (u.scope ++ extra) u.name then extra else slot :: extra
    | none => match closest seen u.name with
      | some v => addNeeded scope u.scope extra v.scope
      | none => extra) []

def questions (headers : List Header) (js : List LogicRelationDecl) (scope : Scope) :
    Judgments.Premise → List Question
  | .fresh x t body => body.flatMap (questions headers js ((some x,t) :: scope))
  | .assuming c body =>
    ⟨scope, arguments js c, []⟩ :: body.flatMap (questions headers js scope)
  | p => [⟨scope,(ports headers js p).1,(ports headers js p).2⟩]
termination_by p => sizeOf p
decreasing_by all_goals simp_wf; decreasing_tactic

def localNames (scope : Scope) (xs : List Use) : List Use :=
  xs.filter fun u => !(binding scope u.name)

def ready (bound : List String) (seen : List Use) (q : Question) :=
  (fieldNames q.inputs).all fun x => bound.contains x || binding q.scope x || (closest seen x).isSome

/-- Process an available premise first. A cycle with no source has an
unconstrained input at the root. Reconsider uses after a shallower output. -/
def pass (l : LanguageDef.Source) (bound : List String) (bounds : Scope) :
    Nat → List Question → List Use → List Use
  | 0, _, seen => seen
  | _+1, [], seen => seen
  | k+1, head :: tail, seen =>
    let pending := head :: tail
    let i := (pending.findIdx? (ready bound seen)).getD 0
    let q := pending[i]?.getD head
    let given := (localNames q.scope (uses l q.inputs)).filterMap fun u =>
      if bound.contains u.name || (closest seen u.name).isSome then none
      else some {u with scope := []}
    let now := seen ++ given
    let here := needed l bounds now q.scope q.inputs ++ q.scope
    let found := (localNames here (uses l q.outputs)).map fun u => {u with scope := u.scope ++ here}
    pass l bound bounds k (pending.eraseIdx i) (now ++ found)

def settle (l : LanguageDef.Source) (bound : List String) (bounds : Scope) (qs : List Question) :
    Nat → List Use → Decode (List Use)
  | 0, _ => throw "the scopes of the inferred arguments do not settle"
  | k+1, seen => do
    let all := pass l bound bounds qs.length qs seen
    let picked := (all.map Use.name).eraseDups.filterMap (closest all)
    if picked == seen then return picked
    settle l bound bounds qs k picked

def frame (scope : Scope) : Captures.Frame :=
  scope.map fun (name,_) => (name,fun _ => .fvar (name.getD ""))

def rewriteCall (env : Captures.Env) (scope : Scope) (c : Judgments.Call) : Decode Judgments.Call := do
  return {c with args := ← Captures.termsIn env (frame scope) true [] c.args}

variable (l : LanguageDef.Source) (headers : List Header) (js : List LogicRelationDecl)
    (bounds : Scope) (seen : List Use) (env : Captures.Env)

mutual
def writePremise (scope : Scope) (p : Judgments.Premise) : Decode Judgments.Premise := do
  let more := needed l bounds seen scope (ports headers js p).1
  let within := more ++ scope
  let body ← match p with
    | .call c => pure <| Judgments.Premise.call (← rewriteCall env within c)
    | .proving k a b x y =>
       pure <| Judgments.Premise.proving k a b (← Captures.termIn env (frame within) true [] x)
         (← Captures.termIn env (frame within) true [] y)
    | .fresh x t ps =>
      pure <| Judgments.Premise.fresh x t (← writePremises ((some x,t) :: scope) ps)
    | .assuming c ps =>
      pure <| Judgments.Premise.assuming (← rewriteCall env within c) (← writePremises within ps)
  more.foldlM (fun inner (name,t) => do
    let some x := name | throw "an implicit condition requires a named binder"
    return .fresh x t [inner]) body
termination_by structural p

def writePremises (scope : Scope) : List Judgments.Premise → Decode (List Judgments.Premise)
  | [] => return []
  | p :: ps => return (← writePremise scope p) :: (← writePremises scope ps)
termination_by structural ps => ps
end

def capture (r : Rule) : Decode Rule := do
  let declared := r.arguments.map (·.name)
  let constants := (l.terms.filter (·.params.isEmpty)).map (·.label)
  let conclusion := Lexical.call constants declared r.conclusion
  let premises := r.premises.map (Lexical.premise constants declared)
  let goal := arguments js conclusion
  let qs := premises.flatMap (questions headers js [])
  let typed := uses l goal
  -- Operands of an explicit application may fix a shallower scope
  -- than a use under a binder. Read their sorts from the other sites.
  let extraSites := goal.flatMap fun (p,t) =>
    (Captures.implicitSites [] p).filterMap fun site => do
      guard site.names.isEmpty
      guard (EquationSortInference.occurrenceAt? l [] t p site.path).isNone
      let u ← closest typed site.name
      return {u with scope := []}
  let found := typed ++ extraSites
  let bounds := (enclosing found).filter fun s => !declared.contains (s.1.getD "")
  let bound := declared ++ (bounds.filterMap Prod.fst)
  let inputs := qs.flatMap fun q => localNames q.scope (uses l (q.inputs ++ q.outputs))
  let missing := ((found ++ inputs).map Use.name).eraseDups.filter (!bound.contains ·)
  if missing.isEmpty then return {r with conclusion, premises}
  if let some v := found.find? (binding bounds ·.name) then
    throw s!"{v.name} is bound and free in the conclusion of {r.name}"
  let initial := found.filter (missing.contains ·.name)
  let limit := 2 + missing.length + ((initial ++ inputs).map fun u => u.scope.length).sum
  let all ← settle l bound bounds qs limit initial
  let inferred ← missing.mapM fun x => do
    let some u := closest all x | throw s!"cannot infer the parameter {x} in {r.name}"
    return u
  let tails := ((goal ++ qs.flatMap (fun q => q.inputs ++ q.outputs)).flatMap fun f =>
    SortedRewriting.restNames f.1)
  for u in inferred do
    if tails.contains u.name && !u.scope.isEmpty then
      throw s!"declare the collection rest {u.name} below a binder in {r.name}"
  let extra ← inferred.mapM fun u =>
    JudgmentTelescopes.value u.name ((u.scope.reverse.map Prod.snd).foldr TypeExpr.arrow u.sort)
  let env : Captures.Env := inferred.filterMap fun u =>
    if u.scope.isEmpty then none else
    some ⟨⟨u.name,Scope.labels u.scope,u.scope.reverse.map Prod.snd,u.sort⟩,[]⟩
  let head ← rewriteCall env [] conclusion
  let body ← writePremises l headers js bounds inferred env [] premises
  return {r with arguments := r.arguments ++ extra, conclusion := head, premises := body}

/-- Explicit applications constrain a function even if there is no
bare occurrence at which to read its type. Collect the constraints on
the whole clause, including the places in its local hypotheses. -/
def functions (toType : InductiveSyntax.Term → Option TypeExpr) (r : Rule) :
    Decode Rule := do
  let ps := r.premises.map JudgmentFormation.premise
  let declared := r.arguments.map (·.name)
  let used := r.conclusion.args.flatMap ParametricRemainders.free ++
    ps.flatMap ParametricRemainders.termsIn
  let missing := used.eraseDups.filter (!declared.contains ·)
  if missing.isEmpty then return r
  let params ← r.arguments.mapM fun a => do
    let some ty := toType a.result | throw s!"indexed parameter {a.name}"
    return (a.name,ty)
  let raw : ParametricDecode.Rule TypeExpr :=
    {label := r.name, context := params, hypotheses := ps, goal := .judgment r.conclusion}
  unless (ParametricReplacements.operands raw).any (ParametricInputs.applied missing) do return r
  let d ← CollectionViews.vocabulary l
  let modes ← js.mapM fun j => do
    let h := headers.find? (·.name == j.name)
    let n := (h.map (·.inputs.length)).getD j.argTypes.length
    JudgmentFormation.declaration (ParametricDecode.heads d.families)
      ⟨j.name,j.argTypes.take n,j.argTypes.drop n,(h.map (·.observation)).getD .ordinary⟩
  let d := {d with signature := {d.signature with judgments := modes}}
  let written ← ParametricDeclarations.rule (fun t =>
    pure (Parametric.SortExpr.ofTypeExpr (V := Parametric.Parameter []) t)) raw
  let result ← ParametricRemainders.extend d ⟨[],by simp,written⟩
  let extra ← missing.mapM fun x => do
    let some t := result.body.context.lookup x | throw s!"no sort inferred for {x}"
    let some ty := t.toTypeExpr? | throw s!"expected an ordinary parameter {x}"
    JudgmentTelescopes.value x ty
  return {r with arguments := r.arguments ++ extra}

/-- An occurrence at an injected sort must use the same underlying
parameter as the original occurrence. A direct, explicitly typed word
takes precedence over a proposed sort. -/
def converted (toType : InductiveSyntax.Term → Option TypeExpr) (r : Rule) : Rule := Id.run do
  let arrows := FieldConversions.edges l
  if arrows.isEmpty then return r
  let declared := r.arguments.map (·.name)
  let constants := (l.terms.filter (·.params.isEmpty)).map (·.label)
  let conclusion := Lexical.call constants declared r.conclusion
  let ps := r.premises.map (Lexical.premise constants declared)
  let supplied := r.arguments.filterMap fun f => do return (f.name,← toType f.result)
  let qs := ps.flatMap (questions headers js [])
  let sites := arguments js conclusion ++ qs.flatMap (fun q => q.inputs ++ q.outputs)
  let typed := (uses l sites).map fun u => (u.name,u.sort)
  let known := supplied ++ FieldConversions.common arrows typed
  -- Bound arguments determine a function's domain. A free operand
  -- may itself need an injection into that domain.
  let functions := sites.flatMap fun (p,t) => FieldConversions.applied l [] [] p t
  let ctx := known ++ FieldConversions.common arrows functions
  return {r with
    conclusion := FieldConversions.call l arrows ctx js conclusion
    premises := ps.map (FieldConversions.premise l arrows js ctx)}

def read (toType : InductiveSyntax.Term → Option TypeExpr) (r : Rule) : Decode Rule := do
  let grammar := CoreReduction.canonicalGrammar l
  let lifted ← capture grammar headers js (converted grammar headers js toType r)
  let c := converted grammar headers js toType lifted
  -- The dependent formation checker still receives the original terms
  -- when not every parameter has an ordinary sort.
  return (functions grammar headers js toType c).toOption.getD c

#print axioms closest_name

end Mettapedia.GSLT.Compilation.Correctness.IndCompiler.Contextual.InferenceVariables
