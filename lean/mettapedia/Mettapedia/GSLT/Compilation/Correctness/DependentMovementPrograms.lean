module

public import Mettapedia.GSLT.Compilation.Correctness.DependentMovementReading
public import Mettapedia.GSLT.Compilation.Correctness.IndexedSchemes
public import Mettapedia.GSLT.Compilation.Correctness.LocalSortReferences
public import Mettapedia.GSLT.Compilation.Correctness.Interpretations.ParametricCarriers

/-!
# Formation of a dependent movement program

Each source position contributes exactly one schema. Its source
identifier and local scope are recovered from the elaboration of
that very occurrence. Every declaration is checked before accepting
any result, including declarations unused by the proposed run.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.DependentJudgments.Motion

open Mettapedia.GSLT.LanguageDef
open Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation
open ModuleSource
open PathPremises (Shape)

variable {ds : Signature} {n m : Nat}

open MovementTelescopes (Selection Site)
open LbnfDecode (Decode)
open Mettapedia.Languages.MeTTa.OSLFCore (Atom)
open FormationSensitive (ContextFormation)

open Mettapedia.OSLF.MeTTaIL.Syntax (CollType TypeExpr)
open ParametricDecode (Hypothesis)

/-- A collection type can first appear in a clause, even if the
declaration of every constructor and judgment is collection-free. -/
def hypothesisKinds : Hypothesis TypeExpr → List CollType := LocalReplies.fold fun p inner =>
  (match p with
    | .call c => patternsKinds c.args
    | .fresh _ a _ => typeExprKinds a
    | .assuming h _ => patternsKinds h.args
    | .proving _ bs ends x y => bs.flatMap typeExprKinds ++
        ends.toList.flatMap (fun (l,r) => typeExprKinds l ++ typeExprKinds r) ++
        patternKinds x ++ patternKinds y
    | .absent _ x => patternKinds x
    | .each _ _ _ => []) ++ inner.flatten

def collections (s : Selection) : List CollType :=
  s.sites.flatMap fun site =>
    match site.statement with
    | .inference r => sectionKinds (.inferences [r])
    | .movement r =>
      (if r.context.any fun (x,_) => 0 < LocalReplies.level (outcome r) r.premises x
        then [.vec] else []) ++
      r.context.flatMap (fun (_,a) => Sum.elim typeExprKinds termKinds a) ++
      r.premises.flatMap hypothesisKinds ++ patternKinds r.left ++ patternKinds r.right ++
      r.localSorts.flatMap (fun a => termKinds a.2)

abbrev Advice := Entry → Site → Suggestions

def allowance (e : Entry) : Nat :=
  1 + 4 * (e.registration.profiles.map fun p => DependentFormation.depth p.2.type).sum

structure Theory where
  source : Selection
  entry : Entry
  judgments : Signature
  sites : List (Scheme judgments)
  advice : Advice
  objects : assemble source.parts (collections source) = .ok entry
  headers : signature entry (JudgmentTelescopes.headers source.parts) = some judgments
  installed : source.sites.mapM (fun site => lower entry judgments (advice entry site) site) =
    some sites

def compile (s : Selection) (advice : Advice) : Decode Theory := do
  match ok : assemble s.parts (collections s) with
  | .error msg => throw msg
  | .ok e =>
    match hs : signature e (JudgmentTelescopes.headers s.parts) with
    | none => throw "ill-scoped dependent judgment signature"
    | some sig =>
      match made : s.sites.mapM (fun site => lower e sig (advice e site) site) with
      | none => throw "unresolved dependent movement or inference"
      | some rs => return ⟨s,e,sig,rs,advice,ok,hs,made⟩

section InferenceSchemes

open Parametric (SortExpr)
open Mettapedia.OSLF.MeTTaIL.Syntax (Pattern)
open ContextualOperationDeclarations (Argument)

/-- The inferred occurrence groups come with a solution of all source
constraints. Replaying that solution reconstructs the same groups and
the intrinsically typed inference body. -/
theorem inferred_groups {H : Parametric.Sorts} (d : ParametricDecode.Declarations H)
    (r : Parametric.Scheme H ParametricDecode.Rule) {gs}
    (ok : SortEvidence.ruleGroups d r = .ok gs) :
    ∃ p ts, SortInference.constraints d r.body = .ok p ∧
      ParametricSource.choices p = .ok ts ∧
      Parametric.Unification.Solves (SortInference.assignment ts) p.constraints ∧
      SortEvidence.replayRule d r ts = .ok gs ∧
      ∃ body, ParametricSource.reconstruct d r.body ts = .ok body := by
  unfold SortEvidence.ruleGroups at ok
  obtain ⟨p,hp,next⟩ := SortReadback.bind_ok ok
  obtain ⟨ts,ht,next⟩ := SortReadback.bind_ok next
  obtain ⟨groups,hg,next⟩ := SortReadback.bind_ok next
  obtain ⟨body,hb,last⟩ := SortReadback.bind_ok next
  cases last
  have pass : SortEvidence.accepts p ts := by
    by_contra absent
    simp [SortEvidence.groups,absent] at hg
    cases hg
  refine ⟨p,ts,hp,ht,((SortEvidence.accepts_iff ..).mp pass).2,?_,body,hb⟩
  simp [SortEvidence.replayRule,hp,hg,hb,bind,Except.bind]
  rfl

/-- Explicit sort arguments are consumed in the solver's occurrence
order. Operation and judgment labels have independent namespaces. -/
structure Heads where
  ops : List String
  calls : List String

open IndexedSchemes (Supply reserve binding sortTerm formal)

def Heads.forContext (d : ParametricDecode.Context) : Heads :=
  ⟨d.signature.constructors.filterMap fun f => if f.names.isEmpty then none else some f.body.label,
   d.signature.judgments.filterMap fun j => if j.names.isEmpty then none else some j.body.form.label⟩

def Heads.call (h : Heads) (c : Judgments.Call) : Supply Judgments.Call := do
  let sorts ← IndexedSchemes.parameters h.calls c.head
  return {c with args := sorts ++ (← IndexedSchemes.explicitList h.ops c.args)}

/-- Traverse local hypotheses in the same scope as the source rule.
The implicit arguments of an assumption precede those of its body. -/
def Heads.openPremise {V : Type} (h : Heads) (name : V → String) :
    Hypothesis (SortExpr V) → Supply (Hypothesis LocalSortReferences.Annotation)
  | .call c => return .call (← h.call c)
  | .assuming c ps => return .assuming (← h.call c) (← ps.mapM (h.openPremise name))
  | .fresh x t ps => do
    let a := LocalSortReferences.annotation name t
    return .fresh x a (← ps.mapM (h.openPremise name))
  | .proving k bs ends x y => do
    let asType := LocalSortReferences.annotation name
    let bs' := bs.map asType
    let ends' := ends.map (Prod.map asType asType)
    return .proving k bs' ends' (← IndexedSchemes.explicit h.ops x)
      (← IndexedSchemes.explicit h.ops y)
  | .absent x t => return .absent x (← IndexedSchemes.explicit h.ops t)
  | .each c x body => return .each c x (← h.openPremise name body)

/-- The inserted sort pattern can occur underneath a local binder. Keep
the author's term binders and choose a disjoint sort spelling. -/
def patternBinders : Pattern → List String
  | .lambda x b => x.toList ++ patternBinders b
  | .multiLambda _ xs b => xs ++ patternBinders b
  | .apply _ ps | .collection _ ps _ => ps.flatMap patternBinders
  | .subst b x => patternBinders b ++ patternBinders x
  | .fvar _ | .bvar _ => []

def localBinders {V : Type} : Hypothesis V → List String
  | .fresh x _ ps => x :: ps.flatMap localBinders
  | .assuming _ ps => ps.flatMap localBinders
  | .each _ x body => x :: localBinders body
  | _ => []

/-- Sort variables and term variables may have the same spelling. Open
the sort telescope first under fresh names, and rename only the sort
occurrences. A repeated premise consumes a new group at its own site. -/
def specialize (d : ParametricDecode.Context) (w : ParametricDeclarations.Written ParametricDecode.Rule) :
    Decode MovementTelescopes.Statement := do
  -- The sort solver reads a fixed group at its individual domains.
  -- Elaboration keeps the original grouped abstraction and its names.
  let view := ParametricInputs.forSorts d w.body
  let context := w.body.context ++ (← ParametricRemainders.additions d {w with body := view})
  let w := {w with body := ParametricInputs.resolve d {w.body with context}}
  let r ← ParametricDeclarations.check (ParametricDecode.heads d.families)
    ParametricDeclarations.rule {w with body := {view with context}}
  let groups ← SortEvidence.ruleGroups d.signature r
  let bound := w.body.context.map Prod.fst ++ w.body.hypotheses.flatMap localBinders ++
    (ParametricReplacements.operands w.body).flatMap patternBinders
  let ρ := reserve bound w.names
  let name := fun v : Parametric.Parameter w.names => binding ρ v.val
  let supply := (SortEvidence.polymorphic groups).map fun (f,ts) =>
    (f,ts.map fun t => t.subst fun x => .param (binding ρ x))
  let h := Heads.forContext d
  let args := ρ.map (formal ∘ Prod.snd) ++ w.body.context.map fun (x,t) =>
    Argument.mk x [] (sortTerm name t)
  let emit : Supply MovementTelescopes.Statement := do
    let typed ← w.body.hypotheses.mapM (h.openPremise name)
    let avoid := bound ++ args.map (·.name) ++ d.families.map (·.head.name) ++
      d.signature.constructors.map (·.body.label) ++ d.signature.judgments.map (·.body.form.label) ++
      (ParametricReplacements.operands w.body).flatMap Pattern.freeFvarNames
    let (aliases,ps) ← liftM (LocalSortReferences.prepare avoid typed)
    match w.body.goal with
    | .judgment c =>
      let some j := d.signature.judgments.find? (·.body.form.label == c.head)
        | throw "undeclared judgment"
      unless j.body.observation == .ordinary do throw "a computation cannot be supplied by an inference"
      let some pre := ps.mapM JudgmentFormation.restore
        | throw "a premise cannot be represented in the judgment telescope"
      return .inference ⟨w.body.label,args,pre,← h.call c,none,aliases⟩
    | .rewriting x y | .equation x y =>
      let eq := match w.body.goal with | .equation .. => true | _ => false
      let ctx := args.map fun f => (f.name,Sum.inr f.result)
      return .movement ⟨w.body.label,ctx,ps,eq,← IndexedSchemes.explicit h.ops x,
        ← IndexedSchemes.explicit h.ops y,aliases⟩
  let (out,remaining) ← emit.run supply
  unless remaining.isEmpty do throw s!"unconsumed sort arguments at {w.body.label}"
  return out

def numbered (o : MovementTelescopes.Origin) (after : Nat)
    (xs : List MovementTelescopes.Statement) : List Site :=
  xs.zipIdx.map fun (s,i) => ⟨{o with reading := i},s,after⟩

theorem numbered_origin (o : MovementTelescopes.Origin) (after : Nat)
    (xs : List MovementTelescopes.Statement) (s : Site) (mem : s ∈ numbered o after xs) :
    s.origin.written = o.written ∧ s.afterObjects = after ∧
      xs[s.origin.reading]? = some s.statement := by
  obtain ⟨⟨t,i⟩,atIndex,rfl⟩ := List.mem_map.mp mem
  exact ⟨rfl,rfl,by simpa using List.mem_zipIdx_iff_getElem?.mp atIndex⟩

def schemeStatements (d : ParametricDecode.Context) (scope : ParametricCarriers.Scope)
    (o : MovementTelescopes.Origin) (raw : Atom) :
    Decode (List MovementTelescopes.Statement) := do
  let w := ParametricDeclarations.reading (ParametricAssembly.slots [d]) (← ParametricDecode.rule raw)
  ParametricCarriers.formed scope o (specialize d) w

/-- Each declaration stays at its original block and rule ordinal.
Family operations have their full dependent telescope. -/
def schemeSection (d : ParametricDecode.Context) (scope : ParametricCarriers.Scope)
    (origin : MovementTelescopes.Origin) (b : Atom) :
    Decode MovementTelescopes.Declarations := do
  match ← LbnfDecode.node b with
  | ("BTypes",[items]) =>
    let fs ← (← LbnfDecode.list items).mapM ParametricDecode.family
    let parts := fs.map fun f =>
      if f.names.isEmpty then JudgmentTelescopes.Section.objects (.types [f.head])
      else .objects (.inductives [IndexedSchemes.familyHeader f])
    return {parts}
  | ("BTerms",[items]) =>
    let rows ← (← LbnfDecode.list items).filterM fun row =>
      return (← ParametricDecode.priorityRow row).isNone
    let cs ← rows.mapM ParametricDecode.constructor
    return {parts := [.objects (.operations (cs.map IndexedSchemes.operation))]}
  | (tag,[items]) =>
    if tag == "BInferences" || tag == "BRewrites" || tag == "BEquations" then
      let rows ← if tag == "BInferences" then Judgments.Notation.inferences items
                 else LbnfDecode.list items
      let statements ← rows.zipIdx.mapM fun (row,i) =>
        schemeStatements d scope {origin with position := i} row
      return {sites := statements.zipIdx.flatMap fun (xs,i) =>
        numbered {origin with position := i} 0 xs}
    MovementTelescopes.sectionAt origin b
  | _ => MovementTelescopes.sectionAt origin b

/-- Retain every existing reading. A declaration using implicit sort
arguments gets a second reading with the same imports, block order and
positions. The selected vocabulary is shared by all those sites. -/
def writtenSites (library : JudgmentTelescopes.Library) (root : Atom) (name : Option String) :
    Decode Selection := do
  match MovementTelescopes.select library root name with
  | .ok s => return s
  | .error msg =>
    let plan ← MovementTelescopes.selected root name
    let blocks ← MovementTelescopes.foldLayers (fun _ b => pure [b]) List.flatten library
      (library.length + 1) [] plan
    let .ok d := ParametricAssembly.merge [] blocks | throw msg
    let scope ← ParametricCarriers.prepare d library plan
    MovementTelescopes.selectUsing (schemeSection d scope) library root name

end InferenceSchemes

namespace Theory

variable (T : Theory)

theorem aligned : List.Forall₂
    (fun site r => lower T.entry T.judgments (T.advice T.entry site) site = some r)
    T.source.sites T.sites :=
  List.mapM_eq_some_iff_forall₂.mp T.installed

theorem count : T.source.sites.length = T.sites.length := T.aligned.length_eq

abbrev Index := Fin T.source.sites.length
abbrev original (i : T.Index) := T.source.sites.get i
abbrev atIndex (i : T.Index) := T.sites.get (i.cast T.count)

theorem distinct (i j : T.Index) (h : (T.original i).origin = (T.original j).origin) : i = j :=
  MovementTelescopes.same_origin T.source i j h

theorem occurred (i : T.Index) :
    lower T.entry T.judgments (T.advice T.entry (T.original i)) (T.original i) =
      some (T.atIndex i) :=
  (List.forall₂_iff_get.mp T.aligned).2 i.val i.isLt (i.cast T.count).isLt

theorem origin (i : T.Index) :
    ∃ current, T.entry.atPosition (some (T.original i).afterObjects) = some current ∧
    ∃ c p, clause (T.original i).statement = some c ∧
      parameters current c.arguments = some p ∧ (T.atIndex i).size = p.size ∧
      HEq (T.atIndex i).telescope p.context := by
  obtain ⟨current,active,c,p,src,scope,ps,g,_,_,eq⟩ := written _ _ _ (T.occurred i)
  rw [← eq]
  exact ⟨current,active,c,p,src,scope,rfl,.rfl⟩

def declarations : List Check :=
  (program T.entry).profiles.map (fun p => .scope (.snoc .nil p.2.type)) ++
  T.judgments.map (fun j => .scope j.telescope) ++ T.sites.flatMap Scheme.formation

structure Formed : Prop where
  constants : ∀ p ∈ (program T.entry).profiles,
    ContextFormation (rules T.entry) (.snoc .nil p.2.type)
  judgments : ∀ j ∈ T.judgments, ContextFormation (rules T.entry) j.telescope
  sites : ∀ i : T.Index, Valid T.entry (T.atIndex i).formation

theorem declared : Valid T.entry T.declarations ↔ T.Formed := by
  unfold declarations Valid
  simp only [List.mem_append,or_imp,forall_and,List.forall_mem_map,List.forall_mem_flatMap]
  have scope_ok : ∀ {n} (Γ : Context n),
      DependentFormation.Answers (program T.entry) (Check.scope Γ).answer ↔
        ContextFormation (rules T.entry) Γ := fun Γ =>
    DependentFormation.answers_iff (P := program T.entry) (.context Γ)
  simp only [scope_ok]
  constructor
  · intro h
    exact ⟨h.1.1,h.1.2,fun i => h.2 _ (List.get_mem T.sites (i.cast T.count))⟩
  · intro h
    refine ⟨⟨h.constants,h.judgments⟩,?_⟩
    intro r mem
    obtain ⟨i,rfl⟩ := List.mem_iff_get.mp mem
    exact h.sites (i.cast T.count.symm)

theorem verified : (∃ h, replay T.entry T.declarations h) ↔ T.Formed :=
  (replay_iff _ _).trans T.declared

end Theory

end Mettapedia.GSLT.Compilation.Correctness.DependentJudgments.Motion
