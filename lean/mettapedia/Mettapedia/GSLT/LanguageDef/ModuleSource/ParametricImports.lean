module

public import Mettapedia.GSLT.LanguageDef.SortExtension
public import Mettapedia.GSLT.LanguageDef.ModuleSource.DeclaredApplications
public import Mettapedia.GSLT.LanguageDef.ModuleSource.ParametricDecode
public import Mettapedia.GSLT.LanguageDef.ModuleSource.Elaborate

/-!
# Linking signatures over enlarged sort contexts

At an import every earlier sort has its original arity. Constructors
retain their result and binding fields. The ordered hypotheses and all
their type annotations move along the same inclusion. Distinct imported
operators cannot silently occupy one name.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.LanguageDef.ModuleSource.ParametricImports

open Mettapedia.GSLT.LanguageDef.Parametric
open Mettapedia.OSLF.MeTTaIL.Syntax
open ParametricDecode (Family Context Declarations Hypothesis Goal heads)
open LbnfDecode (Decode)

variable {H K : Sorts}

def moveJudgment {A B} (f : A → B) (j : ParametricDecode.Judgment A) :
    ParametricDecode.Judgment B :=
  ⟨j.form.map f,j.observation⟩

def moveHypothesis {A B} (f : A → B) : Hypothesis A → Hypothesis B
  | .call c => .call c
  | .fresh x a body => .fresh x (f a) (body.map (moveHypothesis f))
  | .assuming c body => .assuming c (body.map (moveHypothesis f))
  | .proving c bs ends l r => .proving c (bs.map f) (ends.map (Prod.map f f)) l r
  | .absent x t => .absent x t
  | .each c x p => .each c x (moveHypothesis f p)

def moveRule {A B} (f : A → B) (r : ParametricDecode.Rule A) : ParametricDecode.Rule B :=
  ⟨r.label,r.context.map (Prod.map id f),r.hypotheses.map (moveHypothesis f),r.goal,
   r.instances.map (fun x => ⟨x.head,x.occurrence,x.arguments.map f⟩),r.bindings,r.remainders⟩

def weaken (h : Extends H K) (d : Declarations H) : Declarations K :=
  ⟨d.constructors.map (Scheme.weaken h Constructor.map),
    d.judgments.map (Scheme.weaken h moveJudgment),
    d.rules.map (Scheme.weaken h moveRule)⟩

def combine (a b : Declarations H) : Declarations H :=
  ⟨a.constructors ++ b.constructors, a.judgments ++ b.judgments, a.rules ++ b.rules⟩

/-- Linking retains the number and order of rules in each component. -/
theorem rule_labels (h : Extends H K) (d : Declarations H) (added : Declarations K) :
    (combine (weaken h d) added).rules.map (·.body.label) =
      d.rules.map (·.body.label) ++ added.rules.map (·.body.label) := by
  simp [combine, weaken, Scheme.weaken, moveRule, Function.comp_def]

/-- Every old constructor position embeds in the joined signature. -/
def inclusion (h : Extends H K) (d : Declarations H) (added : Declarations K) :
    Inclusion h (.ofList d.constructors) (.ofList (combine (weaken h d) added).constructors) :=
  Inclusion.interval h d.constructors [] added.constructors

def labels (fs : List Family) : List String := fs.map (·.head.name)

private theorem lookup {fs : List Family} (unique : (labels fs).Nodup) {f : Family}
    (member : f ∈ fs) : heads fs f.head.name = some f.names.length := by
  induction fs with
  | nil => cases member
  | cons g gs ih =>
    simp only [labels,List.map_cons,List.nodup_cons] at unique
    rcases List.mem_cons.mp member with rfl | later
    · simp [heads]
    · have ne : g.head.name ≠ f.head.name := fun eq =>
        unique.1 (eq.symm ▸ List.mem_map_of_mem later)
      simpa [heads,ne] using ih unique.2 later

theorem included {small large : List Family} (subset : small ⊆ large)
    (unique : (labels large).Nodup) : Extends (heads small) (heads large) := by
  intro c n h
  obtain ⟨f,found,rfl⟩ := Option.map_eq_some_iff.mp h
  have name : f.head.name = c := by simpa using List.find?_some found
  subst c
  exact lookup unique (subset (List.mem_of_find?_eq_some found))

def vocabulary (imports : List Context) (new : List Family) :=
  imports.flatMap Context.families ++ new

theorem inclusionOf {imports : List Context} {new : List Family}
    (ok : (labels (vocabulary imports new)).Nodup) {c : Context} (member : c ∈ imports) :
    Extends (heads c.families) (heads (vocabulary imports new)) :=
  included (fun _ inC => List.mem_append_left _ (List.mem_flatMap.mpr ⟨c,member,inC⟩)) ok

def inherited (imports : List Context) (new : List Family)
    (ok : (labels (vocabulary imports new)).Nodup) :
    Declarations (heads (vocabulary imports new)) :=
  let parts := imports.attach.map fun c => weaken (inclusionOf ok c.property) c.val.signature
  ⟨parts.flatMap Declarations.constructors, parts.flatMap Declarations.judgments,
    parts.flatMap Declarations.rules⟩

/-- An existing signature plus declarations written in its scope. -/
def link (imports : List Context) (new : List Family)
    (ok : (labels (vocabulary imports new)).Nodup)
    (own : Declarations (heads (vocabulary imports new))) : Context :=
  ⟨_,combine (inherited imports new ok) own⟩

/-- Each supplying signature has its own interval in the linked signature.
This is the inclusion used to transport binding syntax, independently of
the particular argument sorts chosen by a client. -/
theorem linked_inclusion (imports : List Context) (new : List Family)
    (ok : (labels (vocabulary imports new)).Nodup)
    (own : Declarations (heads (vocabulary imports new))) {c : Context} (hc : c ∈ imports) :
    Nonempty (Inclusion (inclusionOf ok hc) (.ofList c.signature.constructors)
      (.ofList (link imports new ok own).signature.constructors)) := by
  let parts := imports.attach.map fun i => weaken (inclusionOf ok i.property) i.val.signature
  have found : weaken (inclusionOf ok hc) c.signature ∈ parts :=
    List.mem_map.mpr ⟨⟨c,hc⟩,List.mem_attach _ _,rfl⟩
  obtain ⟨ls,rs,eq⟩ := List.append_of_mem found
  change Nonempty (Inclusion (inclusionOf ok hc) (.ofList c.signature.constructors)
    (.ofList (parts.flatMap Declarations.constructors ++ own.constructors)))
  rw [eq, List.flatMap_append, List.flatMap_cons]
  simp only [List.append_assoc]
  have sub := Inclusion.interval (inclusionOf ok hc) c.signature.constructors
    (ls.flatMap Declarations.constructors) (rs.flatMap Declarations.constructors ++ own.constructors)
  rw [List.append_assoc] at sub
  exact ⟨sub⟩

/-- An imported rule retains its label, local sort context, ordered
hypotheses and body, even in a join with other suppliers. -/
theorem linked_rule (imports : List Context) (new : List Family)
    (ok : (labels (vocabulary imports new)).Nodup)
    (own : Declarations (heads (vocabulary imports new))) {c : Context} (hc : c ∈ imports)
    {r : Scheme (heads c.families) ParametricDecode.Rule} (hr : r ∈ c.signature.rules) :
    r.weaken (inclusionOf ok hc) moveRule ∈ (link imports new ok own).signature.rules := by
  refine List.mem_append_left _ (List.mem_flatMap.mpr ⟨weaken (inclusionOf ok hc) c.signature, ?_, ?_⟩)
  · exact List.mem_map.mpr ⟨⟨c,hc⟩,List.mem_attach _ _,rfl⟩
  · exact List.mem_map_of_mem hr

def checkNames (c : Context) : Decode Context := do
  unless (c.signature.constructors.map (·.body.label)).Nodup do throw "conflicting constructors"
  unless (c.signature.judgments.map (·.body.form.label)).Nodup do throw "conflicting judgments"
  return c

/-- Check each old type against the actual declarations of the import.
A nominal head cannot be used at a new arity. -/
def ordinarySort (H : Sorts) (t : TypeExpr) : Decode (Ty H (Parameter [])) :=
  let s := SortExpr.ofTypeExpr (V := Parameter []) t
  if valid : s.formed H (fun _ => true) then .ok ⟨s,valid⟩
  else .error s!"undeclared sort in {repr t}"

def ordinaryField (H : Sorts) : TermParam → Decode (Field (Ty H (Parameter [])))
  | .simple x t => return ⟨x,[],← ordinarySort H t⟩
  | .abstractionNamed binder x (.arrow a b) =>
    return ⟨x,[(binder,← ordinarySort H a)],← ordinarySort H b⟩
  | .abstractionNamed binder x (.base a) => do
    let s ← ordinarySort H (.base a)
    return ⟨x,[(binder,s)],s⟩
  | .abstractionNamed .. => throw "malformed binder sort"
  | .multiAbstractionNamed .. => throw "multiple abstraction requires its occurrence arity"

def ordinaryConstructor (H : Sorts) (r : GrammarRule) : Decode (Scheme H Constructor) := do
  if r.evalPolicy?.isSome || r.algebra?.isSome then
    throw s!"{r.label} requires its computation or collection laws"
  if let [.simple _ (.collection ..)] := r.bareParams then
    throw s!"{r.label} requires its bare collection representation"
  return ⟨[],.nil,⟨r.label,← r.params.mapM (ordinaryField H),
    ← ordinarySort H (.base r.category),r.syntaxPattern⟩⟩

def ordinaryCondition (H : Sorts) : Premise → Decode (Hypothesis (Ty H (Parameter [])))
  | .relationQuery j ps => return .call ⟨j,ps⟩
  | .freshness c => return .absent c.varName c.term
  | .congruence l r => return .proving (.holds .step) [] none l r
  | .scopedStep p => do
    let t ← ordinarySort H p.resultType
    return .proving (.holds .step) (← p.binders.mapM (ordinarySort H)) (some (t,t)) p.source p.target
  | .forAll c x p => return .each c x (← ordinaryCondition H p)

/-- The selected source rule keeps its original binding declaration.
The type of a contextual formal is its explicit telescope followed by
its result. Each occurrence receives its own substitution. -/
def preparedRule (H : Sorts) (p : DeclaredApplications.Prepared) (equation : Bool := false) :
    Decode (ParametricDecode.Rule (Ty H (Parameter []))) := do
  let r := p.rule
  let inputs ← r.typeContext.mapM fun (x,t) => do return (x,← ordinarySort H t)
  let goal := if equation then Goal.equation r.left r.right else Goal.rewriting r.left r.right
  return ⟨r.name,inputs,← r.premises.mapM (ordinaryCondition H),goal,[],r.bindings,p.remainders⟩

def ordinaryRule (H : Sorts) (r : RewriteRule) (equation : Bool := false) :
    Decode (Scheme H ParametricDecode.Rule) := do
  let p ← DeclaredApplications.prepare r
  return ⟨[],.nil,← preparedRule H p equation⟩

/-- Embed a presentation of ordinary fixed-arity signatures. A feature
without a counterpart in this projection is reported at its declaration. -/
def ordinary (l : LanguageDef.Source) : Decode Context := do
  let fs := l.types.map (fun d => Family.mk d [])
  unless (labels fs).Nodup do throw "duplicate sort in the supplying language"
  let H := heads fs
  let cs ← l.terms.mapM (ordinaryConstructor H)
  let es ← l.equations.mapM fun e =>
    ordinaryRule H ⟨e.name,e.typeContext,e.premises,e.left,e.right,e.bindings⟩ true
  let rs ← l.rewrites.mapM (fun r => ordinaryRule H r)
  checkNames ⟨fs,⟨cs,[],es ++ rs⟩⟩

end Mettapedia.GSLT.LanguageDef.ModuleSource.ParametricImports
