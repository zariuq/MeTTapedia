module

public import Mettapedia.GSLT.Compilation.Correctness.TypedOccurrences
public import Mettapedia.GSLT.LanguageDef.ModuleSource.ApplicationContexts
public import Mettapedia.GSLT.Compilation.Correctness.SortEvidence
public import Mettapedia.GSLT.Compilation.Correctness.CollectionViews
public import Mettapedia.GSLT.Compilation.Correctness.CaptureContexts

/-!
# Reading typed sites of ordinary schematic steps

The source index and the instantiation of its implicit sort arguments
select a site. Every successfully reconstructed choice is available.
When the arguments are uniquely inferred the executable reader supplies
a distinguished site. No restriction is placed on the shapes of the
request and the reply, or on how many times a term variable occurs.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.TypedOccurrenceReader

open Mettapedia.OSLF.MeTTaIL
open Syntax
open Mettapedia.GSLT.LanguageDef.Parametric
open Mettapedia.GSLT.LanguageDef.ModuleSource
open ParametricDecode (Declarations heads)
open ParametricSource (At environment)
open TypedOccurrences (Formation Demand Sites)
open LbnfDecode (Decode)

variable {H : Sorts} {V : Type} {l : LanguageDef.Source}

/-- Use the declared sorts of external relation arguments. A relation
does not become an object constructor. -/
def relation (H : Sorts) (j : LogicRelationDecl) : Decode (Scheme H ParametricDecode.Judgment) := do
  let ts ← j.argTypes.mapM (ParametricImports.ordinarySort H)
  return ⟨[],.nil,⟨⟨j.name,ParametricDecode.judgment.slots 0 ts,[]⟩,.ordinary⟩⟩

def signature (l : LanguageDef.Source) (relations : List LogicRelationDecl) : Decode ParametricDecode.Context := do
  let c ← CollectionViews.vocabulary l
  let js ← relations.mapM (relation (heads c.families))
  ParametricImports.checkNames {c with signature := {c.signature with judgments := js}}

/-- A module can expose different implicit operations at different
declarations. The table follows the ordinal of each surviving source
row. Bare standalone languages have no module boundary. -/
structure LiteralScopes where
  rewrites : Array (List String)
  equations : Array (List String)
  marked : List String
  deriving DecidableEq

/-- Keep the source of a signature as well as the checked declaration data. -/
structure Reading (l : LanguageDef.Source) where
  relations : List LogicRelationDecl
  source : ParametricDecode.Context
  accepted : signature l relations = .ok source
  scopes : Option LiteralScopes := none

def readAt (l : LanguageDef.Source) (relations : List LogicRelationDecl) (scopes : Option LiteralScopes) :
    Decode (Reading l) :=
  match h : signature l relations with
  | .error msg => .error msg
  | .ok c => .ok ⟨relations,c,h,scopes⟩

def read (l : LanguageDef.Source) (relations : List LogicRelationDecl) : Decode (Reading l) :=
  readAt l relations none

theorem readAt_iff (r : Reading l) (relations : List LogicRelationDecl) (scopes : Option LiteralScopes) :
    readAt l relations scopes = .ok r ↔ r.relations = relations ∧ r.scopes = scopes := by
  constructor
  · intro ok
    unfold readAt at ok
    split at ok
    · contradiction
    · cases ok; exact ⟨rfl,rfl⟩
  · rintro ⟨rfl,rfl⟩
    obtain ⟨rs,s,h,cs⟩ := r
    unfold readAt
    split <;> rename_i eq
    · rw [h] at eq
      contradiction
    · cases Except.ok.inj (h.symm.trans eq)
      rfl

/-- The standalone reader has no lexical module assignments. -/
def Reading.standalone (r : Reading l) (relations : List LogicRelationDecl) : Prop :=
  r.relations = relations ∧ r.scopes = none

def Reading.ruleScope (r : Reading l) (i : Nat) :=
  r.scopes.map fun t => t.rewrites[i]?.getD []

def Reading.lawScope (r : Reading l) (i : Nat) :=
  r.scopes.map fun t => t.equations[i]?.getD []

/-- Return a sort in the old vocabulary only when it has an actual
ordinary reading. -/
def original (a : Ty H V) : Decode TypeExpr :=
  match a.expr.toTypeExpr? with
  | some t => .ok t
  | none => .error "a sort argument is outside the ordinary vocabulary"

variable {d : Declarations H} {E : ParametricSource.Environment d V}

/-- Both sides of a step are read from their own typed positions. -/
def demand {Γ : List (Ty H V)} (j : At E Γ) : Decode Demand := do
  match j.head with
  | ⟨.inr (.holds .step),σ⟩ =>
    return .call (← Γ.mapM original) (← original (σ ParametricSource.before))
      (← original (σ ParametricSource.after))
  | ⟨.inl i,σ⟩ =>
    let fields := (d.judgments.get i).body.form.fields
    return .relation (← fields.mapM fun p => original (p.body.subst σ))
  | ⟨.inr _,_⟩ => throw "expected a step observation"

def locals (E : ParametricSource.Environment d V) : Decode TypedOccurrences.Context :=
  E.context.mapM fun (x,t) => do
    let (bs,a) := ParametricSource.arity E (x,t)
    return (x,← bs.mapM original,← original a)

/-- A quantified premise introduces its own variable. The reference
instance binds it only while discharging the inner obligation. -/
def bind (E : ParametricSource.Environment d V) (x : String) (s : Ty H V) :
    ParametricSource.Environment d V := ⟨(x,s) :: E.context,(x,0) :: E.dependencies,E.captures⟩

/-- All premises retain their evidence. A collection occurrence records
which parameter was selected and a proof of its element sort. -/
inductive Obligation (d : Declarations H) (V : Type) :
    ParametricSource.Environment d V → Type where
  | claim {E : ParametricSource.Environment d V} (scope : List (Ty H V)) (q : At E scope) : Obligation d V E
  | freshness {E : ParametricSource.Environment d V} (name : Fin E.context.length ⊕ String)
      (term : ParametricSource.Typed E []) : Obligation d V E
  | each {E : ParametricSource.Environment d V} (i : Fin E.context.length) (k : CollType) (a : Ty H V)
      (collection : (E.context.get i).2 = Ty.collection k a) (x : String)
      (inner : Obligation d V (bind E x a)) : Obligation d V E

abbrev Components (E : ParametricSource.Environment d V) :=
  List (Obligation d V E) × At E []

def Obligation.shape (ctx : CaptureContexts.Context) :
    {E : ParametricSource.Environment d V} → Obligation d V E → Decode Demand
  | _, .claim _ j => demand j
  | _, .freshness .. => return .fresh
  | e, .each i _ a _ x inner => do
    let home := (ctx.lookup (e.context.get i).1).getD []
    return .each home (← original a) (← inner.shape ((x,home)::ctx))

def extract (ctx : CaptureContexts.Context) (b : Components E) : Decode Formation := do
  let .call [] a t ← demand b.2 | throw "the conclusion must be a root step"
  return ⟨a,t,← locals E,← b.1.mapM (Obligation.shape ctx)⟩

theorem extract_preserves_premises (ctx : CaptureContexts.Context) (b : Components E) {f} (ok : extract ctx b = .ok f) :
    b.1.mapM (Obligation.shape ctx) = .ok f.premises := by
  unfold extract at ok
  cases h : demand b.2 with
  | error msg => rw [h] at ok; contradiction
  | ok x =>
    rw [h] at ok
    cases x with
    | call scope a t =>
      cases scope with
      | cons => contradiction
      | nil =>
        cases h' : locals E with
        | error msg => rw [h'] at ok; contradiction
        | ok locals =>
          rw [h'] at ok
          cases h'' : b.1.mapM (Obligation.shape ctx) with
          | error msg => rw [h''] at ok; contradiction
          | ok ds =>
            rw [h''] at ok
            obtain rfl := Except.ok.inj ok
            rfl
    | _ => contradiction

def collection (s : Ty H V) :
    Decode (Σ k : CollType, {a : Ty H V // s = Ty.collection k a}) :=
  match s with
  | ⟨.collection k a,h⟩ =>
    return ⟨k,⟨a,by simpa only [SortExpr.formed] using h⟩,rfl⟩
  | _ => throw "the quantified parameter is not a collection"

def obligation [DecidableEq V] (E : ParametricSource.Environment d V) :
    ParametricDecode.Hypothesis (Ty H V) → ParametricSource.Read H V (Obligation d V E)
  | .absent x t => do
    let name := match ParametricSource.position (·.1 == x) E.context with
      | some i => Sum.inl i
      | none => Sum.inr x
    return .freshness name (← ParametricSource.body E [] t)
  | .each c x p => do
    let some i := ParametricSource.position (·.1 == c) E.context
      | throw s!"unknown collection {c}"
    let ⟨k,a,eq⟩ ← collection (E.context.get i).2
    return .each i k a eq x (← obligation (bind E x a) p)
  | .call fact => return .claim [] (← ParametricSource.call E [] fact)
  | .proving c bs ends left right => do
    let scope := bs.map (fun x => (none,x))
    let l ← ParametricSource.body E scope left
    let r ← ParametricSource.body E scope right
    return .claim _ (← ParametricSource.observe E c l r ends)
  | .fresh .. | .assuming .. => throw "a local assumption needs a hypothetical judgment"

def reconstruct [DecidableEq V] (d : Declarations H) (s : ParametricDecode.Rule (Ty H V))
    (ts : List (Ty H V)) : Decode (Components (environment d s)) := do
  let E := environment d s
  let action : ParametricSource.Read H V (Components E) := do
    let ps ← s.hypotheses.mapM (obligation E)
    return (ps, ← ParametricSource.conclusion E s.goal)
  let (result,rest) ← action.run ⟨ts,s.tails⟩
  unless rest.isEmpty do throw "extra sort arguments"
  return result

/-- A supplied sort telescope is checked separately from term formation. -/
abbrev SortChoices (H : Sorts) := List (Ty H (Parameter []))

/-- A formal's declared arguments follow the ordering given in
the rule. The scope at the use lists the actual surrounding binders,
innermost first. These can be different lists even at the binding site. -/
structure SiteUse (r : RewriteRule) where
  occurrence : MetavariableOccurrence
  scope : List TypeExpr
  located : RuleBinding.occurrenceDepthAtSite? r occurrence.site occurrence.path = some scope.length

def locate (r : RewriteRule) :
    List MetavariableOccurrence → List (String × List TypeExpr) → Decode (List (SiteUse r))
  | [], [] => return []
  | v :: vs, (x,bs) :: rest => do
    unless v.name = x do throw s!"expected an occurrence of {v.name} instead of {x}"
    if h : RuleBinding.occurrenceDepthAtSite? r v.site v.path = some bs.length then
      return ⟨v,bs,h⟩ :: (← locate r vs rest)
    throw s!"incorrect local scope for {x}"
  | _, _ => throw s!"the formal occurrences of {r.name} do not align with the written rule"

theorem locate_exact {r : RewriteRule} {xs scopes uses} (ok : locate r xs scopes = .ok uses) :
    uses.map SiteUse.occurrence = xs ∧ uses.map (fun v => (v.occurrence.name,v.scope)) = scopes := by
  induction xs generalizing scopes uses with
  | nil =>
    cases scopes <;> cases ok
    exact ⟨rfl,rfl⟩
  | cons v vs ih =>
    cases scopes with
    | nil => contradiction
    | cons x rest =>
      obtain ⟨x,bs⟩ := x
      rw [locate] at ok
      split at ok
      · rename_i same
        split at ok
        · cases h : locate r vs rest with
          | error msg => rw [h] at ok; contradiction
          | ok tail =>
            rw [h] at ok
            obtain rfl := Except.ok.inj ok
            have both := ih h
            simp only [List.map_cons, both.1, both.2, same, and_self]
        · contradiction
      · contradiction

/-- The selected source remains available alongside the applied
formal, its declaration and its local telescope. -/
structure Occurrences (r : RewriteRule) where
  sites : List (SiteUse r)
  recorded : ∀ b, r.bindings = some b → ∀ o ∈ b.occurrences, o ∈ sites.map SiteUse.occurrence

def positions (r : RewriteRule) (prepared : DeclaredApplications.Prepared)
    (ok : DeclaredApplications.prepare r = .ok prepared)
    (problem : SortInference.Problem H (Parameter [])) (ts : SortChoices H) (names : List String) :
    Decode (Occurrences r) := do
  let scopes ← problem.occurrences.reverse.mapM fun (x,locals) => do
    let types ← locals.mapM fun t => do
      let some ty := Unification.close? (Unification.apply (SortInference.assignment ts) t)
        | throw s!"unresolved binder at {x}"
      original ty
    return (x,types)
  match h : r.bindings with
  | none =>
    if scopes.all (·.2.isEmpty) then
      return ⟨[],by intro b bound; rw [h] at bound; contradiction⟩
    let uses ← locate r (CaptureContexts.sites names r) scopes
    return ⟨uses,by intro b bound; rw [h] at bound; contradiction⟩
  | some _ =>
    let some principals := ContextualApplications.group prepared.uses scopes
      | throw s!"the application arguments of {r.name} do not align with their formal uses"
    match checked : locate r prepared.uses principals with
    | .error msg => throw msg
    | .ok uses =>
      return ⟨uses,fun _ bound _ member => by
        rw [(locate_exact checked).1]
        exact (DeclaredApplications.prepared_uses r bound ok).2 _ member⟩

def leftSite {r : RewriteRule} (sites : List (SiteUse r)) (x : String) : Option (SiteUse r) :=
  sites.find? (fun v => v.occurrence.site == .left && v.occurrence.name == x)

def captureTable {r : RewriteRule} (sites : List (SiteUse r)) : CaptureContexts.Context :=
  let left := sites.filterMap fun v =>
    if v.occurrence.site == .left then some (v.occurrence.name,v.scope) else none
  let explicit := r.bindings.toList.flatMap fun spec =>
    spec.dependencies.filter (fun p => ReferenceStep.hasPremiseUse spec p.1)
  (sites.map fun v => (v.occurrence,v.scope)).foldl (CaptureContexts.receive r) (left ++ explicit)

def implicitScope {r : RewriteRule} (sites : List (SiteUse r)) (x : String) : List TypeExpr :=
  ((captureTable sites).lookup x).getD []

/-- A left-hand capture lives at its binding occurrence. A formal with
an explicit premise substitution and no prior capture is stored in its
dependency telescope. An implicit input binds in the caller. -/
def capture {r : RewriteRule} (sites : List (SiteUse r)) (x : String) : List TypeExpr :=
  match leftSite sites x,r.bindings with
  | some v,_ => v.scope
  | none,some spec =>
    if ReferenceStep.hasPremiseUse spec x then (RuleBinding.dependencies? spec x).getD []
    else implicitScope sites x
  | none,none => implicitScope sites x

theorem capture_left {r : RewriteRule} {sites : List (SiteUse r)} {x v}
    (found : leftSite sites x = some v) : capture sites x = v.scope := by
  simp [capture,found]

theorem capture_premise {r : RewriteRule} {sites : List (SiteUse r)} {x spec bs}
    (unbound : leftSite sites x = none) (declared : r.bindings = some spec)
    (mentioned : ReferenceStep.hasPremiseUse spec x) (telescope : RuleBinding.dependencies? spec x = some bs) :
    capture sites x = bs := by
  simp [capture,unbound,declared,mentioned,telescope]

def captured {r : RewriteRule} (uses : Occurrences r) (f : Formation) : Formation :=
  if r.bindings.isNone && uses.sites.isEmpty then f
  else {f with locals := f.locals.map (fun (x,_,a) => (x,capture uses.sites x,a))}

theorem captured_premises {r : RewriteRule} (uses : Occurrences r) (f : Formation) :
    (captured uses f).premises = f.premises := by
  unfold captured
  split <;> rfl

/-- The issued evidence contains the intrinsic terms, the explicit sort
assignment and its ordinary signature. -/
structure Code (d : Declarations H) where
  source : RewriteRule
  scopedUses : Occurrences source
  schema : ParametricDecode.Rule (Ty H (Parameter []))
  arguments : SortChoices H
  intrinsic : Components (environment d schema)
  formation : Formation

/-- A site can supply a sort for an unannotated variable and select a
different constructor at every bare collection occurrence. Neither
changes the statement stored at the source index. -/
structure Annotations (l : LanguageDef.Source) where
  extra : TypedSourceContexts.Context := []
  collections : List (CollectionViews.Choice l) := []

def written (r : RewriteRule) :
    Decode {p // DeclaredApplications.prepare r = .ok p} :=
  if ContextualApplications.validOperands r then
    match DeclaredApplications.prepare r with
    | .error msg => .error msg
    | .ok p => .ok ⟨p,rfl⟩
  else .error s!"a nested application in {r.name} has the wrong telescope or result"

theorem written_operands {r : RewriteRule} {p} (accepted : written r = .ok p) :
    ContextualApplications.validOperands r := by
  unfold written at accepted
  split at accepted
  · assumption
  · contradiction

def specialize (l : LanguageDef.Source) (r : RewriteRule) (a : Annotations l)
    (raw : DeclaredApplications.Prepared) : Decode DeclaredApplications.Prepared := do
  let bound := CoreReduction.bindNamesRule r
  let schema := Mettapedia.GSLT.LanguageDef.SchemaSortInference.Schema.ofRule bound
  unless TypedSourceContexts.accepts l schema a.extra do
    throw s!"invalid assignments of variable sorts for {r.name}"
  let applied ← CollectionViews.apply (l := l) raw a.collections
  return {applied with rule := {applied.rule with typeContext := applied.rule.typeContext ++ a.extra}}

def issue (l : LanguageDef.Source) (d : Declarations H) (r : RewriteRule) (a : Annotations l)
    (ts : SortChoices H) : Decode {result : Code d // result.source = r} := do
  let prepared ← written r
  let s ← ParametricImports.preparedRule H (← specialize l r a prepared.val)
  let p ← SortInference.constraints d s
  unless SortEvidence.accepts p ts do throw "inconsistent sort arguments"
  let uses ← positions r prepared.val prepared.property p ts (s.context.map Prod.fst)
  let hs ← CaptureContexts.hypotheses H (ReferenceStep.Inputs.schematic.start r)
    (captureTable uses.sites) r.premises s.hypotheses
  let s := {s with hypotheses := hs}
  let b ← reconstruct d s ts
  let f ← extract (captureTable uses.sites) b
  return ⟨⟨r,uses,s,ts,b,captured uses f⟩,rfl⟩

namespace Reading

variable (R : Reading l)

abbrev code := Code R.source.signature

/-- Validate supplied choices without calling the schema sort proposer. -/
def checkAs (i : Fin l.rewrites.length) (a : Annotations l)
    (ts : SortChoices (heads R.source.families)) : Decode R.code :=
  (issue l R.source.signature (l.rewrites.get i) a ts).map Subtype.val

def check (i : Fin l.rewrites.length) (ts : SortChoices (heads R.source.families)) :
    Decode R.code := do
  let p ← written (l.rewrites.get i)
  R.checkAs i {collections := (CollectionViews.fields p.val).map fun _ => none} ts

structure Selection where
  position : Fin l.rewrites.length
  annotations : Annotations l
  supplied : SortChoices (heads R.source.families)
  result : R.code
  checked : R.checkAs position annotations supplied = .ok result

theorem Selection.source_eq (s : R.Selection) : s.result.source = l.rewrites.get s.position := by
  have eq := s.checked
  unfold checkAs at eq
  cases h : issue l R.source.signature (l.rewrites.get s.position) s.annotations s.supplied with
  | error msg => rw [h] at eq; contradiction
  | ok r =>
    rw [h] at eq
    have same : r.val = s.result := Except.ok.inj eq
    exact same ▸ r.property

/-- Even a direct submission of a prepared declaration checks the
telescope at every nested use in an operand. -/
theorem Selection.operands (s : R.Selection) : ContextualApplications.validOperands s.result.source := by
  rw [Selection.source_eq]
  have ok := s.checked
  unfold checkAs issue at ok
  cases h : written (l.rewrites.get s.position) with
  | error msg => rw [h] at ok; contradiction
  | ok p => exact written_operands h

/-- Each accepted substitution is retained. A rule need not have a
uniquely determined formation. -/
def sites : Sites l where
  Site := Selection R
  index := Selection.position
  formation s := s.result.formation

/-- Try the existing syntax-directed inference only for declarations
which omitted a variable sort. Its answer is still checked by checkAs. -/
def extras (r : RewriteRule) : Decode TypedSourceContexts.Context := do
  let bound := CoreReduction.bindNamesRule r
  let schema := Mettapedia.GSLT.LanguageDef.SchemaSortInference.Schema.ofRule bound
  if (TypedSourceContexts.missing schema).isEmpty then return []
  let context ← (Mettapedia.GSLT.LanguageDef.SchemaSortInference.inferRuleTypeContext
    l R.relations bound).mapError reprStr
  return context.drop r.typeContext.length

def tryAt (i : Fin l.rewrites.length) (a : Annotations l) :
    Decode {s : R.Selection // s.position = i} := do
  let r := l.rewrites.get i
  let prepared ← written r
  let schema ← ParametricImports.preparedRule (heads R.source.families)
    (← specialize l r a prepared.val)
  let ts ← ParametricSource.choices (← SortInference.constraints R.source.signature schema)
  match h : R.checkAs i a ts with
  | .ok code => return ⟨⟨i,a,ts,code,h⟩,rfl⟩
  | .error msg => throw msg

def propose (i : Fin l.rewrites.length) : Decode {s : R.Selection // s.position = i} := do
  let r := l.rewrites.get i
  let extra ← R.extras r
  let p ← written r
  let ks := CollectionViews.fields p.val
  if ks.isEmpty then return ← R.tryAt i {extra}
  let some site := CollectionViews.first (l := l) (ks.map (CollectionViews.candidates l))
      (fun cs => (R.tryAt i ⟨extra,cs⟩).toOption)
    | throw s!"no determined collection reading for {r.name}"
  return site

def atRule (i : Fin l.rewrites.length) : Decode R.code :=
  (R.propose i).map (fun x => x.val.result)

def covers : Bool :=
  (List.finRange l.rewrites.length).all (fun i => (R.atRule i).toOption.isSome)

theorem covered (ok : R.covers) : Function.Surjective R.sites.index := by
  intro i
  have found : (R.atRule i).toOption.isSome := List.all_eq_true.mp ok i (List.mem_finRange _)
  unfold atRule at found
  cases h : R.propose i with
  | error msg => rw [h] at found; contradiction
  | ok s => exact ⟨s.val,s.property⟩

end Reading

end Mettapedia.GSLT.Compilation.Correctness.TypedOccurrenceReader
