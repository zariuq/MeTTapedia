module

public import Mettapedia.GSLT.Compilation.Correctness.AuthoredFormationSites
public import Mettapedia.GSLT.Compilation.Correctness.SortEvidence
public import Mettapedia.GSLT.Compilation.Correctness.ModuleDeclarations
public import Mettapedia.GSLT.LanguageDef.ModuleSource.ParametricEquality

/-!
# Contextual choices at a parametric declaration

The field view is local to each constructor. Sort families and rules
outside that view stay in the assembled signature. An ordinary spelling
of a rewrite is usable only if the parametric importer recovers its
whole body, including hypothesis kinds and scopes.

The first sort problem discovers the omitted context. The checked
ordinary formation then supplies the actual dependency telescopes
and the argument list of every occurrence. The parametric rule for
the resulting applications keeps the original sort parameters.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.ParametricVisits

open Mettapedia.OSLF.MeTTaIL Syntax
open Mettapedia.GSLT.LanguageDef.Parametric
open Mettapedia.GSLT.LanguageDef.ModuleSource
open ParametricDecode (Declarations Rule Hypothesis heads)
open CollectionViews (Choice)
open TypedOccurrenceReader (written specialize issue SortChoices)
open FormationChoices (schema)
open TypedSourceContexts (missing)
open LbnfDecode (Decode)

variable {H : Sorts} {V : Type}

def parameter (p : LanguageDef.Parametric.Field (Ty H V)) : Option TermParam := do
  let body ← p.body.expr.toTypeExpr?
  match p.binders with
  | [] => return .simple p.name body
  | [(x,a)] => return .abstractionNamed x p.name (.arrow (← a.expr.toTypeExpr?) body)
  | _ => none

def operation (s : Scheme H Constructor) : Option GrammarRule := do
  let .base result ← s.body.result.expr.toTypeExpr? | none
  let params ← s.body.fields.mapM parameter
  return {label := s.body.label,category := result,params,syntaxPattern := s.body.syntaxPattern}

variable (fs : List ParametricDecode.Family) (d : Declarations (heads fs))

def operations := d.constructors.filterMap operation

/-- All operations with an ordinary field profile remain available to
explicit applications. The declaration scope of a particular rule
determines which of them can also be used as literal notation. -/
def literals : LanguageDef.Source :=
  LanguageDef.Source.ofRows "" (fs.map (·.head)) (operations fs d) [] []

def language := BareCollectionSpelling.wrappedGrammar (literals fs d)

theorem origin (i : Fin (literals fs d).terms.length) {k : CollType}
    (used : some i ∈ CollectionViews.candidates (literals fs d) k) :
    ∃ s ∈ d.constructors, ∃ r, operation s = some r ∧
      (literals fs d).terms[i] = r ∧ r.label = s.body.label ∧
      collectionParameterKind r = some k := by
  let g := (literals fs d).terms[i]
  have present : g ∈ operations fs d := List.get_mem _ i
  obtain ⟨s,mapped,read⟩ := List.mem_filterMap.mp present
  have shape : CollectionViews.kind g = some k := (CollectionViews.candidates_iff ..).mp used
  refine ⟨s,mapped,g,read,rfl,?_⟩
  unfold operation at read
  obtain ⟨t,_,next⟩ := Option.bind_eq_some_iff.mp read
  cases t <;> try contradiction
  obtain ⟨params,_,success⟩ := Option.bind_eq_some_iff.mp next
  have eq := Option.some.inj success
  rw [← eq] at shape ⊢
  exact ⟨rfl,shape⟩

def premise : Hypothesis (Ty H V) → Option Premise
  | .call c => some (.relationQuery c.head c.args)
  | .absent x t => some (.freshness ⟨x,t⟩)
  | .each c x p => return .forAll c x (← premise p)
  | .proving (.holds .step) [] none s t => some (.congruence s t)
  | .proving (.holds .step) bs (some (a,_)) s t => do
    return .scopedStep ⟨← bs.mapM (·.expr.toTypeExpr?),← a.expr.toTypeExpr?,s,t⟩
  | _ => none

def extend (r : Rule (Ty H (Parameter []))) : Rule (Ty H V) :=
  ParametricImports.moveRule (Ty.subst fun x => False.elim (List.not_mem_nil x.property)) r

def restore (s : Scheme H Rule) : Option RewriteRule := do
  let .rewriting l r := s.body.goal | none
  let ctx ← s.body.context.mapM fun a => do return (a.1,← a.2.expr.toTypeExpr?)
  let ps ← s.body.hypotheses.mapM premise
  let row : RewriteRule := ⟨s.body.label,ctx,ps,l,r,s.body.bindings⟩
  let raw ← (DeclaredApplications.prepare row).toOption
  let source ← (ParametricImports.preparedRule H raw).toOption
  guard (extend source = s.body)
  return row

theorem round_trip {s : Scheme H Rule} {r : RewriteRule} (ok : restore s = some r) :
    r.name = s.body.label ∧ s.body.goal = .rewriting r.left r.right ∧
    s.body.hypotheses.mapM premise = some r.premises ∧
    ∃ raw original, DeclaredApplications.prepare r = .ok raw ∧
      ParametricImports.preparedRule H raw = .ok original ∧ extend original = s.body := by
  unfold restore at ok
  split at ok
  · rename_i l r' goal
    simp only [bind,Option.bind_eq_some_iff,ModuleGrammar.option_iff] at ok
    obtain ⟨fields,ctx,ps,pre,raw,prepared,body,parsed,h,check,done⟩ := ok
    cases done
    refine ⟨rfl,goal,pre,raw,body,prepared,parsed,?_⟩
    by_contra no
    simp [guard,no] at check
  · contradiction

/-- A path is never submitted to the ordinary step-premise reader. -/
theorem path_fixed {s : Scheme H Rule} {bs ends x y}
    (called : .proving .path bs ends x y ∈ s.body.hypotheses) : restore s = none := by
  cases h : restore s with
  | none => rfl
  | some r =>
    have pairs := List.mapM_eq_some_iff_forall₂.mp (round_trip h).2.2.1
    obtain ⟨i,atSite⟩ := List.mem_iff_get.mp called
    have eq := List.forall₂_iff_get.mp pairs
    have atPos := eq.2 i.val i.isLt (i.isLt.trans_eq eq.1)
    rw [atSite] at atPos
    contradiction

abbrev FixedSort := Ty (heads fs) (Parameter [])

abbrev Raw := Rule (FixedSort fs)

def prepared (r : RewriteRule) (ctx : TypedSourceContexts.Context) : Decode (Raw fs) := do
  let p ← written r
  let a := ResolvedCollections.structural (language fs d) p.val ctx
  ParametricImports.preparedRule (heads fs) (← specialize (language fs d) r a p.val)

def problem (r : RewriteRule) (ctx : TypedSourceContexts.Context) := do
  SortInference.constraints d (← prepared fs d r ctx)

def hints (r : RewriteRule) (names : List String) (n : Nat) : List TypedSourceContexts.Context :=
  match written r with
  | .error _ => []
  | .ok p =>
    match ParametricImports.preparedRule (heads fs) p.val with
    | .error _ => []
    | .ok s =>
      match SortInference.collectWith d s names with
      | .error _ => []
      | .ok q =>
        (SortEnumeration.project (SortEnumeration.sorts fs [] n) q.constraints
          (Unification.solve q.constraints) (List.range names.length)).filterMap fun ts =>
            (ts.mapM fun (t : FixedSort fs) => t.expr.toTypeExpr?).map (names.zip ·)

open scoped PatternEnumeration

def contexts (r : RewriteRule) (n : Nat) :=
  let names := missing (schema r)
  if names.isEmpty then [[]] else
    (hints fs d r names n ++
      (PatternEnumeration.initial (List TypeExpr) n).map (names.zip ·)).eraseDups

theorem contexts_eventually {r : RewriteRule} {ctx : TypedSourceContexts.Context}
    (valid : TypedSourceContexts.accepts (language fs d) (schema r) ctx) :
    ∃ k, ∀ n ≥ k, ctx ∈ contexts fs d r n := by
  obtain ⟨⟨_,order⟩,_⟩ := (TypedSourceContexts.accepts_iff ..).mp valid
  refine ⟨Encodable.encode (ctx.map Prod.snd),fun n le => ?_⟩
  unfold contexts
  dsimp only
  split
  · rename_i h
    simpa using List.map_eq_nil_iff.mp (order.trans (List.isEmpty_iff.mp h))
  · rw [List.mem_eraseDups]
    refine List.mem_append_right _ (List.mem_map.mpr ⟨_,PatternEnumeration.covered _ le,?_⟩)
    rw [← order]
    generalize ctx = ys
    induction ys with
    | nil => rfl
    | cons p xs ih => simp [ih]

/-- Supply actual arguments at inherited scopes, including both
operands of an in-place request. Every name and argument comes from
the typed occurrence reader and its lexical binder analysis. -/
def explicit (r : RewriteRule) (extra : TypedSourceContexts.Context)
    (formation : TypedOccurrences.Formation) (spec : RuleBindingSpec) : RewriteRule :=
  let binders :=
    if spec.dependencies.all (·.2.isEmpty) then AuthoredFormation.binding r spec else some spec
  let ps := ResolvedCollections.expand r binders formation.premises
  {r with typeContext := r.typeContext ++ extra, premises := ps, bindings := binders}

def publish (c : TypedOccurrenceReader.Code d) (extra : TypedSourceContexts.Context) :
    Decode (Raw fs) := do
  let spec ← BinderArguments.infer c.source.bindings .rewrite c.scopedUses
  unless c.source.premises.length = c.formation.premises.length do
    throw s!"incompatible premise count in {c.source.name}"
  let out ← written (explicit c.source extra c.formation spec)
  ParametricImports.preparedRule (heads fs) out.val

/-- Only inherited binders can require additional scoped annotations.
The requested endpoints at the original premise positions are unchanged. -/
theorem published {c : TypedOccurrenceReader.Code d} {extra out}
    (ok : publish fs d c extra = .ok out) :
    ∃ spec p, BinderArguments.infer c.source.bindings .rewrite c.scopedUses = .ok spec ∧
      let row := explicit c.source extra c.formation spec
      row.premises.map ReferenceStep.stepEndpoints = c.source.premises.map ReferenceStep.stepEndpoints ∧
      (∀ name Γ, (name,Γ) ∈ spec.dependencies → Γ ≠ [] → row.bindings = some spec) ∧
      written row = .ok p ∧ ParametricImports.preparedRule (heads fs) p.val = .ok out := by
  simp only [publish,bind,Except.bind] at ok
  split at ok
  · contradiction
  · rename_i spec legal
    split at ok
    · rename_i length
      split at ok
      · contradiction
      · rename_i p ready
        refine ⟨spec,p,legal,ResolvedCollections.expand_endpoints _ _ _ length.symm,?_,ready,ok⟩
        intro name Γ mem used
        have needed : ¬spec.dependencies.all (·.2.isEmpty) = true :=
          fun all => used (List.isEmpty_iff.mp (List.all_eq_true.mp all _ mem))
        simp [explicit,needed]
    · contradiction

structure Offer where
  collections : List (Choice (literals fs d))
  extra : TypedSourceContexts.Context
  sorts : SortChoices (heads fs)

def resolve (r : RewriteRule) (cs : List (Choice (literals fs d))) :=
  ResolvedCollections.resolve (literals fs d) (language fs d) r cs

def check (s : Scheme (heads fs) Rule) (o : Offer fs d) : Option (Raw fs) := do
  let source ← restore s
  let r ← (resolve fs d source o.collections).toOption
  let p ← (written r).toOption
  let a := ResolvedCollections.structural (language fs d) p.val o.extra
  let c ← (issue (language fs d) d r a o.sorts).toOption
  let out ← (publish fs d c.val o.extra).toOption
  guard (out.label = s.body.label)
  return out

def instances (source : RewriteRule) (n : Nat) (cs : List (Choice (literals fs d))) :
    List (Offer fs d) :=
  match resolve fs d source cs with
  | .error _ => []
  | .ok r =>
    (contexts fs d r n).flatMap fun ctx =>
      match problem fs d r ctx with
      | .error _ => []
      | .ok q =>
        (SortEnumeration.choices q (SortEnumeration.sorts fs [] n)).map fun ts => ⟨cs,ctx,ts⟩

private theorem fixed {source n cs o} (h : o ∈ instances fs d source n cs) :
    o.collections = cs := by
  unfold instances at h
  split at h
  · contradiction
  · obtain ⟨ctx,_,h⟩ := List.mem_flatMap.mp h
    split at h
    · contradiction
    · obtain ⟨ts,_,rfl⟩ := List.mem_map.mp h
      rfl

def offersAt (scope : Option (List String)) (s : Scheme (heads fs) Rule) (n : Nat) :
    List (Offer fs d) :=
  match restore s with
  | none => []
  | some source =>
    (CollectionViews.choicesAt (literals fs d) scope (ResolvedCollections.body source)).flatMap
      (instances fs d source n)

def offers := offersAt fs d none

def Offer.visible (o : Offer fs d) (scope : Option (List String)) :=
  o.collections.all (CollectionViews.visible (literals fs d) scope)

private theorem unrestricted (cs : List (Choice (literals fs d))) :
    cs.all (CollectionViews.visible (literals fs d) none) := by
  apply List.all_eq_true.mpr
  intro c _
  cases c <;> rfl

theorem offersAt_iff (scope : Option (List String)) (s : Scheme (heads fs) Rule)
    (n : Nat) (o : Offer fs d) :
    o ∈ offersAt fs d scope s n ↔ o ∈ offers fs d s n ∧ o.visible fs d scope := by
  unfold offers offersAt
  split
  · simp
  · simp only [List.mem_flatMap,CollectionViews.mem_choicesAt,unrestricted, and_true,Offer.visible]
    constructor
    · rintro ⟨cs,⟨used,seen⟩,h⟩
      exact ⟨⟨cs,used,h⟩,by rwa [fixed fs d h]⟩
    · rintro ⟨⟨cs,used,h⟩,seen⟩
      exact ⟨cs,⟨used,by rwa [← fixed fs d h]⟩,h⟩

#print axioms offersAt_iff
#print axioms published
#print axioms origin
#print axioms round_trip
#print axioms path_fixed

/-- Evidence carried by one proposed rewrite, prior to rechecking
the materialized applications in the linked signature. -/
structure Checked (s : Scheme (heads fs) Rule) (o : Offer fs d) (out : Raw fs) : Prop where
  label : out.label = s.body.label
  origin : ∃ source r p c, restore s = some source ∧
    resolve fs d source o.collections = .ok r ∧ written r = .ok p ∧
    issue (language fs d) d r (ResolvedCollections.structural (language fs d) p.val o.extra)
      o.sorts = .ok c ∧ publish fs d c.val o.extra = .ok out

theorem check_iff (s : Scheme (heads fs) Rule) (o : Offer fs d) (out : Raw fs) :
    check fs d s o = some out ↔ Checked fs d s o out := by
  simp only [check,bind,Option.bind_eq_some_iff,ModuleGrammar.option_iff]
  constructor
  · rintro ⟨source,read,r,resolved,p,raw,c,code,t,published,_,yes,done⟩
    cases done
    refine ⟨?_,source,r,p,c,read,resolved,raw,code,published⟩
    by_contra changed
    simp [guard,changed] at yes
  · rintro ⟨label,source,r,p,c,read,resolved,raw,code,published⟩
    exact ⟨source,read,r,resolved,p,raw,c,code,_,published,(),by simp [guard,label],rfl⟩

private theorem solved {r : RewriteRule} {p extra ts c}
    (raw : written r = .ok p)
    (code : issue (language fs d) d r (ResolvedCollections.structural (language fs d) p.val extra)
      ts = .ok c) :
    TypedSourceContexts.accepts (language fs d) (schema r) extra ∧
      ∃ q, problem fs d r extra = .ok q ∧ FamilyFormation.Solved q ts := by
  unfold issue at code
  simp only [raw,bind,Except.bind] at code
  split at code
  · contradiction
  · rename_i chosen h
    split at code
    · contradiction
    · rename_i parsed h'
      split at code
      · contradiction
      · rename_i q typed
        refine ⟨(FormationChoices.specialized h).1,q,?_,(FamilyFormation.solved_iff ..).mpr ?_⟩
        · simp only [problem,prepared,raw,h,h',typed,bind,Except.bind]
        · split at code
          · assumption
          · contradiction

theorem offered {s : Scheme (heads fs) Rule} {o : Offer fs d} {out : Raw fs}
    (accepted : check fs d s o = some out) :
    ∃ k, ∀ n ≥ k, o ∈ offers fs d s n := by
  obtain ⟨source,r,p,c,read,resolved,raw,code,_⟩ := ((check_iff ..).mp accepted).origin
  have candidate := (ResolvedCollections.resolved resolved).placed.offered
  obtain ⟨valid,q,typed,sat⟩ := solved fs d raw code
  obtain ⟨j,types⟩ := contexts_eventually fs d valid
  obtain ⟨k,seen⟩ := SortEnumeration.choices_eventually fs [] sat
  refine ⟨max j k,fun n le => ?_⟩
  simp only [offers,offersAt,read]
  refine List.mem_flatMap.mpr ⟨_,CollectionViews.mem_choicesAt.mpr ⟨candidate,unrestricted fs d _⟩,?_⟩
  simp only [instances,resolved]
  refine List.mem_flatMap.mpr ⟨_,types n ((Nat.le_max_left ..).trans le),?_⟩
  simp only [typed]
  exact List.mem_map.mpr ⟨_,seen n ((Nat.le_max_right ..).trans le),rfl⟩

/-- Each named collection choice can be traced through the field
view to a constructor in the original parametric signature. -/
theorem Checked.constructor {s : Scheme (heads fs) Rule} {o : Offer fs d} {out : Raw fs}
    (ok : Checked fs d s o out) {i : Fin (literals fs d).terms.length}
    (used : some i ∈ o.collections) :
    ∃ src r u k, restore s = some src ∧ u ∈ d.constructors ∧ operation u = some r ∧
      k ∈ CollectionViews.kinds (ResolvedCollections.body src) ∧
      (literals fs d).terms[i].label = u.body.label ∧
      collectionParameterKind r = some k ∧ (literals fs d).terms[i] = r := by
  obtain ⟨src,row,_,_,found,read,_⟩ := ok.origin
  have actual := (ResolvedCollections.resolved read).placed.offered
  have matchesAt := List.forall₂_iff_get.mp (List.mem_sections.mp actual)
  obtain ⟨j,atSite⟩ := List.mem_iff_get.mp used
  have h := j.isLt.trans_eq matchesAt.1
  have seen := matchesAt.2 j.val j.isLt h
  obtain ⟨k,occurs,atKind⟩ := List.mem_map.mp (List.get_mem _ ⟨j.val,h⟩)
  rw [atSite,← atKind] at seen
  obtain ⟨u,mem,r,linked,eq,name,kind⟩ := ParametricVisits.origin fs d i seen
  exact ⟨src,r,u,k,found,mem,linked,occurs,congrArg GrammarRule.label eq |>.trans name,kind,eq⟩

#print axioms Checked.constructor
#print axioms check_iff
#print axioms offered

end Mettapedia.GSLT.Compilation.Correctness.ParametricVisits
