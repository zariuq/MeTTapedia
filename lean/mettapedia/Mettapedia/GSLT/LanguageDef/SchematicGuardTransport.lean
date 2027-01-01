module

public import Mettapedia.GSLT.LanguageDef.SchematicRequestTransport

/-!
# Guards carried by a structural language map

The built-in equality is positive. Its tuples survive any constructor
identification that preserves the equality symbol. A language-provided
relation must carry its own answers along the map. This condition matters
for relations that test inequality or the absence of an entry.

A freshness condition about a free name or a surrounding binder needs
neither constructor injectivity nor an extra assumption about the answer.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.LanguageDef.SchematicTransport

open Mettapedia.OSLF.MeTTaIL
open Syntax Match ReferenceStep Engine
open StructuralRenamingSemantics (mapBindings)
open SymbolMapSimulation (lookup_mapBindings mergeBindings_mapBindings_of_some)

structure Providers (s : LanguageDefSymbolMap) (env other : RelationEnv) : Prop where
  equality : s.relation "eq" = "eq"
  facts : ∀ name args tuple, tuple ∈ env.tuples name args →
    tuple.map (mapPattern s) ∈ other.tuples (s.relation name) (args.map (mapPattern s))

def Maps (s : LanguageDefSymbolMap) (T U : Setoid Pattern) :=
  ∀ ⦃x y⦄, T.r x y → U.r (mapPattern s x) (mapPattern s y)

variable {s : LanguageDefSymbolMap} {f g : Frame} {env other : RelationEnv}
  {l l' : LanguageDef.Source} {T U : Setoid Pattern}

theorem Providers.ident (env) : Providers LanguageDefSymbolMap.id env env where
  equality := rfl
  facts name args p h := by
    have same : mapPattern LanguageDefSymbolMap.id = id := funext mapPattern_id
    simpa only [same,List.map_id] using! h

theorem Providers.empty (fix : s.relation "eq" = "eq") :
    Providers s RelationEnv.empty RelationEnv.empty :=
  ⟨fix,fun _ _ _ mem => by cases mem⟩

theorem Providers.comp {s' : LanguageDefSymbolMap} {third}
    (h : Providers s env other) (k : Providers s' other third) :
    Providers (s.comp s') env third where
  equality := by simp [LanguageDefSymbolMap.comp,h.equality,k.equality]
  facts name args p m := by
    have ok := k.facts _ _ _ (h.facts name args p m)
    simpa only [List.map_map,Function.comp_def,← mapPattern_comp] using! ok

theorem Providers.builtin (h : Providers s env other) {name args p}
    (hit : p ∈ builtinRelationTuples l name args) :
    p.map (mapPattern s) ∈ builtinRelationTuples l' (s.relation name) (args.map (mapPattern s)) := by
  unfold builtinRelationTuples at hit
  split at hit
  · simp only [List.mem_cons,List.not_mem_nil,or_false] at hit
    rcases hit with rfl | rfl <;> simp [h.equality,builtinRelationTuples]
  · cases hit

theorem Maps.fields (m : Maps s T U) {xs ys} (h : List.Forall₂ T.r xs ys) :
    List.Forall₂ U.r (xs.map (mapPattern s)) (ys.map (mapPattern s)) := by
  induction h with
  | nil => exact .nil
  | cons r _ ih => exact .cons (m r) ih

theorem free (s : LanguageDefSymbolMap) (p : Pattern) :
    Substitution.freeVars (mapPattern s p) = Substitution.freeVars p := by
  induction p using Pattern.inductionOn <;>
    simp_all only [mapPattern,Substitution.freeVars,mapPatternList_eq_map,List.flatMap_map]
  all_goals exact List.flatMap_congr (by assumption)

theorem independent (s : LanguageDefSymbolMap) {x y}
    (h : Guard.independent x y = true) :
    Guard.independent (mapPattern s x) (mapPattern s y) = true := by
  cases y with
  | fvar => simpa [mapPattern,Guard.independent,Substitution.checkFreshness,
      Substitution.isFresh,free] using h
  | bvar i =>
    obtain ⟨t,eq⟩ := (Guard.independent_iff _ _).mp h
    exact (Guard.independent_iff _ _).mpr ⟨_,(mapPattern_liftBVars s i 1 t).symm.trans
      (congrArg (mapPattern s) eq)⟩
  | _ => cases h

theorem Frames.name (m : Frames s f g) (bs x) :
    Supports (mapPattern s) (Guard.nameAt (some f) bs x)
      (Guard.nameAt (some g) (mapBindings s bs) x) := by
  simp only [Guard.nameAt,lookup_mapBindings,m.depth,m.sites _]
  cases bs.lookup x with
  | none => exact Supports.pure rfl
  | some => exact fun _ => move s

section Support

open Guard.Support CaptureBindingSpec

private def place (o : SpineOccurrence) : Place :=
  (o.occurrence.name,o.occurrence.path,o.depth)

mutual
private theorem places (s : LanguageDefSymbolMap) (site : RulePatternSite) (addr : List Nat) (d : Nat) :
    ∀ p : Pattern, (spineOccurrences (fun _ => 0) site addr d (mapPattern s p)).map place =
      (spineOccurrences (fun _ => 0) site addr d p).map place
  | .bvar _ | .fvar _ => by simp only [mapPattern,spineOccurrences]
  | .apply op args => by rw [mapPattern,spineOccurrences,spineOccurrences,placesList]
  | .lambda _ t | .multiLambda _ _ t => by
    simp only [mapPattern,spineOccurrences]
    exact places s site _ _ t
  | .subst a b => by
    simp only [mapPattern,spineOccurrences,List.map_append,places s site _ _ a,places s site _ _ b]
  | .collection k xs rest => by
    simp only [mapPattern,spineOccurrences,List.map_append,placesList s site addr d 0 xs]
    simp only [mapPatternList_eq_map,List.length_map,List.map_map,Function.comp_def,place]
termination_by structural p => p

private theorem placesList (s : LanguageDefSymbolMap) (site : RulePatternSite)
    (addr : List Nat) (d i : Nat) :
    ∀ ps : List Pattern,
      (spineOccurrencesList (fun _ => 0) site addr d i (mapPatternList s ps)).map place =
      (spineOccurrencesList (fun _ => 0) site addr d i ps).map place
  | [] => by simp only [mapPatternList,spineOccurrencesList]
  | p :: ps => by
    simp only [mapPatternList,spineOccurrencesList,List.map_append,
      places s site _ _ p,placesList s site _ _ (i+1) ps]
termination_by structural ps => ps
end

private theorem supplied_map (s : LanguageDefSymbolMap) (spec : RuleBindingSpec) (site x path) :
    supplied (mapRuleBindingSpec s spec) site x path = supplied spec site x path := by
  simp [supplied,mapRuleBindingSpec,mapMetavariableOccurrence,List.any_map,Function.comp_def]

private theorem slots_map (s : LanguageDefSymbolMap) (a b : RewriteRule) (spec : RuleBindingSpec)
    (i k : Nat) (xs : List String) (start : BindingPlace) (vars : List String) :
    layout ⟨b,mapRuleBindingSpec s spec,i,k,xs,start⟩ vars =
    layout ⟨a,spec,i,k,xs,start⟩ vars := by
  simp only [layout,mapRuleBindingSpec,List.filterMap_map,Function.comp_def,List.length_map]

private theorem params_map (s : LanguageDefSymbolMap) (slots : Layout) (x : String) (d : Nat) :
    (arguments slots x d).map (mapPattern s) = arguments slots x d := by
  simp only [arguments,List.map_map]
  apply List.map_congr_left
  intro i _
  simp only [Function.comp_def,mapPattern]

private theorem extend_map (s : LanguageDefSymbolMap) (a b : RewriteRule) (spec : RuleBindingSpec)
    (i k : Nat) (xs : List String) (start : BindingPlace) (slots : Layout) (ps : List Place) (extension : Nat) :
    (extend ⟨b,mapRuleBindingSpec s spec,i,k,xs,start⟩ slots ps extension).spec =
      mapRuleBindingSpec s (extend ⟨a,spec,i,k,xs,start⟩ slots ps extension).spec := by
  simp only [extend,supplied_map]
  simp only [mapRuleBindingSpec,List.map_append,List.map_map]
  congr 2
  · apply List.map_congr_left
    intro o _
    simp only [Function.comp_def,mapMetavariableOccurrence,List.map_map]
    split <;> simp only [Function.comp_def,List.map_map,mapPattern_liftBVars]
  · rw [List.map_filterMap]
    apply List.filterMap_congr
    rintro ⟨x,path,d⟩ _
    split <;> simp [mapMetavariableOccurrence,params_map]

theorem Frames.prepare (m : Frames s f g) (p : Pattern) :
    (prepare g (mapPattern s p)).1 = (prepare f p).1 ∧
    Frames s (prepare f p).2 (prepare g (mapPattern s p)).2 := by
  obtain ⟨t,a,d⟩ := f
  obtain ⟨u,b,e⟩ := g
  obtain ⟨alike,addr,depth⟩ := m
  change Addresses s a b at addr
  change e = d at depth
  subst e
  have same (vars : List String) : capture u vars = capture t vars :=
    capture_congr alike (fun _ => Iff.rfl)
  cases addr with
  | none =>
    simp only [Guard.Support.prepare,names,same]
    exact ⟨trivial,alike,.none,rfl⟩
  | @some a b image spec i k xs start =>
    have pos : positions (.premise i k 0) (mapPattern s p) = positions (.premise i k 0) p :=
      places s _ _ _ p
    simp only [Guard.Support.prepare,names,pos,same,slots_map s a b]
    constructor
    · trivial
    refine ⟨alike,?_,rfl⟩
    change Addresses s (some (extend _ _ _ _)) (some (extend _ _ _ _))
    let l := layout ⟨a,spec,i,k,xs,start⟩ p.freeFvarNames
    let ps := positions (.premise i k 0) p
    let ext := total l + (capture t (p.freeFvarNames.filter fun x => (l.lookup x).isNone) - d)
    change Addresses s (some ⟨a,(extend ⟨a,spec,i,k,xs,start⟩ l ps ext).spec,i,k,xs,start⟩)
      (some ⟨b,(extend ⟨b,mapRuleBindingSpec s spec,i,k,xs,start⟩ l ps ext).spec,i,k,xs,start⟩)
    rw [extend_map s a b]
    exact .some image _ _ _ _ _

theorem Frames.subject (m : Frames s f g) (role : Reserved s) (bs) (p : Pattern) :
    Supports (mapPattern s) (Guard.subject (some f) bs p)
      (Guard.subject (some g) (mapBindings s bs) (mapPattern s p)) := by
  have h := m.prepare p
  simp only [Guard.subject]
  generalize Guard.Support.prepare f p = left at *
  generalize Guard.Support.prepare g (mapPattern s p) = right at *
  obtain ⟨i,F⟩ := left
  obtain ⟨k,G⟩ := right
  obtain ⟨eq,a⟩ := h
  change k = i at eq
  subst k
  change Frames s F G at a
  cases i with
  | zero =>
    simp only [Guard.Support.read,a.depth]
    exact a.instantiate role ..
  | succ k =>
    simp only [Guard.Support.read,a.depth,← mapPattern_liftBVars]
    exact (a.instantiate role 0 bs [] _ _).map fun _ => by simp only [mapPattern]

end Support

theorem Frames.fresh (m : Frames s f g) (role : Reserved s) (bs x t) {out}
    (hit : out ∈ Guard.fresh (some f) bs ⟨x,t⟩) :
    mapBindings s out ∈ Guard.fresh (some g) (mapBindings s bs) ⟨x,mapPattern s t⟩ := by
  simp only [Guard.fresh] at hit ⊢
  cases a : Guard.subject (some f) bs t with
  | none => rw [a] at hit; cases hit
  | some value =>
    cases b : Guard.nameAt (some f) bs x with
    | none => rw [a,b] at hit; cases hit
    | some name =>
      simp only [a,b] at hit
      simp only [m.subject role bs t a,m.name bs x b]
      by_cases ok : Guard.independent value name = true
      · rw [ite_eq_left ok] at hit
        rw [ite_eq_left (independent s ok)]
        exact List.mem_singleton.mpr (congrArg (mapBindings s) (List.mem_singleton.mp hit))
      · rw [ite_eq_right ok] at hit; cases hit

variable (m : Frames s f g) (role : Reserved s) (h : Providers s env other)

include m role h in
theorem Frames.provided {bs name args tuple}
    (hit : tuple ∈ Guard.provided (some f) env l bs name args) :
    tuple.map (mapPattern s) ∈ Guard.provided (some g) other l' (mapBindings s bs) (s.relation name)
      (args.map (mapPattern s)) := by
  simp only [Guard.provided,Guard.offer] at hit ⊢
  cases a : f.offer bs 0 args with
  | none => rw [a] at hit; cases hit
  | some request =>
    rw [a] at hit
    simp only [m.offer role bs 0 args a]
    exact List.mem_append.mpr ((List.mem_append.mp hit).imp (fun u => h.builtin u)
      (h.facts name request tuple))

include m role h in
theorem Frames.query {bs name args out}
    (hit : out ∈ Guard.query (some f) env l bs name args) :
    mapBindings s out ∈ Guard.query (some g) other l' (mapBindings s bs) (s.relation name)
      (args.map (mapPattern s)) := by
  obtain ⟨tuple,seen,got⟩ := List.mem_flatMap.mp hit
  obtain ⟨more,fields,done⟩ := List.mem_filterMap.mp got
  exact List.mem_flatMap.mpr ⟨_,m.provided role h seen,List.mem_filterMap.mpr
    ⟨_,(m.fields role bs 0 args tuple).mem fields,mergeBindings_mapBindings_of_some s done⟩⟩

include m role h in
theorem Frames.presented (mapLaw : Maps s T U) {bs name args out}
    (hit : PresentedQuery T env l bs name args out (some f)) :
    PresentedQuery U other l' (mapBindings s bs) (s.relation name)
      (args.map (mapPattern s)) (mapBindings s out) (some g) := by
  obtain ⟨tuple,seen,shown,eq,more,fields,done⟩ := hit
  exact ⟨_,m.provided role h seen,_,mapLaw.fields eq,
    _,(m.fields role bs 0 args shown).mem fields,mergeBindings_mapBindings_of_some s done⟩

include m role h in
theorem Frames.guard {bs q out} (base : isBase q = true)
    (hit : out ∈ Guard.observe (some f) env l bs q) :
    mapBindings s out ∈ Guard.observe (some g) other l' (mapBindings s bs) (mapPremise s q) := by
  cases q with
  | freshness c => exact m.fresh role bs c.varName c.term hit
  | relationQuery => exact m.query role h hit
  | _ => cases base

#print axioms Frames.guard
#print axioms Frames.presented

end Mettapedia.GSLT.LanguageDef.SchematicTransport
