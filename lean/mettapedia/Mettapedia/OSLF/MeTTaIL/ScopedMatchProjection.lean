module

public import Mettapedia.OSLF.MeTTaIL.MatchProjection
public import Mettapedia.OSLF.MeTTaIL.ScopedInstantiationAlpha

/-!
# A projection of scoped steps for name-insensitive observations

The interpreter keeps the actual displays of open bodies. An observer
which respects α-equivalence can instead use the structural calculation
on representatives. Its answers agree on those observations even for a
nonlinear redex with different spellings of a repeated argument.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.OSLF.MeTTaIL.ReferenceStep.MatchProjection

open Syntax Match Substitution LinearCongruence

theorem splice (sites : Pattern) (bs : Bindings) (d : Nat) (k : CollType) (rest : Option String) :
    restSplice sites (project bs) d k rest =
      Prod.map (List.map Pattern.eraseBinderMetadata) id (restSplice sites bs d k rest) := by
  cases rest with
  | none => rfl
  | some x =>
    rw [restSplice,restSplice,find]
    cases bs.find? (·.1 == x) with
    | none => rfl
    | some p =>
      obtain ⟨y,t⟩ := p
      cases t <;> try rfl
      rename_i kind items tail
      cases tail with
      | some _ => rfl
      | none =>
        cases kind == k <;> simp only [entry,Option.map_some,Pattern.eraseBinderMetadata,
          Pattern.eraseBinderMetadataList_eq_map]
        all_goals
          split <;> try rfl
          cases captureDepth x 0 sites <;>
            simp [Prod.map,List.map_map,Function.comp_def,eraseBinderMetadata_liftBVars]

/-- Varying the binder displays of captured arguments leaves the result
unchanged up to α, including substitution and collection remainders. -/
theorem instance_eq (sites : Pattern) (bs : Bindings) (d : Nat) (p : Pattern) :
    (applyBindingsScoped sites (project bs) d p).eraseBinderMetadata =
      (applyBindingsScoped sites bs d p).eraseBinderMetadata := by
  induction p using Pattern.inductionOn generalizing d with
  | hbvar _ => rfl
  | hfvar x =>
    rw [applyBindingsScoped, applyBindingsScoped, find]
    cases bs.find? (·.1 == x) with
    | none => rfl
    | some pair =>
      obtain ⟨y,v⟩ := pair
      cases captureDepth x 0 sites <;>
        simp [entry,eraseBinderMetadata_liftBVars,Pattern.eraseBinderMetadata_idempotent]
  | happly c args ih =>
    simp only [applyBindingsScoped, applyBindingsScopedList_eq_map, Pattern.eraseBinderMetadata,
      Pattern.eraseBinderMetadataList_eq_map, List.map_map, Pattern.apply.injEq, true_and]
    exact List.map_congr_left fun p hp => ih p hp d
  | hlambda _ _ ih => simp only [applyBindingsScoped,Pattern.eraseBinderMetadata,ih]
  | hmultiLambda _ _ _ ih => simp only [applyBindingsScoped,Pattern.eraseBinderMetadata,ih]
  | hsubst _ _ b v =>
    simp only [applyBindingsScoped,ScopedRuleMatching.erase_instantiateBVar,b,v]
  | hcollection k es rest ih =>
    have sub :
        (applyBindingsScopedList sites (project bs) d es).map Pattern.eraseBinderMetadata =
          (applyBindingsScopedList sites bs d es).map Pattern.eraseBinderMetadata := by
      simp only [applyBindingsScopedList_eq_map,List.map_map]
      exact List.map_congr_left fun p hp => ih p hp d
    simp only [applyBindingsScoped,Pattern.eraseBinderMetadata,Pattern.eraseBinderMetadataList_eq_map,
      List.map_append, sub, splice, Prod.map,id,List.map_map,Function.comp_def,
      Pattern.eraseBinderMetadata_idempotent]

theorem matched {r : RewriteRule} {s : Pattern} {bs : Bindings}
    (bare : leftByCapture r) (hit : bs ∈ Inputs.schematic.matchLeft r s) :
    project bs ∈ matchRule r s.eraseBinderMetadata := by
  rw [Fixed.at_capture bare] at hit
  rw [matchRule_eq_matchPattern bare,← term [] 0]
  exact List.mem_map_of_mem hit

theorem cover {r : RewriteRule} {bs : Bindings} (bind : CoverRight r (project bs)) : CoverRight r bs := by
  intro o m
  obtain ⟨v,f,rest⟩ := bind o m
  simp only [Bindings.lookup,find,Option.map_eq_some_iff] at f
  obtain ⟨_,⟨⟨x,t⟩,h,rfl⟩,rfl⟩ := f
  refine ⟨t,by simp [Bindings.lookup,h],?_⟩
  intro k hk
  obtain ⟨ts,eq⟩ := rest k hk
  change t.eraseBinderMetadata = .collection k ts none at eq
  cases t <;> simp only [Pattern.eraseBinderMetadata,Pattern.collection.injEq,
    reduceCtorEq] at eq
  obtain ⟨rfl,_,rfl⟩ := eq
  exact ⟨_,rfl⟩

theorem project_project (bs : Bindings) : project (project bs) = project bs := by
  simp [project,List.map_map,entry,Function.comp_def,Pattern.eraseBinderMetadata_idempotent]

theorem same_result {bs other : Bindings} {r : RewriteRule} {t : Pattern}
    (reads : readsByCapture r) (sites : Fixed.SameDepths (captureSites r) (Inputs.schematic.sites r))
    (complete : Fixed.CompleteRight r bs)
    (out : ruleReduct? r bs .schematic = some t)
    (same : project other = project bs) :
    (applyBindingsScoped (captureSites r) other 0 r.right).AlphaEquiv t := by
  rw [← Fixed.reduct sites complete,ruleReduct?_of_readsByCapture reads] at out
  cases out
  exact (instance_eq _ other _ _).symm.trans (by rw [same,instance_eq])

theorem argument (r : RewriteRule) (x : String) (bs : Bindings) :
    known r x (project bs) = (known r x bs).map Pattern.eraseBinderMetadata := by
  simp only [known,applyBindingsMoved?,find]
  cases bs.find? (·.1 == x) with
  | none => rfl
  | some p =>
    obtain ⟨y,v⟩ := p
    cases h : captureDepth x 0 (captureSites r) with
    | none => rfl
    | some _ => simp [entry,inPlaceDepth,h,moveBVars,liftBVars_zero]

/-- The projections used here allow repeated names in contractions.
For context rules, the child selection uses a supplied variable and
introduces a distinct variable at that exact depth. -/
def accepts (r : RewriteRule) : Bool :=
  if r.premises.isEmpty then leaf r else LinearCongruence.accepts r

def checked (l : LanguageDef.Source) : Bool := l.rewrites.all accepts

theorem form {r : RewriteRule} (ok : accepts r) :
    (r.premises = [] ∧ leaf r) ∨ ∃ x y, r.premises = [subterm x y] ∧ place r x y ∧
      r.left.freeFvarNames.Nodup := by
  unfold accepts at ok
  split at ok
  · exact .inl ⟨List.isEmpty_iff.mp (by assumption),ok⟩
  obtain ⟨linear,h⟩ := LinearCongruence.form ok
  rcases h with done | ⟨x,y,one,pos⟩
  · exact .inl done
  · exact .inr ⟨x,y,one,pos,linear⟩

private theorem names (bs : Bindings) :
    (project bs).map Prod.fst = bs.map Prod.fst := by simp [project,entry,List.map_map,Function.comp_def]

/-- Project the source of a witnessed step. The image of its reduct is
determined up to binder names, since the template can itself introduce
names. No choice of a second, different redex is needed. -/
theorem step {l : LanguageDef.Source} {env : Engine.RelationEnv} {w : Witness} {s t : Pattern}
    (profile : ReferenceProfile l) (ok : checked l) (valid : StepValid env l s w t) :
    ∃ t', Fixed.Step env l s.eraseBinderMetadata t' ∧ t'.AlphaEquiv t := by
  cases valid with
  | @rule _ _ i r initial final ws found hit ps out =>
    have here := List.mem_of_getElem? found
    have plain := ruleAligned_leftByCapture (profile r here)
    have reads := (ruleAligned_parts (profile r here)).1
    have target := matched plain hit
    rcases form (List.all_eq_true.mp ok r here) with ⟨empty,decl⟩ | ⟨x,y,one,pos,linear⟩
    · rw [empty] at ps
      cases ps
      have sites : Fixed.SameDepths (captureSites r) (Inputs.schematic.sites r) := by
        intro z
        simp [captureSites,captureSitesOf,Inputs.sites,Inputs.sitesOf,dependencySites,empty]
      have full : Fixed.CompleteRight r initial := by
        intro spec has
        obtain ⟨value,supplied⟩ := leaf_complete plain empty decl target spec has
        exact ⟨value,fun seen => cover (supplied seen)⟩
      exact ⟨_,⟨_,.rule found target (by rw [empty]; exact .nil _) (ruleReduct?_of_readsByCapture reads _)⟩,
        same_result reads sites full out (project_project _)⟩
    rw [one] at ps
    cases ps with
    | cons h tail =>
      cases tail
      cases h with
      | base kind => cases kind
      | @step _ _ m _ _ _ _ _ v _ ends send child got merged =>
        change some (Pattern.fvar x,Pattern.fvar y) = some _ at ends
        cases ends
        have keys := bindings plain linear target
        obtain ⟨ask,reply,done⟩ := LinearCongruence.read (bs := initial) one pos (by rwa [names] at keys) .schematic v final
        rw [reply,List.mem_singleton] at got
        subst m
        rw [done] at merged
        cases merged
        obtain ⟨u,⟨inner,stepped⟩,agree⟩ := step profile ok child
        obtain ⟨bare,sites,_⟩ := depths one pos
        let lifted := (y,u) :: project initial
        obtain ⟨query,receive,bind⟩ := LinearCongruence.read one pos keys .literal u lifted
        rw [argument,← ask,send,Option.map_some] at query
        refine ⟨_,⟨_,.rule (witnesses := [.premiseStep inner u [(y,u)] lifted])
          found target ?_ (ruleReduct?_of_readsByCapture reads lifted)⟩,?_⟩
        · rw [one]
          exact .cons (.step rfl query stepped (receive.symm ▸ List.mem_singleton_self _) bind) (.nil _)
        · apply same_result reads sites (fun _ has => by rw [bare] at has; contradiction) out
          change (y,u.eraseBinderMetadata) :: project (project initial) =
            (y,v.eraseBinderMetadata) :: project initial
          rw [project_project,show u.eraseBinderMetadata = v.eraseBinderMetadata from agree]
termination_by structural w

#print axioms instance_eq
#print axioms step

end Mettapedia.OSLF.MeTTaIL.ReferenceStep.MatchProjection
