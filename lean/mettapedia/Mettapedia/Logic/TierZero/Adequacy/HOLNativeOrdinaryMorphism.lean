module

public import Mettapedia.Logic.TierZero.Adequacy.HOLNativeInferenceSubst
public import Mettapedia.Logic.TierZero.Adequacy.HOLNativeTermGraphOperations

/-! # A common fold for graph interpretations of ordinary INST
Independent source vocabularies and semantic models can each interpret the
same five graph constructors, simultaneous maplet lookup, and lexical scopes.
-/

@[expose] public section

namespace Mettapedia.Logic.TierZero.Adequacy.HOLNativeInference.OrdinaryMorphism
open HOLNativeTermGraph

structure Algebra (g : Graph) (es : Maplets) (R : Graph → Id → Id → Prop) : Prop where
  later {h h' i j} : R h i j → Extends h h' → R h' i j
  const {h i j c t} : keyAt? g i = some (.const c t) → keyAt? h j = some (.const c t) → Extends g h → R h i j
  free {h i n t} : Extends g h → keyAt? g i = some (.free n t) → R h i ((firstTerm g es n t).getD i)
  bound {h i j k t} : keyAt? g i = some (.bound k t) → keyAt? h j = some (.bound k t) → R h i j
  app {h i j f x f' x'} : keyAt? g i = some (.app f x) → keyAt? h j = some (.app f' x') →
    R h f f' → R h x x' → R h i j
  lam {h i j d b b'} : keyAt? g i = some (.lam d b) → keyAt? h j = some (.lam d b') → R h b b' → Extends g h → R h i j

private theorem node_sound (laws : Algebra g es R) {row : TermNode} (read : g.terms[i]? = some row)
    (ext : Extends g before)
    (children : ∀ c ∈ termChildren g i, ∀ j, ids[c]? = some j → R before c j)
    (ok : rewriteNode g before some es ids i row = some (out,j)) :
    Extends before out ∧ R out i j := by
  obtain ⟨key,rty,rneed⟩ := row
  have observed : keyAt? g i = some key := by simp [keyAt?,read]
  cases key with
  | free n ty =>
    have result : (before,(firstTerm g es n ty).getD i) = (out,j) := by
      cases h : firstTerm g es n ty <;> simpa [rewriteNode,h] using ok
    cases result; exact ⟨.refl _,laws.free ext observed⟩
  | const c ty =>
    have result : (before,i) = (out,j) := by simpa [rewriteNode] using ok
    cases result; exact ⟨.refl _,laws.const observed (ext.key observed) ext⟩
  | bound k ty =>
    have result : (before,i) = (out,j) := by simpa [rewriteNode] using ok
    cases result; exact ⟨.refl _,laws.bound observed (ext.key observed)⟩
  | app f a =>
    obtain ⟨f',atF,rest⟩ := Option.bind_eq_some_iff.mp ok
    obtain ⟨a',atA,final⟩ := Option.bind_eq_some_iff.mp rest
    have fn := children f (by simp [termChildren,read]) f' atF
    have arg := children a (by simp [termChildren,read]) a' atA
    by_cases same : f = f' ∧ a = a'
    · obtain ⟨rfl,rfl⟩ := same
      have result : (before,i) = (out,j) := by simpa using final
      cases result
      exact ⟨.refl _,laws.app observed (ext.key observed) fn arg⟩
    · have changed : appCode before f' a' = some (out,j) := by simpa [same] using final
      obtain ⟨grows,app⟩ := appCode_result changed
      exact ⟨grows,laws.app observed app (laws.later fn grows) (laws.later arg grows)⟩
  | lam d b =>
    change (ids[b]?).bind (fun id => if d = d ∧ id = b then some (before,i) else lambdaCode before d id) =
      some (out,j) at ok
    obtain ⟨b',atB,final⟩ := Option.bind_eq_some_iff.mp ok
    have body := children b (by simp [termChildren,read]) b' atB
    by_cases same : b' = b
    · subst b'
      have result : (before,i) = (out,j) := by simpa using final
      cases result
      exact ⟨.refl _,laws.lam observed (ext.key observed) body ext⟩
    · have changed : lambdaCode before d b' = some (out,j) := by simpa [same] using final
      obtain ⟨grows,lam⟩ := lambdaCode_result changed
      exact ⟨grows,laws.lam observed lam (laws.later body grows) (ext.trans grows)⟩

private abbrev Tracked (R : Graph → Id → Id → Prop) (current : Graph) (live : Array Bool) (ids : Array Id) :=
  ∀ (i j : Id), ids[i]? = some j → HOLNativeReachable.Seen live i → R current i j

private theorem push_tracked (laws : Algebra src es R) (memo : Tracked R before live ids) (ext : Extends before after)
    (last : HOLNativeReachable.Seen live ids.size → R after ids.size top) : Tracked R after live (ids.push top) := by
  intro i j read active
  by_cases atEnd : i = ids.size
  · subst i; have eq : top = j := by simpa using read
    exact eq ▸ last active
  · exact laws.later (memo i j (by simpa [Array.getElem?_push,atEnd] using read) active) ext

/-- The selected per-row interpretation holds over the actual physical fold. -/
theorem rewrite (laws : Algebra g es R) (mask : termMask g roots = some live)
    (ok : rewriteTerms g g some es live = some (out,ids)) :
    ids.size = g.terms.size ∧ Extends g out ∧
    ∀ (i j : Id), ids[i]? = some j → HOLNativeReachable.Seen live i → R out i j := by
  obtain ⟨_,_,closed⟩ := HOLNativeReachable.compute_spec mask
  apply rewriteTerms_induct (fun n current results =>
    results.size = n ∧ Extends g current ∧ Tracked R current live results) _ _ ok
  · exact ⟨rfl,.refl _,by intro i j read; simp at read⟩
  · intro i current results row next outIds read previous step
    obtain ⟨length,ext,memo⟩ := previous
    subst i
    by_cases active : HOLNativeReachable.Seen live results.size
    · have keep : live[results.size]?.getD false = true := active
      simp only [rewriteRow,keep,Bool.not_true,Bool.false_eq_true,↓reduceIte] at step
      obtain ⟨⟨graph,r⟩,done,result⟩ := Option.bind_eq_some_iff.mp step
      have same : (graph,results.push r) = (next,outIds) := Option.some.inj result
      cases same
      obtain ⟨grown,act⟩ := node_sound laws read ext
        (fun c child j rj => memo c j rj (closed results.size active c child).2) done
      exact ⟨by simp,ext.trans grown,push_tracked laws memo grown (fun _ => act)⟩
    · have skip : live[results.size]?.getD false = false := Bool.eq_false_iff.mpr active
      have result : (current,results.push results.size) = (next,outIds) := by
        simpa [rewriteRow,skip] using step
      cases result
      exact ⟨by simp,ext,push_tracked laws memo (.refl _) (fun kept => False.elim (active kept))⟩

private theorem gather {roots result : List Id}
    (marked : ∀ i ∈ roots, HOLNativeReachable.Seen live i)
    (memo : Tracked R current live ids) (got : references ids roots = some result) :
    List.Forall₂ (R current) roots result := by
  induction roots generalizing result with
  | nil => cases got; constructor
  | cons i rest ih =>
    rw [references,List.mapM_cons] at got
    obtain ⟨j,atJ,tail⟩ := Option.bind_eq_some_iff.mp got
    obtain ⟨out,next,eq⟩ := Option.bind_eq_some_iff.mp tail
    cases eq
    exact .cons (memo i j atJ (marked i (by simp))) (ih (fun k hk => marked k (by simp [hk])) next)

private theorem same_roots (R : Id → Id → Prop) (identity : ∀ i, R i i) (roots : List Id) :
    List.Forall₂ R roots roots := by
  induction roots with
  | nil => constructor
  | cons i _ ih => exact .cons (identity i) ih

/-- Lifts one common graph morphism proof through masking, ordered
selection, repeated roots, and the empty-substitution shortcut. -/
theorem transfer (laws : Algebra g es R) (identity : es = [] → ∀ i, R g i i)
    (ok : substitute false g es roots = some (out,result)) :
    Extends g out ∧ List.Forall₂ (R out) roots result := by
  change substituteTerms g es roots = some (out,result) at ok
  obtain ⟨_,_,tail⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨_,_,afterGuard⟩ := Option.bind_eq_some_iff.mp tail
  by_cases empty : es = []
  · subst es
    have same : (g,roots) = (out,result) := by simpa using afterGuard
    cases same
    exact ⟨.refl _,same_roots _ (identity rfl) _⟩
  · have active : es.isEmpty = false := List.isEmpty_eq_false_iff.mpr empty
    simp only [active,Bool.false_eq_true,↓reduceIte] at afterGuard
    obtain ⟨mask,gotMask,tail⟩ := Option.bind_eq_some_iff.mp afterGuard
    obtain ⟨⟨h,ids⟩,ran,tail⟩ := Option.bind_eq_some_iff.mp tail
    obtain ⟨rs,got,finished⟩ := Option.bind_eq_some_iff.mp tail
    have eq : (h,rs) = (out,result) := Option.some.inj finished
    cases eq
    obtain ⟨_,extension,memo⟩ := rewrite laws gotMask ran
    exact ⟨extension,gather (HOLNativeReachable.compute_spec gotMask).2.1 memo got⟩

end Mettapedia.Logic.TierZero.Adequacy.HOLNativeInference.OrdinaryMorphism
