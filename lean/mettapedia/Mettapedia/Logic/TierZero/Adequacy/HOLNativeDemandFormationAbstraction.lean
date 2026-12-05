import Mettapedia.Logic.TierZero.Adequacy.HOLNativeDemandFormation
import Mettapedia.Logic.TierZero.Adequacy.HOLNativeCompletenessAbstraction
import Mettapedia.Logic.TierZero.Adequacy.HOLNativePreservationPrimitives

/-! # The allocation footprint of a shared, memoized HOL abstraction

Every term row written by a visit lies below its returned result. A hit can
therefore avoid expanding its subtree, and an earlier visit can be reused
without leaving behind an unrepresented output row.
-/
namespace Mettapedia.Logic.TierZero.Adequacy.HOLNativeDemandFormation
open Mettapedia.Languages.OpenTheory Mettapedia.Languages.HOLLight
open HOLNativeTermGraph HOLNativeCompleteness HOLNativeInference

/-- Zero or more physical term edges, preserving the choice of parent at an
application. Type and name rows are stored in separate banks. -/
inductive Below (g : Graph) : Id → Id → Prop where
  | self (i) : Below g i i
  | left : keyAt? g i = some (.app f x) → Below g f j → Below g i j
  | right : keyAt? g i = some (.app f x) → Below g x j → Below g i j
  | body : keyAt? g i = some (.lam d b) → Below g b j → Below g i j

theorem Below.trans (a : Below g i j) (b : Below g j k) : Below g i k := by
  induction a with
  | self => exact b
  | left row _ ih => exact .left row (ih b)
  | right row _ ih => exact .right row (ih b)
  | body row _ ih => exact .body row (ih b)

theorem Below.later (a : Below g i j) (e : Extends g h) : Below h i j := by
  induction a with
  | self => exact .self _
  | left row _ ih => exact .left (e.key row) ih
  | right row _ ih => exact .right (e.key row) ih
  | body row _ ih => exact .body (e.key row) ih

theorem Below.in_scope (path : Below g i j) (sc : Scoped g i) : Scoped g j := by
  induction path with
  | self => exact sc
  | left row _ ih | right row _ ih | body row _ ih =>
    obtain ⟨τ,κ,ctx,t,loc⟩ := sc
    apply ih
    cases loc <;> simp_all
    exact ⟨τ,κ,_,_,by assumption⟩

/-- Every allocated row in this physical interval occurs in the selected
result cone. Existing shared inputs are free to reside outside its cone. -/
def Covered (g h : Graph) (root : Id) : Prop :=
  ∀ i, g.terms.size ≤ i → i < h.terms.size → Below h root i

private theorem quiet (g : Graph) (i : Id) : Covered g g i := fun _ lo hi => (not_lt_of_ge lo hi).elim

private theorem insertion (g : Graph) (n : TermNode) : Covered g (putNode g n).1 (putNode g n).2 := by
  intro i lo hi
  cases hit : g.terms.findIdx? (fun v => decide (v.key = n.key)) with
  | some old =>
    have early : i < g.terms.size := by simpa [putNode,internBy,hit] using hi
    omega
  | none =>
    have last : i < g.terms.size + 1 := by simpa [putNode,internBy,hit] using hi
    have same : i = g.terms.size := by omega
    subst i
    simpa [putNode,internBy,hit] using (Below.self (g := (putNode g n).1) g.terms.size)

private theorem concat (first : Covered g h i) (last : Covered h k j)
    (e : Extends h k) (under : Below k j i) : Covered g k j := by
  intro t lo hi
  by_cases old : t < h.terms.size
  · exact under.trans ((first _ lo old).later e)
  · exact last _ (by omega) hi

private theorem binary (lhs : Covered g h i) (rhs : Covered h k j) (ext : Extends h k)
    (n : TermNode) (pair : n.key = .app i j) : Covered g (putNode k n).1 (putNode k n).2 := by
  let e := putNode_extends k n
  have key := (putNode_key k n).trans (congrArg some pair)
  exact concat lhs (concat rhs (insertion k n) e (.right key (.self j)))
    (ext.trans e) (.left key (.self i))

private theorem unary (child : Covered g h b) (n : TermNode) (lam : n.key = .lam d b) :
    Covered g (putNode h n).1 (putNode h n).2 :=
  concat child (insertion h n) (putNode_extends h n) (.body ((putNode_key h n).trans (congrArg some lam)) (.self b))

open private walk Work Work.graph Work.fromSource Work.memo Work.grow Work.record Memo Memo.read
  Visit Visit.state Visit.id Visit.grows Visit.prepend done beginWork
  from Mettapedia.Logic.TierZero.Adequacy.HOLNativeTermGraphBinding

private theorem walk_covered (src : Graph) (name : Name) (ty : Id) (live : ty < src.types.size) (fuel : Nat)
    (s : Work src name ty) (i d : Id) (v : Visit s i d) (ran : walk src name ty live fuel s i d = some v) :
    Covered (Work.graph s) (Work.graph (Visit.state v)) (Visit.id v) := by
  induction fuel generalizing i d s with
  | zero => contradiction
  | succ fuel ih =>
    rw [walk] at ran
    split at ran
    · cases Option.some.inj ran; exact quiet _ _
    · split at ran
      · contradiction
      · split at ran
        · cases Option.some.inj ran; exact quiet _ _
        · cases Option.some.inj ran; exact quiet _ _
        · split at ran
          · cases Option.some.inj ran; exact insertion _ _
          · split at ran
            · cases Option.some.inj ran; exact quiet _ _
            · contradiction
        · obtain ⟨l,rl,tail⟩ := Option.bind_eq_some_iff.mp ran
          obtain ⟨r,rr,tail⟩ := Option.bind_eq_some_iff.mp tail
          split at tail <;> try contradiction
          split at tail <;> try contradiction
          cases Option.some.inj tail
          exact binary (ih _ _ _ l rl) (ih _ _ _ r rr) (Visit.grows r) _ rfl
        · obtain ⟨b,rb,tail⟩ := Option.bind_eq_some_iff.mp ran
          split at tail <;> try contradiction
          cases Option.some.inj tail
          exact unary (ih _ _ _ b rb) _ rfl

theorem closeBody_covered (ran : closeBody g n ty body = some v) : Covered g v.graph v.root := by
  unfold closeBody at ran
  split at ran
  · obtain ⟨r,hit,last⟩ := Option.bind_eq_some_iff.mp ran
    cases Option.some.inj last
    exact walk_covered _ _ _ _ _ _ _ _ _ hit
  · contradiction

private theorem typeSameTerms (ran : mkType g key = some (h,i)) : h.terms = g.terms := by
  unfold mkType at ran
  split at ran
  · cases Option.some.inj ran; rfl
  · contradiction

private theorem cap_lambda (child : Covered g h b) (ran : lambdaCode h d b = some (out,i)) : Covered g out i := by
  obtain ⟨body,_,tail⟩ := Option.bind_eq_some_iff.mp ran
  obtain ⟨⟨mid,t⟩,arrow,done⟩ := Option.bind_eq_some_iff.mp tail
  have same := typeSameTerms arrow
  have old : Covered g mid b := fun j lo hi => (child j lo (by simpa [same] using hi)).later (intern_mkType arrow).grows
  have result := Option.some.inj done
  have cover := unary old (⟨.lam d b,t,body.need-1⟩ : TermNode) rfl
  rw [result] at cover
  exact cover

theorem abstract_covered (ran : «abstract» g n d body = some (h,i)) : Covered g h i := by
  obtain ⟨_,_,tail⟩ := Option.bind_eq_some_iff.mp ran
  obtain ⟨v,got,put⟩ := Option.bind_eq_some_iff.mp tail
  exact cap_lambda (closeBody_covered got) put

/-- An actual source HOL term supplies its graph scope without assuming
anything about a future receiver, audit, or transformed bank. -/
theorem scope_of_source (src : Reads v g ctx i t) : Scoped g i := by
  let τ : Id → Ty := fun _ => Ty.bool
  let κ : Id → Const := fun _ => Const.equality
  suffices loc : ∃ t', Located τ κ g ctx i t' by obtain ⟨z,l⟩ := loc; exact ⟨τ,κ,ctx,z,l⟩
  induction src with
  | free row dom => exact ⟨_,.free row dom.live⟩
  | const _ row dom => exact ⟨_,.const row dom.live⟩
  | bound slot row => exact ⟨_,.bound row slot⟩
  | app row _ _ l r => obtain ⟨_,l⟩ := l; obtain ⟨_,r⟩ := r; exact ⟨_,.app row l r⟩
  | abs row dom _ b => obtain ⟨_,b⟩ := b; exact ⟨_,.lam row dom.live b⟩

/-- No scan assumption on the output or intermediate nodes. All newly written
rows of the real memoized abstraction lie under its typed returned root. -/
theorem abstract_checked (input : checkTerms g = some summaries) (roles : Roles v g)
    (src : Resident v g i t) (dom : TypeAt v g d b.ty) :
    ∃ h j out, «abstract» g b.name d i = some (h,j) ∧ checkTerms h = some out ∧
      Nonempty (Resident v h j (CanonicalTerm.abstractFree b t)) := by
  obtain ⟨h,j,run,good,_,⟨res⟩⟩ := abstract_source (checked_healthy input).1 roles src dom
  have cover := abstract_covered run
  obtain ⟨out,checked⟩ := suffix_checked input (HOLNativePreservation.intern_abstract run) good
    (fun idx lo hi => (cover idx lo hi).in_scope (scope_of_source res.source))
  exact ⟨h,j,out,run,checked,⟨res⟩⟩

theorem appCode_covered (r : appCode g f x = some (h,i)) : Covered g h i ∧ keyAt? h i = some (.app f x) := by
  obtain ⟨fn,_,r⟩ := Option.bind_eq_some_iff.mp r
  obtain ⟨arg,_,r⟩ := Option.bind_eq_some_iff.mp r
  obtain ⟨shape,_,r⟩ := Option.bind_eq_some_iff.mp r
  split at r <;> try contradiction
  rename_i sym dom cod shapeAt
  obtain ⟨_,_,last⟩ := Option.bind_eq_some_iff.mp r
  let node : TermNode := ⟨.app f x,cod,max fn.need arg.need⟩
  have result : putNode g node = (h,i) := Option.some.inj last
  have cov := insertion g node
  have key := putNode_key g node
  rw [result] at key cov
  exact ⟨cov,key⟩

theorem app_covered (ok : mkApp g f x = some (h,i)) : Covered g h i ∧ keyAt? h i = some (.app f x) := by
  obtain ⟨_,_,built⟩ := Option.bind_eq_some_iff.mp ok
  exact appCode_covered built

theorem lambda_covered (ok : lambdaCode g d b = some (h,i)) : Covered g h i :=
  cap_lambda (quiet g b) ok

/-- Newly interned types do not create term rows. All the equality
constructor's term writes occur under its binary application spine. -/
theorem eq_covered (ok : mkEq g l r = some (out,i)) : Covered g out i := by
  unfold mkEq at ok
  obtain ⟨ty,_,tail⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨_,_,tail⟩ := Option.bind_eq_some_iff.mp tail
  obtain ⟨_,_,build⟩ := Option.bind_eq_some_iff.mp tail
  let gb := (boolTy g).1
  let b := (boolTy g).2
  rw [show boolTy g = (gb,b) from rfl] at build
  obtain ⟨⟨g1,t1⟩,a,x⟩ := Option.bind_eq_some_iff.mp build
  obtain ⟨⟨g2,t2⟩,a',x⟩ := Option.bind_eq_some_iff.mp x
  obtain ⟨⟨g3,k⟩,c,x⟩ := Option.bind_eq_some_iff.mp x
  obtain ⟨⟨g4,h⟩,app,last⟩ := Option.bind_eq_some_iff.mp x
  obtain ⟨_,_,put⟩ := Option.bind_eq_some_iff.mp c
  let node : TermNode := ⟨.const g2.ops.eqConst t2,t2,0⟩
  have written : putNode g2 node = (g3,k) := Option.some.inj put
  have ins := insertion g2 node
  rw [written] at ins
  have eqSizes : g2.terms.size = g.terms.size := by rw [typeSameTerms a',typeSameTerms a]; rfl
  have full : Covered g g3 k := fun j h j' => ins j (eqSizes ▸ h) j'
  have left := app_covered app
  have right := app_covered last
  exact concat (concat full left.1 (intern_mkApp app).grows (.left left.2 (.self _))) right.1
    (intern_mkApp last).grows (.left right.2 (.self _))

theorem equality_checked (input : checkTerms g = some summaries) (roles : Roles v g)
    (x : Resident v g i a) (y : Resident v g j b) (same : a.ty = b.ty) :
    ∃ h k out, mkEq g i j = some (h,k) ∧ checkTerms h = some out ∧
      Nonempty (Resident v h k (CanonicalTerm.equalityOfSameType a b same)) := by
  obtain ⟨h,k,run,_,health,_,⟨res⟩⟩ := equal_source roles (checked_healthy input).1 x y same
  obtain ⟨out,checked⟩ := suffix_checked input (intern_mkEq run) health (fun j lo hi =>
    (eq_covered run j lo hi).in_scope (scope_of_source res.source))
  exact ⟨h,k,out,run,checked,⟨res⟩⟩

/-- For an accepted source ABS event every reached intermediate state and the
final signed equality satisfy the complete receiver term check. No cold
acceptance assumption is required for any newly allocated row. -/
theorem abs_stages {p : Parts} {ms : Array Sequent} (initial : checkTerms g = some rows)
    (roles : Roles v g) (dom : TypeAt v g d b.ty) (input : Exact v g ms p a)
    (source : checkAbs b a = some c) (allowed : Array Id) :
    ∃ h q out, fireWith graphBinding allowed g (.abs b.name d) [p] = some (h,q) ∧
      checkTerms h = some out ∧ Exact v h ms q c ∧
      ∀ k, Stage g (.abs b.name d) [p] k → (checkTerms k).isSome = true := by
  obtain ⟨_,l,r,l',r',e,view,absL,absR,eq,_⟩ := (checkAbs_eq_some_iff ..).mp source
  obtain ⟨x⟩ := input.conclusion
  obtain ⟨li,ri,des,⟨left⟩,⟨right⟩⟩ := dest_complete (checked_healthy initial).1 roles x
    ((CanonicalTerm.destEquality?_eq_some_iff ..).mpr view)
  obtain ⟨g1,a1,s1,rl,cl,⟨lres⟩⟩ := abstract_checked initial roles left dom
  have e1 := (HOLNativePreservation.intern_abstract rl).grows
  obtain ⟨g2,a2,s2,rr,cr,⟨rres⟩⟩ := abstract_checked cl (roles.later e1) (right.later e1) (dom.later e1)
  have e2 := (HOLNativePreservation.intern_abstract rr).grows
  have eql := (CanonicalTerm.abstractFree_eq_iff ..).mpr absL
  have eqr := (CanonicalTerm.abstractFree_eq_iff ..).mpr absR
  obtain ⟨h,k,out,build,checked,_⟩ := equality_checked cr (roles.later (e1.trans e2))
    (eql ▸ lres.later e2) (eqr ▸ rres) eq.1
  obtain ⟨g',i,run,_,_,res⟩ := abs_complete (checked_healthy initial).1 roles dom input source allowed
  obtain ⟨_,_,rest⟩ := Option.bind_eq_some_iff.mp run
  have same : (h, (⟨p.hypotheses,k,p.grants⟩ : Parts)) = (g',⟨p.hypotheses,i,p.grants⟩) := by
    simpa [graphBinding,des,rl,rr,build] using rest
  obtain ⟨rfl,sameId⟩ := Prod.mk.inj same
  have idEq := congrArg Parts.conclusion sameId
  change k=i at idEq
  subst i
  refine ⟨h,_,out,run,checked,res,?_⟩
  intro k stage
  cases stage with
  | start => simp [initial]
  | abstractLeft eq left =>
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj (des.symm.trans eq))
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj (rl.symm.trans left))
    simp [cl]
  | abstractions eq left right =>
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj (des.symm.trans eq))
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj (rl.symm.trans left))
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj (rr.symm.trans right))
    simp [cr]

end Mettapedia.Logic.TierZero.Adequacy.HOLNativeDemandFormation
