module

public import Mettapedia.Logic.TierZero.Adequacy.HOLNativeOrdinaryCompleteness
public import Mettapedia.Logic.TierZero.Adequacy.HOLNativeTypeTotal
public import Mettapedia.Logic.TierZero.Adequacy.HOLNativeTypeInference

/-! # Constructing the native HOL term image under type instantiation

Each marked constructor carries its original loose-binder requirement and
the mapped address of its original type. A function application's domain
and codomain and a lambda's result arrow are recovered from the actual
type ledger, including when distinct source types merge.
-/

@[expose] public section

namespace Mettapedia.Logic.TierZero.Adequacy.HOLNativeTypeTotal
open Mettapedia.Languages.OpenTheory HOLNativeTermGraph HOLNativeCompleteness
open HOLNativeInference HOLNativeInference.TypeInstantiation

private structure TermPrefix (src : Graph) (m : Ledger src (TyImage es)) (live : Array Bool)
    (pc : Nat) (cur : Graph) (ids : Array Id) : Prop where
  size : ids.size = pc
  healthy : Healthy cur
  sameTypes : cur.types = m.graph.types
  growth : Interns m.graph cur
  image : ∀ (i j : Id) (r : TermNode), HOLNativeReachable.Seen live i → ids[i]? = some j →
    src.terms[i]? = some r → ∃ v, cur.terms[j]? = some v ∧ mapped m.ids r.ty = some v.ty ∧ v.need = r.need

private theorem TermPrefix.push (old : TermPrefix src m live pc cur ids) (read : src.terms[pc]? = some n)
    (h : Healthy out) (wrote : Interns cur out) (same : out.types = cur.types)
    (last : HOLNativeReachable.Seen live pc → ∃ v, out.terms[j]? = some v ∧ mapped m.ids n.ty = some v.ty ∧ v.need = n.need) :
    TermPrefix src m live (pc+1) out (ids.push j) := by
  refine ⟨by simp [old.size],h,same.trans old.sameTypes,old.growth.trans wrote,?_⟩
  intro i res r selected hit sourceRead
  by_cases atEnd : i = pc
  · subst i; have eq : j = res := by simpa [← old.size] using hit
    cases eq; cases Option.some.inj (read.symm.trans sourceRead)
    exact last selected
  · have ne : i ≠ ids.size := by simpa [old.size] using atEnd
    obtain ⟨v,atV,ty,depth⟩ := old.image i res r selected (by simpa [Array.getElem?_push,ne] using hit) sourceRead
    exact ⟨v,wrote.grows.terms atV,ty,depth⟩

private structure TermResult (source cur : Graph) (tids : Array (Option Id)) (n : TermNode) where
  graph : Graph
  id : Id
  healthy : Healthy graph
  grew : Interns cur graph
  sameTypes : graph.types = cur.types
  row : TermNode
  read : graph.terms[id]? = some row
  type : mapped tids n.ty = some row.ty
  depth : row.need = n.need

private def unchanged {tids : Array (Option Id)} (h : Healthy cur) (i : Id) {r : TermNode} (read : cur.terms[i]? = some r)
    (type : mapped tids r.ty = some r.ty) : TermResult src cur tids r := ⟨cur,i,h,.refl,rfl,r,read,type,rfl⟩

private theorem arrow_image (img : Image g out ids i j) (original : g.types[i]? = some (.op c [domain,range]))
    (a : mapped ids domain = some targetA) (b : mapped ids range = some targetB) :
    out.types[j]? = some (.op c [targetA,targetB]) := by
  obtain ⟨xs,ports,found⟩ := img.operator _ _ original
  have eq : [targetA,targetB] = xs := by simpa [List.mapM_cons,a,b] using ports
  simpa [eq] using found

private theorem make_active (healthy : Healthy src) (typeKeys : checkTypeKeys src = true) {m : Ledger src (TyImage es)}
    (types : TypePrefix src es tyMask m) (full : m.ids.size = src.types.size)
    (marked : termMask src roots = some live) (kept : typeMask src live = some tyMask)
    (old : TermPrefix src m live pc cur ids) (active : HOLNativeReachable.Seen live pc) {n : TermNode}
    (read : src.terms[pc]? = some n) :
    ∃ r : TermResult src cur m.ids n,
      rewriteNode src cur (mapped m.ids) [] ids pc n = some (r.graph,r.id) := by
  have reach := m.extendsGraph.trans old.growth.grows
  have mark := typeMask_covers kept active read
  have parent := (HOLNativeReachable.compute_spec marked).2.2 pc active
  have annot := healthy.rows _ _ read
  obtain ⟨outTy,mTy,img⟩ := types.mappedRow n.ty (full ▸ type_live annot) mark.1
  have liveOut := lt_of_lt_of_le img.live old.growth.grows.types_size_le
  cases annot with
  | free name ty good =>
    change mapped m.ids ty = some outTy at mTy
    by_cases same : outTy = ty
    · subst outTy; exact ⟨unchanged old.healthy pc (reach.terms read) mTy,by simp [rewriteNode,mTy,firstTerm,unchanged]⟩
    · let nn : TermNode := ⟨.free name outTy,outTy,0⟩
      let w := writeNode old.healthy nn (.free name outTy liveOut)
      have made : mkFree cur name outTy = some (w.graph,w.id) := by simp [mkFree,guard,liveOut,w,writeNode,nn]
      exact ⟨⟨w.graph,w.id,w.healthy,.termRow .refl nn,rfl,nn,w.read,mTy,rfl⟩,by simp [rewriteNode,mTy,firstTerm,same,made]⟩
  | const symbol ty good =>
    change mapped m.ids ty = some outTy at mTy
    by_cases same : outTy = ty
    · subst outTy; exact ⟨unchanged old.healthy pc (reach.terms read) mTy,by simp [rewriteNode,mTy,unchanged]⟩
    · let nn : TermNode := ⟨.const symbol outTy,outTy,0⟩
      let w := writeNode old.healthy nn (.const symbol outTy liveOut)
      have made : mkConst cur symbol outTy = some (w.graph,w.id) := by simp [mkConst,guard,liveOut,w,writeNode,nn]
      exact ⟨⟨w.graph,w.id,w.healthy,.termRow .refl nn,rfl,nn,w.read,mTy,rfl⟩,by simp [rewriteNode,mTy,same,made]⟩
  | bound pos ty good =>
    change mapped m.ids ty = some outTy at mTy
    by_cases same : outTy = ty
    · subst outTy; exact ⟨unchanged old.healthy pc (reach.terms read) mTy,by simp [rewriteNode,mTy,unchanged]⟩
    · let nn : TermNode := ⟨.bound pos outTy,outTy,pos+1⟩
      let w := writeNode old.healthy nn (.bound pos outTy liveOut)
      exact ⟨⟨w.graph,w.id,w.healthy,.termRow .refl nn,rfl,nn,w.read,mTy,rfl⟩,by simp [rewriteNode,mTy,same,w,writeNode,nn]⟩
  | @app f a fr ar dom cod frow arow fnType domain codLive =>
    change mapped m.ids cod = some outTy at mTy
    have lf := parent f (by simp [termChildren,read])
    have la := parent a (by simp [termChildren,read])
    let fi := ids[f]'(old.size ▸ lf.1); let ai := ids[a]'(old.size ▸ la.1)
    have rf : ids[f]? = some fi := Array.getElem?_eq_getElem (old.size ▸ lf.1)
    have ra : ids[a]? = some ai := Array.getElem?_eq_getElem (old.size ▸ la.1)
    obtain ⟨F,haveF,ft,fd⟩ := old.image f fi fr lf.2 rf frow
    obtain ⟨A,haveA,at',ad⟩ := old.image a ai ar la.2 ra arow
    obtain ⟨_,atFn,fnImg⟩ := types.mappedRow fr.ty (full ▸ type_live (healthy.rows _ _ frow)) (typeMask_covers kept lf.2 frow).1
    cases Option.some.inj (atFn.symm.trans ft)
    have func := arrow_image fnImg fnType (domain ▸ at') mTy
    have targetType : cur.types[F.ty]? = some (.op cur.ops.fnOp [A.ty,outTy]) := by simpa [←reach.ops] using old.growth.grows.types func
    let node : TermNode := ⟨.app fi ai,outTy,max F.need A.need⟩
    have good : Annotated cur node := .app fi ai A.ty outTy haveF haveA targetType rfl liveOut
    by_cases same : f = fi ∧ a = ai
    · have eq := Annotated.determined old.healthy.canonical ((healthy.rows _ _ read).later reach) good
          (by simp [node,same])
      have ret := (reach.terms read).trans (congrArg some eq)
      refine ⟨⟨cur,pc,old.healthy,.refl,rfl,node,ret,mTy,by simp [node,fd,ad]⟩,?_⟩
      exact Option.bind_eq_some_iff.mpr ⟨fi,rf,Option.bind_eq_some_iff.mpr ⟨ai,ra,by simp [same]⟩⟩
    · let w := writeNode old.healthy node good
      have call : appCode cur fi ai = some (w.graph,w.id) := by
        simp [appCode,haveF,haveA,targetType,guard,w,writeNode,node]
      exact ⟨⟨w.graph,w.id,w.healthy,.termRow .refl node,rfl,node,w.read,mTy,by simp [node,fd,ad]⟩,
        by simp [rewriteNode,rf,ra,same,call]⟩
  | @lam dom b ty br child fnType =>
    change mapped m.ids ty = some outTy at mTy
    have lb := parent b (by simp [termChildren,read])
    let bi := ids[b]'(old.size ▸ lb.1)
    have rb : ids[b]? = some bi := Array.getElem?_eq_getElem (old.size ▸ lb.1)
    obtain ⟨B,currentB,bt,bd⟩ := old.image b bi br lb.2 rb child
    have domLive := lt_trans (checkTypeKeys_order (g := src) typeKeys _ _ _ fnType dom (by simp))
      (Array.getElem?_eq_some_iff.mp fnType).1
    obtain ⟨td,targetDom,domImg⟩ := types.mappedRow dom (full ▸ domLive) (mark.2 dom b rfl)
    have func := arrow_image img fnType targetDom bt
    have targetType : cur.types[outTy]? = some (.op cur.ops.fnOp [td,B.ty]) := by
      simpa [←reach.ops] using old.growth.grows.types func
    let node : TermNode := ⟨.lam td bi,outTy,B.need-1⟩
    have good : Annotated cur node := .lam td bi outTy currentB targetType
    by_cases same : td = dom ∧ bi = b
    · have eq := Annotated.determined old.healthy.canonical ((healthy.rows _ _ read).later reach) good (by simp [node,same.1,same.2])
      have ret := (reach.terms read).trans (congrArg some eq)
      refine ⟨⟨cur,pc,old.healthy,.refl,rfl,node,ret,mTy,by simp [node,bd]⟩,?_⟩
      exact Option.bind_eq_some_iff.mpr ⟨td,targetDom,Option.bind_eq_some_iff.mpr ⟨bi,rb,by simp [same]⟩⟩
    · let w := writeNode old.healthy node good
      have dLive := lt_of_lt_of_le domImg.live old.growth.grows.types_size_le
      have bLive := type_live (old.healthy.rows bi B currentB)
      have arr : mkArrow cur td B.ty = some (cur,outTy) := by
        simp [mkArrow,mkType,typeKeyOK,dLive,bLive,old.healthy.different,Ordinary.reuseType old.healthy.canonical targetType]
      have made : lambdaCode cur td bi = some (w.graph,w.id) := by simp [lambdaCode,currentB,arr,w,writeNode,node]
      exact ⟨⟨w.graph,w.id,w.healthy,.termRow .refl node,rfl,node,w.read,mTy,by simp [node,bd]⟩,
        by simp [rewriteNode,targetDom,rb,same,made]⟩

private theorem row_total {m : Ledger src (TyImage es)} (healthy : Healthy src)
    (keys : checkTypeKeys src = true) (typesOK : TypePrefix src es keep m) (full : m.ids.size = src.types.size)
    (marked : termMask src roots = some live) (kept : typeMask src live = some keep)
    (old : TermPrefix src m live pc cur ids) (read : src.terms[pc]? = some n) :
    ∃ out updated, rewriteRow src (mapped m.ids) [] live (cur,ids) n = some (out,updated) ∧
      TermPrefix src m live (pc+1) out updated := by
  by_cases active : HOLNativeReachable.Seen live pc
  · have bit : live[pc]?.getD false = true := active
    obtain ⟨v,made⟩ := make_active healthy keys typesOK full marked kept old active read
    exact ⟨v.graph,ids.push v.id,by simp [rewriteRow,old.size,bit,made],
      old.push read v.healthy v.grew v.sameTypes (fun _ => ⟨v.row,v.read,v.type,v.depth⟩)⟩
  · have off : live[pc]?.getD false = false := Bool.eq_false_iff.mpr active
    exact ⟨cur,ids.push pc,by simp [rewriteRow,old.size,off],old.push read old.healthy .refl rfl
      (fun yes => False.elim (active yes))⟩

private theorem terms_total {m : Ledger src (TyImage es)} (h : Healthy src) (keys : checkTypeKeys src = true)
    (typeOK : TypePrefix src es keep m) (full : m.ids.size = src.types.size)
    (reached : termMask src roots = some live) (typeKeep : typeMask src live = some keep) :
    ∃ out ids, rewriteTerms src m.graph (mapped m.ids) [] live = some (out,ids) ∧
      TermPrefix src m live src.terms.size out ids := by
  let f := rewriteRow src (mapped m.ids) [] live
  obtain ⟨⟨out,ids⟩,ran,ledger⟩ := Ordinary.fold_total f src.terms.toList
    (fun n st => TermPrefix src m live n st.1 st.2) 0 (m.graph,#[]) ⟨rfl,typeOK.healthy,rfl,.refl,by simp⟩ (by
      rintro n row ⟨cur,ids⟩ read invariant
      obtain ⟨next,updated,action,after⟩ := row_total h keys typeOK full reached typeKeep
        (by simpa using invariant : TermPrefix src m live n cur ids) (by simpa using read : src.terms[n]? = some row)
      exact ⟨(next,updated),action,by simpa using after⟩)
  exact ⟨out,ids,by simpa [rewriteTerms,f] using ran,by simpa using ledger⟩

/-- The output handle's type is the actual type-map image of the input
annotation; its loose binder requirement remains exactly the same. -/
def RootTypeImage (src out : Graph) (es : Maplets) (i j : Id) : Prop :=
  ∃ (old new : TermNode), src.terms[i]? = some old ∧ out.terms[j]? = some new ∧
    TyImage es out old.ty new.ty ∧ new.need = old.need

private theorem result_total {m : Ledger src (TyImage es)} (roots : List Id)
    (sweep : TermPrefix src m live src.terms.size out ids)
    (bounds : ∀ i ∈ roots, i < src.terms.size) (reached : ∀ i ∈ roots, HOLNativeReachable.Seen live i) :
    ∃ result, references ids roots = some result ∧ List.Forall₂ (RootTypeImage src out es) roots result := by
  induction roots with
  | nil => exact ⟨[],rfl,.nil⟩
  | cons i rest ih =>
    have li := bounds i (by simp)
    have le : i < ids.size := sweep.size ▸ li
    let j := ids[i]
    have read : ids[i]? = some j := Array.getElem?_eq_getElem le
    have old := Array.getElem?_eq_getElem (xs := src.terms) li
    obtain ⟨v,haveV,ty,need⟩ := sweep.image i j _ (reached i List.mem_cons_self) read old
    have image := (m.correct _ _ ((mapped_iff ..).mp ty)).later sweep.growth.grows
    obtain ⟨rs,tail,good⟩ := ih (fun k hk => bounds k (by simp [hk])) (fun k hk => reached k (by simp [hk]))
    exact ⟨j::rs,by unfold references at tail; simp [references,List.mapM_cons,read,tail],
      .cons ⟨_,v,old,haveV,image,need⟩ good⟩

private theorem identity_roots (src : Graph) (roots : List Id) (bounds : ∀ i ∈ roots, i < src.terms.size) :
    List.Forall₂ (RootTypeImage src src []) roots roots := by
  induction roots with
  | nil => constructor
  | cons i rest ih =>
    have found := Array.getElem?_eq_getElem (xs := src.terms) (bounds i List.mem_cons_self)
    exact .cons ⟨_,_,found,found,fun _ _ _ => by simp [sourceEntries, Mettapedia.Languages.HOLLight.SourceSubstitution.typeAction_nil],rfl⟩
      (ih (fun k hk => bounds k (by simp [hk])))

/-- The native type and term sweeps both succeed for every checked graph,
valid source type-map, and ordered list of closed root handles. The result
retains a healthy graph and exact semantic type evidence for every root. -/
theorem substituteTypes_total_of_healthy (health : Healthy g) (keys : checkTypeKeys g = true)
    (closed : roots.all (closedB g) = true) (valid : validTypeMap g es = true) :
    ∃ out result, substituteTypes g es roots = some (out,result) ∧ Interns g out ∧ Healthy out ∧ checkTypeKeys out = true ∧
      List.Forall₂ (RootTypeImage g out es) roots result := by
  have older := health.prior
  have bounds : ∀ i ∈ roots, i < g.terms.size := by
    intro i member
    obtain ⟨_,atI,_⟩ := (Option.any_eq_true ..).mp (List.all_eq_true.mp closed i member)
    exact (Array.getElem?_eq_some_iff.mp atI).1
  by_cases empty : es = []
  · subst es; exact ⟨g,roots,by simp [substituteTypes,closed,validTypeMap,guard],.refl,health,keys,identity_roots g roots bounds⟩
  · have nonempty : es.isEmpty = false := List.isEmpty_eq_false_iff.mpr empty
    have maskExists := (HOLNativeReachable.compute_accepts_iff g.terms.size (termChildren g) roots).mpr
      ⟨(· < g.terms.size),fun i hi => ⟨bounds i hi,bounds i hi⟩,fun i hi j child =>
        ⟨older i j child,lt_trans (older i j child) hi⟩⟩
    obtain ⟨live,mask⟩ := Option.isSome_iff_exists.mp maskExists
    have actual : termMask g roots = some live := mask
    obtain ⟨keep,typeKeep⟩ := typeMask_total (live := live) health keys
    obtain ⟨m,typesRan,full,typeOK⟩ := types_total health keys es valid typeKeep
    obtain ⟨out,ids,termsRan,sweep⟩ := terms_total health keys typeOK full actual typeKeep
    obtain ⟨result,got,aligned⟩ := result_total roots sweep bounds (HOLNativeReachable.compute_spec mask).2.1
    have outKeys : checkTypeKeys out = true := by
      simpa only [checkTypeKeys,sweep.sameTypes,← sweep.growth.grows.ops] using typeOK.keys
    exact ⟨out,result,by simp [substituteTypes,guard,closed,valid,nonempty,actual,typeKeep,typesRan,termsRan,got],
      m.interned.trans sweep.growth,sweep.healthy,outKeys,aligned⟩

theorem substituteTypes_total (checked : checkTerms g = some summaries)
    (closed : roots.all (closedB g) = true) (valid : validTypeMap g es = true) :
    ∃ out result, substituteTypes g es roots = some (out,result) ∧ Interns g out ∧ Healthy out ∧
      List.Forall₂ (RootTypeImage g out es) roots result := by
  obtain ⟨_,guarded,_⟩ := Option.bind_eq_some_iff.mp checked
  have keys := (Bool.and_eq_true_iff.mp (SummaryChecker.guard_true guarded)).1
  obtain ⟨out,rs,fired,grew,ok,_,images⟩ := substituteTypes_total_of_healthy (checked_healthy checked).1 keys closed valid
  exact ⟨out,rs,fired,grew,ok,images⟩

theorem accepts_iff (checked : checkTerms g = some summaries) :
    (substituteTypes g es roots).isSome = true ↔ roots.all (closedB g) = true ∧ validTypeMap g es = true := by
  constructor
  · intro yes
    obtain ⟨_,ran⟩ := Option.isSome_iff_exists.mp yes
    obtain ⟨_,a,rest⟩ := Option.bind_eq_some_iff.mp ran
    obtain ⟨_,b,_⟩ := Option.bind_eq_some_iff.mp rest
    exact ⟨SummaryChecker.guard_true a,SummaryChecker.guard_true b⟩
  · rintro ⟨closed,valid⟩
    obtain ⟨out,rs,ran,_⟩ := substituteTypes_total checked closed valid
    exact Option.isSome_iff_exists.mpr ⟨(out,rs),ran⟩

open Mettapedia.Languages.HOLLight
/-- Construct the native source-rule crossing first; its semantics is then
valid in every receiving interpretation decoding its resulting type bank. -/
theorem fire_instType_total (ops : BindingOps) (allowed : Array Id) (p : Parts)
    (checked : checkTerms g = some summaries)
    (closed : (p.conclusion :: p.hypotheses).all (closedB g) = true) (valid : validTypeMap g es = true) :
    ∃ out result, fireWith ops allowed g (.instType es) [p] = some (out,result) ∧ Interns g out ∧ Healthy out ∧
      ∀ (w : Symbols) (th : Theorem), DecodesTypes w out → Represents w g allowed p th → LiveParts w g allowed p →
        ∃ theoremOut, (InferenceRequest.instType (sourceEntries w.type es) th).check = some theoremOut ∧
          Represents w out allowed result theoremOut := by
  obtain ⟨out,rs,ran,growth,healthy,images⟩ := substituteTypes_total checked closed valid
  cases rs with
  | nil => cases images
  | cons c hs =>
    have fired : fireWith ops allowed g (.instType es) [p] = some (out,⟨hs,c,p.grants⟩) :=
      Option.bind_eq_some_iff.mpr ⟨_,ran,rfl⟩
    exact ⟨_,_,fired,growth,healthy,fun w th dec old live =>
      (instType_refines ops dec old live fired).2⟩

end Mettapedia.Logic.TierZero.Adequacy.HOLNativeTypeTotal

