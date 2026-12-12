module

public import Mettapedia.Logic.TierZero.Adequacy.HOLNativeCheckedHealth
public import Mettapedia.Logic.TierZero.Adequacy.HOLNativeTermSubstMeaning
public import Mettapedia.Logic.TierZero.Adequacy.HOLNativeCompletenessEquality

/-! # Totality of graph-native ordinary HOL term instantiation

The topological rewrite preserves the exact physical result type and required
binder depth at each mapped address. Existing constructor hits and fresh
allocations are both covered. The hypotheses are input validations only.
-/

@[expose] public section

namespace Mettapedia.Logic.TierZero.Adequacy.HOLNativeCompleteness.Ordinary
open HOLNativeTermGraph HOLNativeInference

/-- Interning an existing canonical type returns its original address. -/
theorem reuseType (c : Canonical g) (read : g.types[i]? = some k) : putType g k = (g,i) := by
  cases hit : g.types.findIdx? (fun y => decide (y = k)) with
  | none =>
    have absent := (Array.findIdx?_eq_none_iff.mp hit) k (Array.mem_of_getElem? read)
    simp at absent
  | some j =>
    obtain ⟨ji,eq,_⟩ := Array.findIdx?_eq_some_iff_getElem.mp hit
    have old := (Array.getElem?_eq_some_iff.mp read)
    obtain ⟨ii,oldEq⟩ := old
    have same : j = i := by
      have left : g.types.toList[j]? = some k := by simpa using
        (Array.getElem?_eq_some_iff.mpr ⟨ji,of_decide_eq_true eq⟩ : g.types[j]? = some k)
      have right : g.types.toList[i]? = some k := by simpa using read
      obtain ⟨lj,hj⟩ := List.getElem?_eq_some_iff.mp left
      obtain ⟨li,hi⟩ := List.getElem?_eq_some_iff.mp right
      rcases Nat.lt_trichotomy j i with lt | got | gt
      · exact False.elim (c.types.rel_getElem_of_lt lj li lt (hj.trans hi.symm))
      · exact got
      · exact False.elim (c.types.rel_getElem_of_lt li lj gt (hi.trans hj.symm))
    subst j; simp [putType,intern,internBy,hit]

private theorem replacement {g : Graph} {es : Maplets} (valid : validTermMap g es = true)
    {n : Mettapedia.Languages.OpenTheory.Name} {ty id : Id} (found : firstTerm g es n ty = some id) :
    ∃ node, g.terms[id]? = some node ∧ node.ty = ty ∧ node.need = 0 := by
  induction es with
  | nil => simp [firstTerm] at found
  | cons pair es ih =>
    obtain ⟨v,k⟩ := pair
    obtain ⟨head,more⟩ := Bool.and_eq_true_iff.mp valid
    cases rk : g.terms[k]? with
    | none => simp [rk] at head
    | some node =>
      obtain ⟨key,kt,needed⟩ := node
      cases key <;> simp [rk] at head
      case free keyName keyTy =>
        cases needed with
        | succ m => simp at head
        | zero =>
          cases rv : g.terms[v]? with
          | none => simp [rv] at head
          | some val =>
            have ⟨⟨kty,tyval⟩,shut⟩ : (keyTy = kt ∧ kt = val.ty) ∧ val.need = 0 := by
              simpa [rk,rv,Bool.and_eq_true_iff] using head
            by_cases matchKey : keyName = n ∧ keyTy = ty
            · have same : v = id := by simpa [firstTerm,rk,guard,matchKey] using found
              subst id
              exact ⟨val,rv,tyval.symm.trans (kty.symm.trans matchKey.2),shut⟩
            · apply ih more
              simpa [firstTerm,rk,guard,matchKey] using found

private structure Sweep (src : Graph) (count : Nat) (out : Graph) (ids : Array Id) : Prop where
  size : ids.size = count
  healthy : Healthy out
  grew : Interns src out
  refs : ∀ (i j : Id) (r : TermNode), ids[i]? = some j → src.terms[i]? = some r →
    ∃ v, out.terms[j]? = some v ∧ v.ty = r.ty ∧ v.need = r.need

private theorem Sweep.push (old : Sweep src pc cur ids) (read : src.terms[pc]? = some row)
    (healthy : Healthy out) (grew : Interns cur out) {j : Id} (found : out.terms[j]? = some v)
    (ty : v.ty = row.ty) (depth : v.need = row.need) : Sweep src (pc+1) out (ids.push j) := by
  refine ⟨by simp [old.size],healthy,old.grew.trans grew,?_⟩
  intro i res r hit atOld
  by_cases last : i = pc
  · subst i
    have same : j = res := by simpa [← old.size] using hit
    cases same
    cases Option.some.inj (read.symm.trans atOld)
    exact ⟨v,found,ty,depth⟩
  · have ne : i ≠ ids.size := by simpa [old.size] using last
    obtain ⟨value,atResult,e1,e2⟩ := old.refs i res r (by simpa [Array.getElem?_push,ne] using hit) atOld
    exact ⟨value,grew.grows.terms atResult,e1,e2⟩

private structure Output (cur : Graph) (n : TermNode) where
  graph : Graph
  id : Id
  healthy : Healthy graph
  grew : Interns cur graph
  row : TermNode
  read : graph.terms[id]? = some row
  type : row.ty = n.ty
  depth : row.need = n.need

private def keep (healthy : Healthy cur) {n : TermNode} (i : Id) (read : cur.terms[i]? = some n) :
    Output cur n := ⟨cur,i,healthy,.refl,n,read,rfl,rfl⟩

private theorem produce {g cur : Graph} {es : Maplets} (valid : validTermMap g es = true)
    (health : Healthy g) (prior : ∀ i j, j ∈ termChildren g i → j < i)
    (ledger : Sweep g pc cur ids) {n : TermNode} (atRow : g.terms[pc]? = some n)
    (domLive : ∀ d b, n.key = .lam d b → d < g.types.size) :
    ∃ v : Output cur n, rewriteNode g cur some es ids pc n = some (v.graph,v.id) := by
  have ext := ledger.grew.grows
  have shape := health.rows _ _ atRow
  cases shape with
  | const c ty live =>
    exact ⟨keep ledger.healthy pc (ext.terms atRow),by simp [rewriteNode,keep]⟩
  | bound i ty live =>
    exact ⟨keep ledger.healthy pc (ext.terms atRow),by simp [rewriteNode,keep]⟩
  | free name ty live =>
    cases choose : firstTerm g es name ty with
    | none => exact ⟨keep ledger.healthy pc (ext.terms atRow),by simp [rewriteNode,keep,choose]⟩
    | some v =>
      obtain ⟨rn,atR,t,d⟩ := replacement valid choose
      exact ⟨⟨cur,v,ledger.healthy,.refl,rn,ext.terms atR,t,d⟩,by simp [rewriteNode,choose]⟩
  | @app f a fr ar dom cod frow arow fnType domain live =>
    have lf : f < ids.size := ledger.size ▸ prior pc f (by simp [termChildren,atRow])
    have la : a < ids.size := ledger.size ▸ prior pc a (by simp [termChildren,atRow])
    let fi := ids[f]; let ai := ids[a]
    have rf : ids[f]? = some fi := Array.getElem?_eq_getElem lf
    have ra : ids[a]? = some ai := Array.getElem?_eq_getElem la
    by_cases same : f = fi ∧ a = ai
    · refine ⟨keep ledger.healthy pc (ext.terms atRow),?_⟩
      exact Option.bind_eq_some_iff.mpr ⟨fi,rf,Option.bind_eq_some_iff.mpr ⟨ai,ra,by simp [same,keep]⟩⟩
    · obtain ⟨F,haveF,ft,fd⟩ := ledger.refs f fi fr rf frow
      obtain ⟨A,haveA,at',ad⟩ := ledger.refs a ai ar ra arow
      have ft' : cur.types[F.ty]? = some (.op cur.ops.fnOp [dom,cod]) := by
        simpa [ft,←ext.ops] using ext.types fnType
      have dom' : dom = A.ty := domain.trans at'.symm
      let node : TermNode := ⟨.app fi ai,cod,max F.need A.need⟩
      have licensed : Annotated cur node := .app fi ai dom cod haveF haveA ft' dom'
        (lt_of_lt_of_le live ext.types_size_le)
      let w := writeNode ledger.healthy node licensed
      have app : appCode cur fi ai = some (w.graph,w.id) := by
        simp [appCode,haveF,haveA,ft',guard,dom',w,writeNode,node]
      refine ⟨⟨w.graph,w.id,w.healthy,.termRow .refl node,node,w.read,rfl,by simp [node,fd,ad]⟩,?_⟩
      simp [rewriteNode,rf,ra,same,app]
  | @lam dom b ty br child fnType =>
    have lb : b < ids.size := ledger.size ▸ prior pc b (by simp [termChildren,atRow])
    let bi := ids[b]
    have rb : ids[b]? = some bi := Array.getElem?_eq_getElem lb
    by_cases unmodified : bi = b
    · exact ⟨keep ledger.healthy pc (ext.terms atRow),by simp [rewriteNode,rb,keep,unmodified]⟩
    · obtain ⟨B,currentB,bt,bd⟩ := ledger.refs b bi br rb child
      have fn : cur.types[ty]? = some (.op cur.ops.fnOp [dom,B.ty]) := by
        simpa [bt,←ext.ops] using ext.types fnType
      have dLive := lt_of_lt_of_le (domLive dom b rfl) ext.types_size_le
      have bLive : B.ty < cur.types.size := type_live (ledger.healthy.rows bi B currentB)
      have arr : mkArrow cur dom B.ty = some (cur,ty) := by
        simp [mkArrow,mkType,typeKeyOK,dLive,bLive,ledger.healthy.different,reuseType ledger.healthy.canonical fn]
      let node : TermNode := ⟨.lam dom bi,ty,B.need-1⟩
      have licensed : Annotated cur node := .lam dom bi ty currentB fn
      let w := writeNode ledger.healthy node licensed
      have lam : lambdaCode cur dom bi = some (w.graph,w.id) := by
        simp [lambdaCode,currentB,arr,w,writeNode,node]
      refine ⟨⟨w.graph,w.id,w.healthy,.termRow .refl node,node,w.read,rfl,by simp [node,bd]⟩,?_⟩
      simp [rewriteNode,rb,unmodified,lam]

abbrev DomainsOn (g : Graph) (mask : Array Bool) : Prop :=
  ∀ i node, HOLNativeReachable.Seen mask i → g.terms[i]? = some node → ∀ d b, node.key = .lam d b → d < g.types.size

private theorem row_total {g cur : Graph} {valid : Maplets} (map : validTermMap g valid = true)
    (healthy : Healthy g) (older : ∀ i j, j ∈ termChildren g i → j < i)
    (mask : Array Bool) (domains : DomainsOn g mask) (ledger : Sweep g pc cur ids) {n : TermNode} (read : g.terms[pc]? = some n) :
    ∃ out updated, rewriteRow g some valid mask (cur,ids) n = some (out,updated) ∧ Sweep g (pc+1) out updated := by
  by_cases active : mask[pc]?.getD false = true
  · obtain ⟨v,r⟩ := produce map healthy older ledger read (domains pc _ active read)
    exact ⟨v.graph,ids.push v.id,by simp [rewriteRow,ledger.size,active,r],
      ledger.push read v.healthy v.grew v.read v.type v.depth⟩
  · have off : mask[pc]?.getD false = false := Bool.eq_false_iff.mpr active
    exact ⟨cur,ids.push pc,by simp [rewriteRow,ledger.size,off],
      ledger.push read ledger.healthy .refl (ledger.grew.grows.terms read) rfl rfl⟩

/-- Existence induction for the actual array fold; each input row must
produce its own successful next state from the prefix invariant. -/
theorem fold_total {α β : Type} (f : α → β → Option α) (rows : List β)
    (P : Nat → α → Prop) (pc : Nat) (s : α) (start : P pc s)
    (step : ∀ n row before, rows[n]? = some row → P (pc+n) before →
      ∃ after, f before row = some after ∧ P (pc+n+1) after) :
    ∃ out, rows.foldlM f s = some out ∧ P (pc+rows.length) out := by
  induction rows generalizing pc s with
  | nil => exact ⟨s,rfl,by simpa using start⟩
  | cons r rs ih =>
    obtain ⟨mid,head,invariant⟩ := step 0 r s rfl (by simpa using start)
    obtain ⟨final,tail,good⟩ := ih (pc+1) mid (by simpa using invariant) (by
      intro i row before read subset
      have advance := step (i+1) row before (by simpa using read)
        (by simpa [Nat.add_comm,Nat.add_left_comm,Nat.add_assoc] using subset)
      simpa [Nat.add_comm,Nat.add_left_comm,Nat.add_assoc] using advance)
    exact ⟨final,Option.bind_eq_some_iff.mpr ⟨mid,head,tail⟩,
      by simpa [Nat.add_comm,Nat.add_left_comm,Nat.add_assoc] using good⟩

private theorem rewrite_total (g : Graph) (mask : Array Bool) (valid : validTermMap g es = true)
    (healthy : Healthy g) (domains : DomainsOn g mask) (older : ∀ i j, j ∈ termChildren g i → j < i) :
    ∃ out ids, rewriteTerms g g some es mask = some (out,ids) ∧ Sweep g g.terms.size out ids := by
  let f := rewriteRow g some es mask
  obtain ⟨⟨out,ids⟩,ran,ledger⟩ := fold_total f g.terms.toList
    (fun n st => Sweep g n st.1 st.2) 0 (g,#[]) ⟨rfl,healthy,.refl,by intro i j r h; simp at h⟩ (by
      rintro n row ⟨cur,ids⟩ read invariant
      obtain ⟨next,updated,action,after⟩ := row_total valid healthy older mask domains
        (by simpa using invariant : Sweep g n cur ids) (by simpa using read : g.terms[n]? = some row)
      exact ⟨(next,updated),action,by simpa using after⟩)
  exact ⟨out,ids,by simpa [rewriteTerms,f] using ran,by simpa using ledger⟩

/-- Each ordered output occurrence has precisely the source type and loose
binder requirement, including empty and repeated root lists. -/
abbrev SameStamp (src out : Graph) (i j : Id) : Prop :=
  ∃ (old new : TermNode), src.terms[i]? = some old ∧ out.terms[j]? = some new ∧
    new.ty = old.ty ∧ new.need = old.need

private theorem gather_total {g out : Graph} (roots : List Id) (ledger : Sweep g g.terms.size out ids)
    (bounds : ∀ i ∈ roots, i < g.terms.size) :
    ∃ result, references ids roots = some result ∧ List.Forall₂ (SameStamp g out) roots result := by
  induction roots with
  | nil => exact ⟨[],rfl,.nil⟩
  | cons i rest ih =>
    have li := bounds i (by simp)
    have le : i < ids.size := ledger.size ▸ li
    let j := ids[i]
    have read : ids[i]? = some j := Array.getElem?_eq_getElem le
    have old := Array.getElem?_eq_getElem (xs := g.terms) li
    obtain ⟨new,found,ty,need⟩ := ledger.refs i j _ read old
    obtain ⟨rs,tail,aligned⟩ := ih (fun k hk => bounds k (by simp [hk]))
    exact ⟨j::rs,by unfold references at tail; simp [references,List.mapM_cons,read,tail],
      .cons ⟨_,new,old,found,ty,need⟩ aligned⟩

private theorem same_inputs (g : Graph) (roots : List Id) (bounds : ∀ i ∈ roots, i < g.terms.size) :
    List.Forall₂ (SameStamp g g) roots roots := by
  induction roots with
  | nil => constructor
  | cons i rest ih =>
    have old := Array.getElem?_eq_getElem (xs := g.terms) (bounds i (by simp))
    exact .cons ⟨_,_,old,old,rfl,rfl⟩ (ih (fun k hk => bounds k (by simp [hk])))

/-- Constructor-level totality needs domain type addresses only for lambdas
reachable from the submitted roots. Other entries in the type bank are irrelevant. -/
theorem substituteTerms_on (healthy : Healthy g) (domains : ∀ mask, termMask g roots = some mask → DomainsOn g mask)
    (closed : roots.all (closedB g) = true) (valid : validTermMap g es = true) :
    ∃ out result, substituteTerms g es roots = some (out,result) ∧ Interns g out ∧ Healthy out ∧
      List.Forall₂ (SameStamp g out) roots result := by
  have older := healthy.prior
  have within : ∀ i ∈ roots, i < g.terms.size := by
    intro i member
    obtain ⟨n,read,_⟩ := (Option.any_eq_true ..).mp (List.all_eq_true.mp closed i member)
    exact (Array.getElem?_eq_some_iff.mp read).1
  by_cases empty : es = []
  · subst es
    exact ⟨g,roots,by simp [substituteTerms,closed,validTermMap,guard],.refl,healthy,same_inputs _ _ within⟩
  · have nonempty : es.isEmpty = false := List.isEmpty_eq_false_iff.mpr empty
    have reach := (HOLNativeReachable.compute_accepts_iff g.terms.size (termChildren g) roots).mpr
      ⟨(· < g.terms.size),fun i hi => ⟨within i hi,within i hi⟩,fun i li j hj => ⟨older i j hj,lt_trans (older i j hj) li⟩⟩
    obtain ⟨keep,mask⟩ := Option.isSome_iff_exists.mp reach
    have exactMask : termMask g roots = some keep := mask
    obtain ⟨out,ids,ran,invariant⟩ := rewrite_total g keep valid healthy (domains keep exactMask) older
    obtain ⟨result,got,aligned⟩ := gather_total roots invariant within
    exact ⟨out,result,by simp [substituteTerms,guard,closed,valid,nonempty,exactMask,ran,got],
      invariant.grew,invariant.healthy,aligned⟩

/-- Every ordinary instance meeting the native input guards executes
successfully on an admitted bank. No output graph or firing is assumed. -/
theorem substituteTerms_total (checked : checkTerms g = some summaries)
    (closed : roots.all (closedB g) = true) (valid : validTermMap g es = true) :
    ∃ out result, substituteTerms g es roots = some (out,result) ∧ Interns g out ∧ Healthy out ∧
      List.Forall₂ (SameStamp g out) roots result := by
  have health := (checked_healthy checked).1
  apply substituteTerms_on health _ closed valid
  intro mask _ i node _ read d b key
  obtain ⟨k,ty,n⟩ := node
  change k = .lam d b at key
  subst k
  cases health.rows _ _ read with
  | lam d b ty child fn =>
    have below := (checkTerms_spec checked).2.1 _ _ _ fn d (by simp)
    exact lt_trans below (Array.getElem?_eq_some_iff.mp fn).1

theorem accepts_iff (checked : checkTerms g = some summaries) :
    (substituteTerms g es roots).isSome = true ↔ roots.all (closedB g) = true ∧ validTermMap g es = true := by
  constructor
  · intro yes
    obtain ⟨pair,ran⟩ := Option.isSome_iff_exists.mp yes
    obtain ⟨_,a,rest⟩ := Option.bind_eq_some_iff.mp ran
    obtain ⟨_,b,_⟩ := Option.bind_eq_some_iff.mp rest
    exact ⟨SummaryChecker.guard_true a,SummaryChecker.guard_true b⟩
  · rintro ⟨closed,valid⟩
    obtain ⟨out,rs,ran,_⟩ := substituteTerms_total checked closed valid
    exact Option.isSome_iff_exists.mpr ⟨(out,rs),ran⟩

/-- A scoped graph read supplies all loose slots actually recorded in a
healthy term. At the empty scope its cached depth is therefore zero. -/
theorem located_depth (h : Healthy g) (located : Located τ κ g ctx i t) :
    ∃ node, g.terms[i]? = some node ∧ node.need ≤ ctx.length := by
  induction located with
  | const row live | free row live =>
    obtain ⟨node,seen,key⟩ := Option.map_eq_some_iff.mp row
    refine ⟨node,seen,?_⟩
    cases h.rows _ _ seen <;> simp_all
  | bound row slot =>
    obtain ⟨node,seen,key⟩ := Option.map_eq_some_iff.mp row
    have length := (List.getElem?_eq_some_iff.mp slot).1
    refine ⟨node,seen,?_⟩
    cases h.rows _ _ seen <;> simp_all; omega
  | app row _ _ ihf iha =>
    obtain ⟨f,rf,df⟩ := ihf; obtain ⟨a,ra,da⟩ := iha
    obtain ⟨node,seen,key⟩ := Option.map_eq_some_iff.mp row
    refine ⟨node,seen,?_⟩
    cases h.rows _ _ seen <;> simp_all
  | lam row live _ ih =>
    obtain ⟨b,rb,db⟩ := ih
    obtain ⟨node,seen,key⟩ := Option.map_eq_some_iff.mp row
    refine ⟨node,seen,?_⟩
    cases h.rows _ _ seen <;> simp_all

theorem located_closed (healthy : Healthy g) (located : Located τ κ g [] i t) :
    closedB g i = true := by
  obtain ⟨n,read,depth⟩ := located_depth healthy located
  have zero : n.need = 0 := by simpa using depth
  simp [closedB,read,zero]

open Mettapedia.Languages.OpenTheory Mettapedia.Languages.HOLLight

/-- An independently typed source maplet cannot be rejected for its native
key or replacement when those operands are resident in a checked bank. -/
theorem maplets_valid (checked : checkTerms g = some summaries) (operators : Id → TypeOp)
    (model : TypeModel g operators τ) (arrow : operators g.ops.fnOp = TypeOp.function)
    (faithful : FaithfulTypes g τ) (maps : TermInstantiation.MapletsAt g τ κ es entries) :
    validTermMap g es = true := by
  have healthy := (checked_healthy checked).1
  induction maps with
  | nil => rfl
  | cons key live value sameType rest ih =>
    obtain ⟨n,read,depth⟩ := located_depth healthy value
    have closed := located_closed healthy value
    obtain ⟨t,physical,inferred⟩ := checkTerms_closed checked read closed operators τ κ model arrow
    have exactTerm := physical.raw.unique value.raw
    rw [exactTerm] at inferred
    have tyEq := Option.some.inj (inferred.symm.trans (by exact CheckedSourceTerm.canonical _ |>.checked))
    have same := faithful _ _ (type_live (healthy.rows _ _ read)) live (tyEq.trans sameType)
    have zero : n.need = 0 := by simpa using depth
    simpa [validTermMap,key,read,zero,same] using ih

theorem accepts_source_iff (checked : checkTerms g = some summaries) (operators : Id → TypeOp)
    (model : TypeModel g operators τ) (arrow : operators g.ops.fnOp = TypeOp.function)
    (faithful : FaithfulTypes g τ) (κ : Id → Const) :
    (substituteTerms g es roots).isSome = true ↔
      (∀ i ∈ roots, ∃ t : CanonicalTerm, Located τ κ g [] i t.term) ∧
      ∃ entries, TermInstantiation.MapletsAt g τ κ es entries := by
  rw [accepts_iff checked]
  constructor
  · rintro ⟨closed,valid⟩
    refine ⟨?_,TermInstantiation.readMaplets checked operators model arrow valid⟩
    intro i member
    have good := List.all_eq_true.mp closed i member
    obtain ⟨node,atI,_⟩ := (Option.any_eq_true ..).mp good
    obtain ⟨t,l,infer⟩ := checkTerms_closed checked atI good operators τ κ model arrow
    exact ⟨⟨t,τ node.ty,infer⟩,l⟩
  · rintro ⟨rootsOK,entries,maps⟩
    refine ⟨List.all_eq_true.mpr (fun i hi => ?_),maplets_valid checked operators model arrow faithful maps⟩
    obtain ⟨_,l⟩ := rootsOK i hi
    exact located_closed (checked_healthy checked).1 l

/-- A represented source premise and resident source maplets suffice to
construct the actual native INST occurrence and identify its whole HOL result.
No native firing or source-checker conclusion is supplied as a hypothesis. -/
theorem source_inst_total {w : Symbols} {p : Parts} {th : Theorem} (ops : BindingOps)
    (allowed : Array Id) (checked : checkTerms g = some summaries)
    (model : TypeModel g w.operator w.type) (arrow : w.operator g.ops.fnOp = TypeOp.function)
    (faithful : FaithfulTypes g w.type)
    (maps : TermInstantiation.MapletsAt g w.type w.constant es entries)
    (inputs : ∀ i ∈ p.conclusion :: p.hypotheses, ∃ t : CanonicalTerm, Located w.type w.constant g [] i t.term)
    (grants : ∀ k ∈ p.grants, ∀ i, allowed[k]? = some i → closedB g i = true)
    (premise : Represents w g allowed p th) :
    ∃ out result theoremOut, fireWith ops allowed g (.inst es) [p] = some (out,result) ∧
      (InferenceRequest.inst entries th).check = some theoremOut ∧ Interns g out ∧ Healthy out ∧
      Represents w out allowed result theoremOut := by
  have valid := maplets_valid checked w.operator model arrow faithful maps
  have closed : (p.conclusion :: p.hypotheses).all (closedB g) = true := List.all_eq_true.mpr (by
    intro i hi; obtain ⟨_,located⟩ := inputs i hi; exact located_closed (checked_healthy checked).1 located)
  obtain ⟨out,roots,ran,grew,healthy,pairs⟩ := substituteTerms_total checked closed valid
  cases roots with
  | nil => cases pairs
  | cons c hs =>
    have native : fireWith ops allowed g (.inst es) [p] = some (out,⟨hs,c,p.grants⟩) :=
      Option.bind_eq_some_iff.mpr ⟨_,ran,rfl⟩
    obtain ⟨th',verified,_,meaning⟩ := TermInstantiation.fire_inst_with_maplets ops allowed checked model arrow
      maps faithful grants premise native
    exact ⟨_,_,th',native,verified,grew,healthy,meaning⟩

end Mettapedia.Logic.TierZero.Adequacy.HOLNativeCompleteness.Ordinary

