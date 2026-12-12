module

public import Mettapedia.Logic.TierZero.Adequacy.HOLNativeCompletenessStore

/-! # Constructing native HOL equalities from resident operands -/

@[expose] public section

set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace Mettapedia.Logic.TierZero.Adequacy.HOLNativeCompleteness
open HOLNativeTermGraph

structure Closed (g : Graph) (i ty : Id) where
  key : TermKey
  row : g.terms[i]? = some ⟨key,ty,0⟩

def Closed.later {g h : Graph} {i ty : Id} (t : Closed g i ty) (e : Extends g h) :
    Closed h i ty := ⟨t.key, e.terms t.row⟩

theorem Closed.live {g : Graph} {i ty : Id} (x : Closed g i ty) (h : Healthy g) :
    ty < g.types.size := type_live (h.rows _ _ x.row)

theorem TypeWrite.live {g : Graph} {k : TyKey} (t : TypeWrite g k) : t.id < t.graph.types.size :=
  (Array.getElem?_eq_some_iff.mp t.read).1

def arrow {g : Graph} (h : Healthy g) (a b : Id) := writeType h (.op g.ops.fnOp [a,b])

theorem arrow_run {g : Graph} (h : Healthy g) (a b : Id) (ha : a < g.types.size) (hb : b < g.types.size) :
    mkArrow g a b = some ((arrow h a b).graph,(arrow h a b).id) := by
  simp [mkArrow,mkType,typeKeyOK,ha,hb,h.different,arrow,writeType]

def closedConst {g : Graph} (h : Healthy g) (c ty : Id) (live : ty < g.types.size) :=
  writeNode h ⟨.const c ty,ty,0⟩ (.const c ty live)

theorem closedConst_run {g : Graph} (h : Healthy g) (c ty : Id) (live : ty < g.types.size) :
    mkConst g c ty = some ((closedConst h c ty live).graph,(closedConst h c ty live).id) := by
  simp [mkConst,live,closedConst,writeNode,guard]

def closedApp {g : Graph} (h : Healthy g) {f a ft dom cod : Id}
    (fn : Closed g f ft) (arg : Closed g a dom)
    (fnRow : g.types[ft]? = some (.op g.ops.fnOp [dom,cod])) (codLive : cod < g.types.size) :
    NodeWrite g ⟨.app f a,cod,0⟩ :=
  writeNode h _ (.app f a dom cod fn.row arg.row fnRow rfl codLive)

theorem closedApp_run {g : Graph} (h : Healthy g) {f a ft dom cod : Id}
    (fn : Closed g f ft) (arg : Closed g a dom)
    (fnRow : g.types[ft]? = some (.op g.ops.fnOp [dom,cod])) (codLive : cod < g.types.size) :
    let w := closedApp h fn arg fnRow codLive
    mkApp g f a = some (w.graph,w.id) := by
  simp [mkApp,appCode,closedB,fn.row,arg.row,fnRow,guard,closedApp,writeNode]

structure Equation (g : Graph) (i j k : Id) where
  ty : Id
  boolTy : Id
  midTy : Id
  eqTy : Id
  head : Id
  half : Id
  left : Closed g i ty
  right : Closed g j ty
  boolean : g.types[boolTy]? = some (.op g.ops.boolOp [])
  middle : g.types[midTy]? = some (.op g.ops.fnOp [ty,boolTy])
  outer : g.types[eqTy]? = some (.op g.ops.fnOp [ty,midTy])
  symbol : g.terms[head]? = some ⟨.const g.ops.eqConst eqTy,eqTy,0⟩
  first : g.terms[half]? = some ⟨.app head i,midTy,0⟩
  root : g.terms[k]? = some ⟨.app half j,boolTy,0⟩

def Equation.later {g h : Graph} {i j k : Id} (q : Equation g i j k) (e : Extends g h) :
    Equation h i j k :=
  {q with
   left := q.left.later e, right := q.right.later e
   boolean := by simpa [e.ops] using e.types q.boolean
   middle := by simpa [e.ops] using e.types q.middle
   outer := by simpa [e.ops] using e.types q.outer
   symbol := by simpa [e.ops] using e.terms q.symbol
   first := e.terms q.first, root := e.terms q.root}

theorem Equation.recognized {g : Graph} {i j k : Id} (q : Equation g i j k) :
    destEq? g k = some (i,j) := by
  simp [destEq?,q.root,q.first,q.symbol,q.outer,q.middle,q.boolean,q.left.row,q.right.row,guard]

structure EquationWrite (g : Graph) (i j : Id) where
  graph : Graph
  id : Id
  healthy : Healthy graph
  grows : Extends g graph
  run : mkEq g i j = some (graph,id)
  equation : Equation graph i j id

private theorem allocateBool {g : Graph} (h : Healthy g) :
    ∃ out i, boolTy g = (out,i) ∧ Healthy out ∧ Extends g out ∧ out.types[i]? = some (.op out.ops.boolOp []) := by
  let w := writeType h (.op g.ops.boolOp [])
  exact ⟨w.graph,w.id,rfl,w.healthy,w.grows,by simpa [← w.grows.ops] using w.read⟩

private theorem allocateArrow {g : Graph} (h : Healthy g) {a b : Id} (l : a < g.types.size) (r : b < g.types.size) :
    ∃ out i, mkArrow g a b = some (out,i) ∧ Healthy out ∧ Extends g out ∧
      out.types[i]? = some (.op out.ops.fnOp [a,b]) := by
  let w := arrow h a b
  exact ⟨w.graph,w.id,arrow_run h a b l r,w.healthy,w.grows,by simpa [← w.grows.ops] using w.read⟩

private theorem allocateConst {g : Graph} (h : Healthy g) (c ty : Id) (l : ty < g.types.size) :
    ∃ out i, mkConst g c ty = some (out,i) ∧ Healthy out ∧ Extends g out ∧
      out.terms[i]? = some ⟨.const c ty,ty,0⟩ := by
  let w := closedConst h c ty l
  exact ⟨w.graph,w.id,closedConst_run h c ty l,w.healthy,w.grows,w.read⟩

private theorem allocateApp {g : Graph} (h : Healthy g) {f a ft dom cod : Id}
    (fn : Closed g f ft) (arg : Closed g a dom)
    (fnRow : g.types[ft]? = some (.op g.ops.fnOp [dom,cod])) (codLive : cod < g.types.size) :
    ∃ out i, mkApp g f a = some (out,i) ∧ Healthy out ∧ Extends g out ∧
      out.terms[i]? = some ⟨.app f a,cod,0⟩ := by
  let w := closedApp h fn arg fnRow codLive
  exact ⟨w.graph,w.id,closedApp_run h fn arg fnRow codLive,w.healthy,w.grows,w.read⟩

/-- Synthesize the complete checked equality spine. Existing keys may be reused
at every stage; correctness covers fresh allocation and every combination of hits. -/
theorem equality {g : Graph} (h : Healthy g) {i j ty : Id} (x : Closed g i ty) (y : Closed g j ty) :
    Nonempty (EquationWrite g i j) := by
  obtain ⟨gb,b,rb,hb,eb,kb⟩ := allocateBool h
  have t0 := lt_of_lt_of_le (x.live h) eb.types_size_le
  obtain ⟨gm,m,rm,hm,em,km⟩ := allocateArrow hb t0 (Array.getElem?_eq_some_iff.mp kb).1
  obtain ⟨gf,f,rf,hf,ef,kf⟩ := allocateArrow hm (lt_of_lt_of_le t0 em.types_size_le) (Array.getElem?_eq_some_iff.mp km).1
  obtain ⟨gc,c,rc,hc,ec,kc⟩ := allocateConst hf gf.ops.eqConst f (Array.getElem?_eq_some_iff.mp kf).1
  let pc := ((eb.trans em).trans ef).trans ec
  obtain ⟨gh,half,rh,hh,eh,kh⟩ := allocateApp hc (Closed.mk _ kc) (x.later pc)
    (by simpa [← ec.ops] using ec.types kf)
    (lt_of_lt_of_le (Array.getElem?_eq_some_iff.mp km).1 (ef.trans ec).types_size_le)
  let ph := pc.trans eh
  obtain ⟨gr,root,rr,hr,er,kr⟩ := allocateApp hh (Closed.mk _ kh) (y.later ph)
    (by simpa [← ((ef.trans ec).trans eh).ops] using ((ef.trans ec).trans eh).types km)
    (lt_of_lt_of_le (Array.getElem?_eq_some_iff.mp kb).1 (((em.trans ef).trans ec).trans eh).types_size_le)
  let ext := ph.trans er
  refine ⟨⟨gr,root,hr,ext,?_,⟨ty,b,m,f,c,half,x.later ext,y.later ext,?_,?_,?_,?_,er.terms kh,kr⟩⟩⟩
  · simp [mkEq,typeOf?,x.row,y.row,guard,rb,rm,rf,rc,rh,rr]
  · have extB := (((em.trans ef).trans ec).trans eh).trans er
    simpa [← extB.ops] using extB.types kb
  · have extM := ((ef.trans ec).trans eh).trans er
    simpa [← extM.ops] using extM.types km
  · have extF := (ec.trans eh).trans er
    simpa [← extF.ops] using extF.types kf
  · simpa [← ((ec.trans eh).trans er).ops] using (eh.trans er).terms kc

end Mettapedia.Logic.TierZero.Adequacy.HOLNativeCompleteness
