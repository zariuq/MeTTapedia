module

public import Mettapedia.Logic.TierZero.Adequacy.HOLNativeCompletenessTypes
public import Mettapedia.Languages.OpenTheory.CanonicalTyping

/-! # Emission of typed source terms into the executable native graph -/

@[expose] public section

set_option autoImplicit false
namespace Mettapedia.Logic.TierZero.Adequacy.HOLNativeCompleteness
open Mettapedia.Languages.OpenTheory HOLNativeTermGraph Compiler

/-- This judgment uses the source typing rules, a selected symbol vocabulary,
and the two distinguished arity checks of the receiver. There are no native term IDs in it. -/
inductive Formed (v : Vocabulary) (ops : Builtins) : List Ty → DBTerm → Ty → Prop
  | const {ctx c t k} (symbol : v.constants.findIdx? (Const.same · c) = some k)
      (ty : SourceType v ops t) : Formed v ops ctx (.const c t) t
  | free {ctx x} (ty : SourceType v ops x.ty) : Formed v ops ctx (.free x) x.ty
  | bound {ctx i t} (slot : ctx[i]? = some t) : Formed v ops ctx (.bound i) t
  | app {ctx fn x a b} (function : Formed v ops ctx fn (Ty.function a b)) (arg : Formed v ops ctx x a) :
      Formed v ops ctx (.app fn x) b
  | abs {ctx t body cod} (domain : SourceType v ops t) (inside : Formed v ops (t :: ctx) body cod) :
      Formed v ops ctx (.abs t body) (Ty.function t cod)

theorem Formed.typed {v ops ctx t ty} (f : Formed v ops ctx t ty) : t.inferType ctx = some ty := by
  induction f with
  | const | free => simp [DBTerm.inferType]
  | bound read => simpa [DBTerm.inferType] using read
  | app _ _ l r => exact DBTerm.inferType_app_eq_some_iff.mpr ⟨_,l,r⟩
  | abs _ _ r => exact DBTerm.inferType_abs_eq_some_iff.mpr ⟨_,r,rfl⟩

/-- Each constructor links its native node to its source subtree. Types and
symbols are identified by their source provenance and their actual graph rows. -/
inductive Reads (v : Vocabulary) (g : Graph) : List Id → Id → DBTerm → Prop
  | const {ctx i k d c t} (find : v.constants.findIdx? (Const.same · c) = some k)
      (r : keyAt? g i = some (.const k d)) (ty : TypeAt v g d t) : Reads v g ctx i (.const c t)
  | free {ctx i d x} (r : keyAt? g i = some (.free x.name d)) (ty : TypeAt v g d x.ty) :
      Reads v g ctx i (.free x)
  | bound {ctx i d n} (slot : ctx[n]? = some d) (r : keyAt? g i = some (.bound n d)) :
      Reads v g ctx i (.bound n)
  | app {ctx i f x ft at'} (r : keyAt? g i = some (.app f x)) (l : Reads v g ctx f ft)
      (a : Reads v g ctx x at') : Reads v g ctx i (.app ft at')
  | abs {ctx i d b ty t} (r : keyAt? g i = some (.lam d b)) (dom : TypeAt v g d ty)
      (body : Reads v g (d :: ctx) b t) : Reads v g ctx i (.abs ty t)

theorem Reads.later {v g h ctx i t} (r : Reads v g ctx i t) (e : Extends g h) : Reads v h ctx i t := by
  induction r with
  | const find row ty => exact .const find (e.key row) (ty.later e)
  | free row ty => exact .free (e.key row) (ty.later e)
  | bound s row => exact .bound s (e.key row)
  | app row _ _ l a => exact .app (e.key row) l a
  | abs row d _ b => exact .abs (e.key row) (d.later e) b

private theorem uniqueKey {g : Graph} (h : Canonical g) {x y : Id} {key : TermKey}
    (l : keyAt? g x = some key) (r : keyAt? g y = some key) : x = y := by
  let ks := g.terms.toList.map TermNode.key
  have a : ks[x]? = some key := by simpa [ks,keyAt?] using l
  have b : ks[y]? = some key := by simpa [ks,keyAt?] using r
  obtain ⟨lx,rx⟩ := List.getElem?_eq_some_iff.mp a
  obtain ⟨ly,ry⟩ := List.getElem?_eq_some_iff.mp b
  rcases Nat.lt_trichotomy x y with q | same | q
  · exact False.elim (h.terms.rel_getElem_of_lt lx ly q (rx.trans ry.symm))
  · exact same
  · exact False.elim (h.terms.rel_getElem_of_lt ly lx q (ry.trans rx.symm))

theorem Reads.unique {v g ctx i j t} (h : Canonical g) (l : Reads v g ctx i t) (r : Reads v g ctx j t) : i = j := by
  induction l generalizing j with
  | const find row ty =>
    cases r with | const other key t' =>
      cases Option.some.inj (find.symm.trans other)
      cases ty.unique h t'
      exact uniqueKey h row key
  | free row ty =>
    cases r with | free key t' =>
      cases ty.unique h t'
      exact uniqueKey h row key
  | bound slot row =>
    cases r with | bound slot' key =>
      cases Option.some.inj (slot.symm.trans slot')
      exact uniqueKey h row key
  | app row _ _ il ir =>
    cases r with | app key f x =>
      cases il f
      cases ir x
      exact uniqueKey h row key
  | abs row d _ ib =>
    cases r with | abs key d' body' =>
      cases d.unique h d'
      cases ib body'
      exact uniqueKey h row key

theorem TypesAt.index {v g is ts} (table : TypesAt v g is ts) {n : Nat} {t : Ty}
    (read : ts[n]? = some t) : ∃ i, is[n]? = some i ∧ TypeAt v g i t := by
  induction n generalizing is ts with
  | zero =>
    cases table with
    | nil => simp at read
    | cons hd tl => simp at read; subst t; exact ⟨_,rfl,hd⟩
  | succ n ih =>
    cases table with
    | nil => simp at read
    | cons hd tl => exact ih tl (by simpa using read)

theorem TypeAt.arrow {v g i a b} (found : v.operators.findIdx? (TypeOp.same · TypeOp.function) = some g.ops.fnOp)
    (t : TypeAt v g i (Ty.function a b)) :
    ∃ x y, g.types[i]? = some (.op g.ops.fnOp [x,y]) ∧ TypeAt v g x a ∧ TypeAt v g y b := by
  cases t with
  | op f row args =>
    cases Option.some.inj (f.symm.trans found)
    cases args with | cons a rest =>
      cases rest with | cons b tail =>
        cases tail
        exact ⟨_,_,row,a,b⟩

private theorem kread {g : Graph} {i : Id} {row : TermNode} (r : g.terms[i]? = some row) :
    keyAt? g i = some row.key := by simp [keyAt?,r]

theorem emitTerm_complete {v : Vocabulary} {ops : Builtins} {ctx : List Ty} {t : DBTerm} {ty : Ty}
    (wf : Formed v ops ctx t ty) (findFn : v.operators.findIdx? (TypeOp.same · TypeOp.function) = some ops.fnOp)
    {g : Graph} (healthy : Healthy g) (roles : g.ops = ops) {env : List Id} (envOk : TypesAt v g env ctx) :
    ∃ (i : Id) (out : Graph) (row : TermNode), (emitTerm v env t).run g = some (i,out) ∧ Healthy out ∧ Extends g out ∧
      out.terms[i]? = some row ∧ TypeAt v out row.ty ty ∧ row.need ≤ ctx.length ∧ Reads v out env i t := by
  induction wf generalizing g env with
  | @const ctx c t k find f =>
    obtain ⟨d,m,rd,hm,em,dty⟩ := emitType_complete f g healthy roles
    simp only [StateT.run] at rd
    let w := writeNode hm ⟨.const k d,d,0⟩ (.const k d dty.live)
    exact ⟨w.id,w.graph,_,by
      simp [emitTerm,StateT.run,bind,StateT.bind,fetch,issue,find,rd,mkConst,dty.live,guard,w,writeNode],
      w.healthy,em.trans w.grows,w.read,dty.later w.grows,Nat.zero_le _,.const find (kread w.read) (dty.later w.grows)⟩
  | @free ctx x f =>
    obtain ⟨d,m,rd,hm,em,dty⟩ := emitType_complete f g healthy roles
    simp only [StateT.run] at rd
    let w := writeNode hm ⟨.free x.name d,d,0⟩ (.free x.name d dty.live)
    exact ⟨w.id,w.graph,_,by
      simp [emitTerm,StateT.run,bind,StateT.bind,issue,rd,mkFree,dty.live,guard,w,writeNode],
      w.healthy,em.trans w.grows,w.read,dty.later w.grows,Nat.zero_le _,.free (kread w.read) (dty.later w.grows)⟩
  | @bound ctx n t rc =>
    obtain ⟨d,rd,dty⟩ := envOk.index rc
    let w := writeNode healthy ⟨.bound n d,d,n+1⟩ (.bound n d dty.live)
    exact ⟨w.id,w.graph,_,by
      simp [emitTerm,StateT.run,bind,StateT.bind,fetch,issue,rd,w,writeNode],
      w.healthy,w.grows,w.read,dty.later w.grows,(List.getElem?_eq_some_iff.mp rc).1,.bound rd (kread w.read)⟩
  | @app ctx f x a b _ _ ihL ihR =>
    obtain ⟨l,m,fn,rl,hm,em,fl,ft,nl,ol⟩ := ihL healthy roles envOk
    obtain ⟨r,h,arg,rr,hh,eh,ar,at',nr,orr⟩ := ihR hm (by rw [← em.ops,roles]) (envOk.later em)
    obtain ⟨d,c,shape,dt,ct⟩ := ft.arrow (by simpa [← em.ops,roles] using findFn)
    have same := (dt.later eh).unique hh.canonical at'
    have key : h.types[fn.ty]? = some (.op h.ops.fnOp [d,c]) := by simpa [← eh.ops] using eh.types shape
    let w := writeNode hh ⟨.app l r,c,max fn.need arg.need⟩ (.app l r d c (eh.terms fl) ar key same (ct.later eh).live)
    simp only [StateT.run] at rl rr
    exact ⟨w.id,w.graph,_,by
      simp [emitTerm,StateT.run,bind,StateT.bind,issue,rl,rr,appCode,eh.terms fl,ar,key,same,guard,w,writeNode],
      w.healthy,(em.trans eh).trans w.grows,w.read,(ct.later eh).later w.grows,max_le nl nr,
      .app (kread w.read) (ol.later (eh.trans w.grows)) (orr.later w.grows)⟩
  | @abs ctx t body cod f _ ih =>
    obtain ⟨d,m,rd,hm,em,dty⟩ := emitType_complete f g healthy roles
    obtain ⟨b,h,node,rb,hh,eh,row,bty,need,bodyR⟩ := ih hm (by rw [← em.ops,roles]) (.cons dty (envOk.later em))
    let ar := arrow hh d node.ty
    have result := arrow_run hh d node.ty (dty.later eh).live bty.live
    have arr : ar.graph.types[ar.id]? = some (.op ar.graph.ops.fnOp [d,node.ty]) := by
      simpa [← ar.grows.ops] using ar.read
    let w := writeNode ar.healthy ⟨.lam d b,ar.id,node.need-1⟩ (.lam d b ar.id (ar.grows.terms row) arr)
    have frole : v.operators.findIdx? (TypeOp.same · TypeOp.function) = some h.ops.fnOp := by
      simpa [← eh.ops,← em.ops,roles] using findFn
    have tyRead : TypeAt v ar.graph ar.id (Ty.function t cod) := .op frole ar.read
      (.cons ((dty.later eh).later ar.grows) (.cons (bty.later ar.grows) .nil))
    simp only [StateT.run] at rd rb
    change mkArrow h d node.ty = some (ar.graph,ar.id) at result
    exact ⟨w.id,w.graph,_,by
      simp [emitTerm,StateT.run,bind,StateT.bind,issue,rd,rb,lambdaCode,row,result,w,writeNode],
      w.healthy,((em.trans eh).trans ar.grows).trans w.grows,w.read,tyRead.later w.grows,by simpa using Nat.sub_le_sub_right need 1,
      .abs (kread w.read) (dty.later ((eh.trans ar.grows).trans w.grows)) (bodyR.later (ar.grows.trans w.grows))⟩

end Mettapedia.Logic.TierZero.Adequacy.HOLNativeCompleteness
