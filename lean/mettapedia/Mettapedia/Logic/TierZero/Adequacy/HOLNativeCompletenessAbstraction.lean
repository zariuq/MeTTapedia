module

public import Mettapedia.Logic.TierZero.Adequacy.HOLNativeCompletenessWalk
public import Mettapedia.Logic.TierZero.Adequacy.HOLNativeCompletenessObservations
public import Mettapedia.Logic.TierZero.Adequacy.HOLNativeCompletenessElimination
public import Mettapedia.Logic.TierZero.Adequacy.HOLNativeInferenceBinding

/-! # Exact named abstraction without a global tree interpretation

Label each physical type and constant by an injective mathematical tag. The
polymorphic correctness theorem of the actual graph traversal can then be
instantiated once, even for a graph containing symbols outside the current
proof. A structural relabeling restores the receiver's exact source syntax.
Tags exist entirely in proofs and never form part of native execution.
-/

@[expose] public section

namespace Mettapedia.Logic.TierZero.Adequacy.HOLNativeCompleteness
open Mettapedia.Languages.OpenTheory Mettapedia.Languages.HOLLight HOLNativeTermGraph HOLNativeInference Compiler

private def tagName (i : Id) : Name := ⟨List.replicate i "",""⟩
private def tagTy (i : Id) : Ty := .var (tagName i)
private def tagConst (i : Id) : Const := .mk (tagName i) .undefined

private theorem tagName_inj : Function.Injective tagName :=
  fun i j eq => by simpa [tagName] using congrArg (fun x : Name => x.namespaceComponents.length) eq

private theorem tagTy_inj : Function.Injective tagTy :=
  fun _ _ e => tagName_inj (Ty.var.inj e)

private theorem tagConst_inj : Function.Injective tagConst :=
  fun _ _ e => tagName_inj (Const.mk.inj e).1

private def tokenSymbols : Symbols := ⟨fun _ => TypeOp.bool,tagConst,tagTy⟩

private inductive Relabel (v : Vocabulary) (g : Graph) : DBTerm → DBTerm → Prop
  | const (find : v.constants.findIdx? (Const.same · c) = some k) (t : TypeAt v g d ty) :
      Relabel v g (.const (tagConst k) (tagTy d)) (.const c ty)
  | free (t : TypeAt v g d ty) : Relabel v g (.free ⟨n,tagTy d⟩) (.free ⟨n,ty⟩)
  | bound (i) : Relabel v g (.bound i) (.bound i)
  | app (f : Relabel v g a aa) (x : Relabel v g b bb) : Relabel v g (.app a b) (.app aa bb)
  | abs (t : TypeAt v g d ty) (body : Relabel v g b bb) : Relabel v g (.abs (tagTy d) b) (.abs ty bb)

private theorem Relabel.later (r : Relabel v g t a) (e : Extends g h) : Relabel v h t a := by
  induction r with
  | const f t => exact .const f (t.later e)
  | free t => exact .free (t.later e)
  | bound => exact .bound _
  | app _ _ f a => exact .app f a
  | abs t _ b => exact .abs (t.later e) b

private theorem Reads.tag (d : Reads v g ctx i t) : ∃ r, Located tagTy tagConst g ctx i r ∧ Relabel v g r t := by
  induction d with
  | const s row ty => exact ⟨_,.const row ty.live,.const s ty⟩
  | free row ty => exact ⟨_,.free row ty.live,.free ty⟩
  | bound slot row => exact ⟨_,.bound row slot,.bound _⟩
  | app row _ _ l r =>
    obtain ⟨_,fl,fr⟩ := l; obtain ⟨_,al,ar⟩ := r
    exact ⟨_,.app row fl al,.app fr ar⟩
  | abs row ty _ b =>
    obtain ⟨_,bl,br⟩ := b
    exact ⟨_,.lam row ty.live bl,.abs ty br⟩

private theorem Relabel.reads (r : Relabel v g src t) (l : Located tagTy tagConst g ctx i src) : Reads v g ctx i t := by
  induction r generalizing ctx i with
  | @const c k d t f ty =>
    generalize z : DBTerm.const (tagConst k) (tagTy d) = raw at l
    cases l with
    | const row live =>
      obtain ⟨cEq,tEq⟩ := DBTerm.const.inj z
      cases tagConst_inj cEq
      cases tagTy_inj tEq
      exact .const f row ty
    | _ => cases z
  | @free d t n ty =>
    generalize z : DBTerm.free ⟨n,tagTy d⟩ = raw at l
    cases l with
    | free row live =>
      obtain ⟨rfl,tEq⟩ := Var.mk.inj (DBTerm.free.inj z)
      cases tagTy_inj tEq
      exact .free row ty
    | _ => cases z
  | bound n => cases l with | bound row slot => exact .bound slot row
  | app _ _ f x => cases l with | app row fn arg => exact .app row (f fn) (x arg)
  | @abs d ty body bb t b ih =>
    generalize z : DBTerm.abs (tagTy d) body = raw at l
    cases l with
    | lam row live under =>
      obtain ⟨tEq,bEq⟩ := DBTerm.abs.inj z
      cases tagTy_inj tEq
      cases bEq
      exact .abs row t (ih under)
    | _ => cases z

private theorem sameVar {v g d t} (h : Healthy g) (ty : TypeAt v g d t) (name n : Name)
    (other : TypeAt v g a b) :
    sourceVarSame ⟨name,tagTy d⟩ ⟨n,tagTy a⟩ = sourceVarSame ⟨name,t⟩ ⟨n,b⟩ := by
  apply Bool.eq_iff_iff.mpr
  simp only [sourceVarSame_eq_true_iff,Var.mk.injEq]
  exact and_congr_right fun _ => ⟨fun eq => by cases tagTy_inj eq; exact ty.value other,
    fun eq => congrArg tagTy (ty.unique h.canonical (eq.symm ▸ other))⟩

private theorem Relabel.closes (r : Relabel v g src t) (h : Healthy g) (dom : TypeAt v g d a) (n : Name) (k : Nat) :
    Relabel v g (src.closeFreeAt ⟨n,tagTy d⟩ k) (t.closeFreeAt ⟨n,a⟩ k) := by
  induction r generalizing k with
  | const f ty => simpa [DBTerm.closeFreeAt] using Relabel.const f ty
  | free ty =>
    rename_i dd tt m
    simp only [DBTerm.closeFreeAt,sameVar h dom n m ty]
    split <;> first | exact .bound _ | exact .free ty
  | bound => simpa [DBTerm.closeFreeAt] using Relabel.bound (v := v) (g := g) _
  | app _ _ f x => simp only [DBTerm.closeFreeAt]; exact .app (f k) (x k)
  | abs ty _ b => simp only [DBTerm.closeFreeAt]; exact .abs ty (b (k+1))

private theorem Relabel.occurs (r : Relabel v g src t) (h : Healthy g) (dom : TypeAt v g d a) (n : Name) :
    DBTerm.hasFree ⟨n,tagTy d⟩ src = DBTerm.hasFree ⟨n,a⟩ t := by
  induction r with
  | free ty => simpa only [DBTerm.hasFree] using sameVar h dom n _ ty
  | const | bound => simp [DBTerm.hasFree]
  | app _ _ f x => simp [DBTerm.hasFree,f,x]
  | abs _ _ r => simpa [DBTerm.hasFree] using r

private theorem earlier (h : Healthy g) : EarlierTerms g := by
  intro i node read j child
  apply h.prior i j
  obtain ⟨k,ty,need⟩ := node
  cases k <;> simpa only [termChildren,read,children] using child

theorem occurs_source (h : Healthy g) (dom : TypeAt v g d a) (r : Reads v g ctx i t) (n : Name) :
    (occurrences g n d)[i]? = some (DBTerm.hasFree ⟨n,a⟩ t) := by
  obtain ⟨_,src,relabel⟩ := r.tag
  simpa [tokenSymbols,relabel.occurs h dom n] using (occurs_at (w := tokenSymbols) (fun _ _ _ _ e => tagTy_inj e)
    (earlier h) n d dom.live src)

theorem abstract_source {v g body d} {t : CanonicalTerm} {b : SourceVar} (h : Healthy g) (roles : Roles v g)
    (x : Resident v g body t) (dom : TypeAt v g d b.ty) :
    ∃ out i, «abstract» g b.name d body = some (out,i) ∧ Healthy out ∧ Extends g out ∧
      Nonempty (Resident v out i (CanonicalTerm.abstractFree b t)) := by
  obtain ⟨out,i,ft,run,health,e,arr,⟨closed⟩⟩ := abstract_total h x.closed b.name d dom.live
  obtain ⟨_,loc,relabel⟩ := x.source.tag
  have lab := abstract_located run (fun _ _ _ _ eq => tagTy_inj eq) loc
  have d' := dom.later e
  have rt : TypeAt v out ft (Ty.function b.ty t.ty) :=
    .op (roles.later e).fn arr (.cons d' (.cons (x.typed.later e) .nil))
  obtain ⟨n,ty⟩ := b
  exact ⟨out,i,run,health,e,⟨⟨ft,closed,rt,(Relabel.abs d' ((relabel.closes h dom n 0).later e)).reads lab⟩⟩⟩

theorem abs_complete {v g d} {b : SourceVar} {p : Parts} {a c : Theorem} {ms : Array Sequent}
    (h : Healthy g) (roles : Roles v g) (dom : TypeAt v g d b.ty) (input : Exact v g ms p a)
    (source : checkAbs b a = some c) (allowed : Array Id) :
    ∃ out k, fireWith graphBinding allowed g (.abs b.name d) [p] = some (out,⟨p.hypotheses,k,p.grants⟩) ∧
      Healthy out ∧ Extends g out ∧ Exact v out ms ⟨p.hypotheses,k,p.grants⟩ c := by
  obtain ⟨fresh,l,r,l',r',e,view,absL,absR,eq,parts⟩ := (checkAbs_eq_some_iff ..).mp source
  have clean : p.hypotheses.any (fun i => (occurrences g b.name d)[i]?.getD true) = false := by
    apply List.any_eq_false.mpr
    intro i hi
    obtain ⟨t,mt,⟨resident⟩⟩ := input.hypotheses.1 i hi
    have read := occurs_source h dom resident.source b.name
    have no : DBTerm.hasFree b t.term = false := Bool.eq_false_iff.mpr fun z =>
      fresh ⟨t,mt,(DBTerm.hasFree_eq_true_iff ..).mp z⟩
    simpa [no] using congrArg (fun o : Option Bool => o.getD true) read
  obtain ⟨x⟩ := input.conclusion
  obtain ⟨li,ri,des,⟨left⟩,⟨right⟩⟩ := dest_complete h roles x ((CanonicalTerm.destEquality?_eq_some_iff ..).mpr view)
  obtain ⟨mid,ll,rl,hm,em,⟨lres⟩⟩ := abstract_source h roles left dom
  obtain ⟨last,rr',rr,hh,eh,⟨rres⟩⟩ := abstract_source hm (roles.later em) (right.later em) (dom.later em)
  have eql := (CanonicalTerm.abstractFree_eq_iff ..).mpr absL
  have eqr := (CanonicalTerm.abstractFree_eq_iff ..).mpr absR
  obtain ⟨out,id,issued,ef,hf,_,result⟩ := equal_source (roles.later (em.trans eh)) hh
    (eql ▸ lres.later eh) (eqr ▸ rres) eq.1
  let ext := (em.trans eh).trans ef
  have exactC : c.sequent.concl = CanonicalTerm.equalityOfSameType l' r' eq.1 :=
    parts.2.2.trans (CanonicalTerm.ext_term eq.2)
  exact ⟨out,id,by simp [fireWith,graphBinding,clean,des,rl,rr,issued],hf,ext,exactC.symm ▸ result,
    parts.2.1.symm ▸ (input.later ext).hypotheses,parts.1.symm ▸ input.support⟩

end Mettapedia.Logic.TierZero.Adequacy.HOLNativeCompleteness
