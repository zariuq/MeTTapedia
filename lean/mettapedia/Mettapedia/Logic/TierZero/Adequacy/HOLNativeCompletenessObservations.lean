module

public import Mettapedia.Logic.TierZero.Adequacy.HOLNativeCompletenessRules

/-! # Exact hypotheses and grants of a native proof occurrence -/

@[expose] public section

set_option autoImplicit false
namespace Mettapedia.Logic.TierZero.Adequacy.HOLNativeCompleteness
open Mettapedia.Languages.OpenTheory HOLNativeTermGraph HOLNativeInference Compiler

private theorem atOperator {v : Vocabulary} {o : TypeOp} {i : Id}
    (read : v.operators.findIdx? (TypeOp.same · o) = some i) : v.operators[i]? = some o := by
  obtain ⟨bound,same,_⟩ := Array.findIdx?_eq_some_iff_getElem.mp read
  simpa [(TypeOp.same_eq_true_iff ..).mp same] using Array.getElem?_eq_getElem (xs := v.operators) bound

private theorem atConstant {v : Vocabulary} {c : Const} {i : Id}
    (read : v.constants.findIdx? (Const.same · c) = some i) : v.constants[i]? = some c := by
  obtain ⟨bound,same,_⟩ := Array.findIdx?_eq_some_iff_getElem.mp read
  simpa [(Const.same_eq_true_iff ..).mp same] using Array.getElem?_eq_getElem (xs := v.constants) bound

mutual
  theorem TypeAt.value {v g i t t'} (x : TypeAt v g i t) (y : TypeAt v g i t') : t = t' := by
    cases x with
    | var r => cases y <;> simp_all
    | op f r cs =>
      cases y with
      | var r' => simp_all
      | op f' r' cs' =>
        obtain ⟨rfl,rfl⟩ := TyKey.op.inj (Option.some.inj (r.symm.trans r'))
        exact congrArg₂ Ty.op (Option.some.inj ((atOperator f).symm.trans (atOperator f'))) (TypesAt.value cs cs')
  theorem TypesAt.value {v g is ts us} (xs : TypesAt v g is ts) (ys : TypesAt v g is us) : ts = us := by
    cases xs with
    | nil => cases ys; rfl
    | cons hd tl =>
      cases ys with | cons rh rt => exact congrArg₂ List.cons (TypeAt.value hd rh) (TypesAt.value tl rt)
end

theorem Reads.value {v g ctx i a b} (l : Reads v g ctx i a) (r : Reads v g ctx i b) : a = b := by
  induction l generalizing b with
  | const f k ty =>
    cases r with
    | const f' k' ty' =>
      obtain ⟨rfl,rfl⟩ := TermKey.const.inj (Option.some.inj (k.symm.trans k'))
      exact congrArg₂ DBTerm.const (Option.some.inj ((atConstant f).symm.trans (atConstant f'))) (ty.value ty')
    | _ => simp_all
  | free k ty =>
    cases r with
    | free k' ty' =>
      obtain ⟨nm,eq⟩ := TermKey.free.inj (Option.some.inj (k.symm.trans k'))
      cases eq
      have tt := ty.value ty'
      apply congrArg DBTerm.free
      cases ‹SourceVar›; cases ‹SourceVar›; simp_all
    | _ => simp_all
  | bound _ k =>
    cases r <;> simp_all
  | app k _ _ l ih =>
    cases r with
    | app k' p q =>
      obtain ⟨rfl,rfl⟩ := TermKey.app.inj (Option.some.inj (k.symm.trans k'))
      exact congrArg₂ DBTerm.app (l p) (ih q)
    | _ => simp_all
  | abs k ty b ih =>
    cases r with
    | abs k' ty' b' =>
      obtain ⟨rfl,rfl⟩ := TermKey.lam.inj (Option.some.inj (k.symm.trans k'))
      exact congrArg₂ DBTerm.abs (ty.value ty') (ih b')
    | _ => simp_all

def Correspond {I T : Type} (R : I → T → Prop) (xs : List I) (ys : Finset T) : Prop :=
  (∀ i ∈ xs, ∃ y ∈ ys, R i y) ∧ (∀ y ∈ ys, ∃ i ∈ xs, R i y)

theorem Correspond.map {I T : Type} {R S : I → T → Prop} {xs ys} (a : Correspond R xs ys)
    (f : ∀ i y, R i y → S i y) : Correspond S xs ys := by
  exact ⟨fun i hi => by obtain ⟨t,tin,rt⟩ := a.1 i hi; exact ⟨t,tin,f _ _ rt⟩,
    fun t ht => by obtain ⟨i,hi,rt⟩ := a.2 t ht; exact ⟨i,hi,f _ _ rt⟩⟩

theorem Correspond.union {I T : Type} [DecidableEq T] {R : I → T → Prop} {xs us ys vs}
    (p : Correspond R xs ys) (q : Correspond R us vs) : Correspond R (xs ++ us) (ys ∪ vs) := by
  constructor
  · intro i hi
    rcases List.mem_append.mp hi with a|b
    · obtain ⟨y,mem,rel⟩ := p.1 i a; exact ⟨y,Finset.mem_union.mpr (.inl mem),rel⟩
    · obtain ⟨y,mem,rel⟩ := q.1 i b; exact ⟨y,Finset.mem_union.mpr (.inr mem),rel⟩
  · intro y hy
    rcases Finset.mem_union.mp hy with a|b
    · obtain ⟨i,mem,rel⟩ := p.2 y a; exact ⟨i,List.mem_append.mpr (.inl mem),rel⟩
    · obtain ⟨i,mem,rel⟩ := q.2 y b; exact ⟨i,List.mem_append.mpr (.inr mem),rel⟩

theorem Correspond.erase {I T : Type} [DecidableEq I] [DecidableEq T] {R : I → T → Prop} {xs ys}
    (p : Correspond R xs ys) {i : I} {y : T}
    (exactMatch : ∀ k t, R k t → (k = i ↔ t = y)) :
    Correspond R (xs.filter fun k => decide (k ≠ i)) (ys.erase y) := by
  constructor
  · intro k h
    obtain ⟨mem,neq⟩ := List.mem_filter.mp h
    obtain ⟨t,mt,rt⟩ := p.1 k mem
    exact ⟨t,Finset.mem_erase.mpr ⟨fun eq => of_decide_eq_true neq ((exactMatch _ _ rt).mpr eq),mt⟩,rt⟩
  · intro t h
    obtain ⟨neq,mem⟩ := Finset.mem_erase.mp h
    obtain ⟨k,mk,rt⟩ := p.2 t mem
    exact ⟨k,List.mem_filter.mpr ⟨mk,decide_eq_true fun eq => neq ((exactMatch _ _ rt).mp eq)⟩,rt⟩

theorem Correspond.canonical {T : Type} {R : Id → T → Prop} {xs ys}
    (h : Correspond R xs ys) : Correspond R (canonicalSet xs) ys := by simpa [Correspond,canonicalSet] using h

def Address (v : Vocabulary) (g : Graph) (i : Id) (t : CanonicalTerm) := Nonempty (Resident v g i t)

theorem Address.iff {v g i j x y} (h : Healthy g) (a : Address v g i x) (b : Address v g j y) :
    i = j ↔ x = y := by
  obtain ⟨a⟩ := a; obtain ⟨b⟩ := b
  constructor
  · rintro rfl; exact CanonicalTerm.ext_term (a.source.value b.source)
  · rintro rfl; exact a.source.unique h.canonical b.source

structure Exact (v : Vocabulary) (g : Graph) (manifest : Array Sequent) (p : Parts) (th : Theorem) : Prop where
  conclusion : Address v g p.conclusion th.sequent.concl
  hypotheses : Correspond (Address v g) p.hypotheses th.sequent.hyp
  support : Correspond (fun i s => manifest[i]? = some s) p.grants th.axioms

theorem Exact.later {v g out ms p th} (x : Exact v g ms p th) (e : Extends g out) : Exact v out ms p th :=
  ⟨x.conclusion.elim fun c => ⟨c.later e⟩,x.hypotheses.map (fun _ _ rc => rc.elim fun c => ⟨c.later e⟩),x.support⟩

end Mettapedia.Logic.TierZero.Adequacy.HOLNativeCompleteness
