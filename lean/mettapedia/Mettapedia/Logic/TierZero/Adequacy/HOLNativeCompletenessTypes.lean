module

public import Mettapedia.Logic.TierZero.Adequacy.HOLNativeCompletenessCompiler
public import Mettapedia.Logic.TierZero.Adequacy.HOLNativeCompletenessEquality

/-! # Constructive completeness of native type emission

A source type belongs to the domain when its operator provenance occurs in
the selected vocabulary, its primitive arities are legal, and its arguments
belong to the same domain. This condition is independent of graph allocation.
-/

@[expose] public section

set_option autoImplicit false
namespace Mettapedia.Logic.TierZero.Adequacy.HOLNativeCompleteness
open Mettapedia.Languages.OpenTheory HOLNativeTermGraph Compiler

mutual
  inductive SourceType (v : Vocabulary) (ops : Builtins) : Ty → Prop
    | var (n) : SourceType v ops (.var n)
    | op {o : TypeOp} {k : Id} {ts : List Ty}
        (find : v.operators.findIdx? (TypeOp.same · o) = some k)
        (fn : k = ops.fnOp → ts.length = 2) (boolean : k = ops.boolOp → ts = [])
        (children : SourceTypes v ops ts) : SourceType v ops (.op o ts)
  inductive SourceTypes (v : Vocabulary) (ops : Builtins) : List Ty → Prop
    | nil : SourceTypes v ops []
    | cons {t ts} (hd : SourceType v ops t) (tl : SourceTypes v ops ts) : SourceTypes v ops (t :: ts)
end

mutual
  inductive TypeAt (v : Vocabulary) (g : Graph) : Id → Ty → Prop
    | var {i n} (read : g.types[i]? = some (.var n)) : TypeAt v g i (.var n)
    | op {i k ids o xs} (find : v.operators.findIdx? (TypeOp.same · o) = some k)
        (read : g.types[i]? = some (.op k ids)) (children : TypesAt v g ids xs) :
        TypeAt v g i (.op o xs)
  inductive TypesAt (v : Vocabulary) (g : Graph) : List Id → List Ty → Prop
    | nil : TypesAt v g [] []
    | cons {i t ids ts} (hd : TypeAt v g i t) (tl : TypesAt v g ids ts) : TypesAt v g (i :: ids) (t :: ts)
end

mutual
  theorem TypeAt.later {v g h i t} (x : TypeAt v g i t) (e : Extends g h) : TypeAt v h i t := by
    cases x with
    | var r => exact .var (e.types r)
    | op f r c => exact .op f (e.types r) (TypesAt.later c e)
  theorem TypesAt.later {v g h is ts} (xs : TypesAt v g is ts) (e : Extends g h) : TypesAt v h is ts := by
    cases xs with
    | nil => exact .nil
    | cons hd tl => exact .cons (TypeAt.later hd e) (TypesAt.later tl e)
end

theorem TypeAt.live {v g i t} (x : TypeAt v g i t) : i < g.types.size := by
  cases x <;> exact (Array.getElem?_eq_some_iff.mp (by assumption)).1

theorem TypesAt.length {v g is ts} (x : TypesAt v g is ts) : is.length = ts.length := by
  cases x with
  | nil => rfl
  | cons h t => exact congrArg Nat.succ t.length

theorem TypesAt.live {v g is ts} (x : TypesAt v g is ts) : ∀ i ∈ is, i < g.types.size := by
  cases x with
  | nil => simp
  | cons hd tl => exact List.forall_mem_cons.mpr ⟨hd.live,tl.live⟩

private theorem type_key_unique {g : Graph} (h : Canonical g) {x y : Id} {k : TyKey}
    (l : g.types[x]? = some k) (r : g.types[y]? = some k) : x = y := by
  obtain ⟨a,la⟩ := Array.getElem?_eq_some_iff.mp l
  obtain ⟨b,lb⟩ := Array.getElem?_eq_some_iff.mp r
  rcases Nat.lt_trichotomy x y with q | same | q
  · exact False.elim (h.types.rel_getElem_of_lt (by simpa) (by simpa) q (la.trans lb.symm))
  · exact same
  · exact False.elim (h.types.rel_getElem_of_lt (by simpa) (by simpa) q (lb.trans la.symm))

mutual
  theorem TypeAt.unique {v g i j t} (h : Canonical g) (x : TypeAt v g i t) (y : TypeAt v g j t) : i = j := by
    cases x with
    | var r => cases y with | var s => exact type_key_unique h r s
    | op f r xs =>
      cases y with | op f' r' ys =>
        cases Option.some.inj (f.symm.trans f')
        cases TypesAt.unique h xs ys
        exact type_key_unique h r r'
  theorem TypesAt.unique {v g is js ts} (h : Canonical g) (x : TypesAt v g is ts) (y : TypesAt v g js ts) : is = js := by
    cases x with
    | nil => cases y; rfl
    | cons l ls => cases y with | cons r rs => simp [TypeAt.unique h l r,TypesAt.unique h ls rs]
end

mutual
  theorem emitType_complete {v : Vocabulary} {ops : Builtins} {t : Ty} (formed : SourceType v ops t)
      (g : Graph) (h : Healthy g) (roles : g.ops = ops) :
      ∃ i out, (emitType v t).run g = some (i,out) ∧ Healthy out ∧ Extends g out ∧ TypeAt v out i t := by
    cases formed with
    | var n =>
      let w := writeType h (.var n)
      exact ⟨w.id,w.graph,by rfl,w.healthy,w.grows,.var w.read⟩
    | @op o k ts find fn b children =>
      obtain ⟨is,mid,rc,hm,em,reads⟩ := emitTypes_complete children g h roles
      have fm : k = mid.ops.fnOp → is.length = 2 := fun z => reads.length.trans (fn (by simpa [← em.ops, roles] using z))
      have bm : k = mid.ops.boolOp → is = [] := by
        intro z
        have empty := b (by simpa [← em.ops, roles] using z)
        apply List.eq_nil_of_length_eq_zero (by simp [reads.length,empty])
      have ok : typeKeyOK mid (.op k is) = true := by
        simp only [typeKeyOK,Bool.and_eq_true,List.all_eq_true,decide_eq_true_eq,
          Bool.or_eq_true, bne_iff_ne,beq_iff_eq,List.isEmpty_iff]
        exact ⟨⟨reads.live,or_iff_not_imp_left.mpr fun neq => fm (Classical.not_not.mp neq)⟩,
          or_iff_not_imp_left.mpr fun neq => bm (Classical.not_not.mp neq)⟩
      let w := writeType hm (.op k is)
      exact ⟨w.id,w.graph,by
        change emitTypes v ts g = some (is,mid) at rc
        simp [emitType,Compiler.fetch,Compiler.issue,StateT.run,bind,StateT.bind,find,rc,mkType,ok,w,writeType],
        w.healthy,em.trans w.grows,.op find w.read (reads.later w.grows)⟩
  theorem emitTypes_complete {v : Vocabulary} {ops : Builtins} {ts : List Ty} (formed : SourceTypes v ops ts)
      (g : Graph) (h : Healthy g) (roles : g.ops = ops) :
      ∃ is out, (emitTypes v ts).run g = some (is,out) ∧ Healthy out ∧ Extends g out ∧ TypesAt v out is ts := by
    cases formed with
    | nil => exact ⟨[],g,rfl,h,.refl _,.nil⟩
    | cons x xs =>
      obtain ⟨i,mid,ri,hm,em,hd⟩ := emitType_complete x g h roles
      obtain ⟨is,out,rj,ho,eo,tl⟩ := emitTypes_complete xs mid hm (by rw [← em.ops,roles])
      simp only [StateT.run] at ri rj
      exact ⟨i :: is,out,by simp [emitTypes,StateT.run,bind,StateT.bind,ri,rj,pure,StateT.pure],ho,em.trans eo,.cons (hd.later eo) tl⟩
end

end Mettapedia.Logic.TierZero.Adequacy.HOLNativeCompleteness
