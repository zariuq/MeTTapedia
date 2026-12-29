module

public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.SpineDeclared
public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.ReadbackRecords

/-!
# Comparing a constructor at values and at earlier projections

Compare two prefixes of the constructor itself. The right prefix
receives a projection only when that argument occurs in the rest of
the telescope. At each position it has both product types, one from
the comparison and one from applying the constructor to the arguments
on the right. Agreement of domains at that same partial application
therefore gives the conversion needed for the next projection.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource

open Mettapedia.Languages.Lean.Spec
open Revision (Theory)
open ProjectionWalk (Parameters Through Select Reads)
open TypedProjection (Typed Equivalent Allowed Row)
open RecordEta (typeOf)
open Check (StructRec)
open Lean4Lean (VLevel)
open _root_.Lean (DefinitionSafety Name)

namespace TypedSpine

variable {t : Theory} {U i j : Nat} {s : DefinitionSafety} {Γ : List LocalDecl}
    {f x y z v w T A B C a b : Expr} {ps args xs ys : List Expr} {owner : Name}
    {ls : List VLevel} {r : StructRec}

def Aligned (t : Theory) (U : Nat) (s : DefinitionSafety) (Γ : List LocalDecl)
    (f T : Expr) (args : List Expr) (i : Nat) (now : Expr) :=
  ∃ ys C, Parameters T (args.take i) C ∧ Parameters T ys now ∧
    Revision.Derives t U s Γ (f.appN (args.take i)) (f.appN ys) C ∧
    Revision.Derives t U s Γ (f.appN ys) (f.appN ys) now

theorem Aligned.start (fn : Revision.Derives t U s Γ f f T)
    (path : Through (Typed t U s Γ) 0 T args z)
    (first : Parameters T (args.take i) C) :
    Aligned t U s Γ f T args i C := by
  have split : Through (Typed t U s Γ) 0 T (args.take i ++ args.drop i) z := by
    rwa [List.take_append_drop]
  obtain ⟨_,front,_⟩ := ProjectionWalk.split.mp split
  obtain rfl := first.unique (ReadbackApplications.forget front)
  have both := TypedProjection.apply_all fn front
  exact ⟨_,_,first,first,both,both⟩

theorem Aligned.current (reach : Aligned t U s Γ f T args i (.forallE a b))
    (agree : Domains t U s Γ f) (atSlot : Parameters T (args.take i) (.forallE A B)) :
    Equivalent t U s Γ A a := by
  obtain ⟨ys,C,slot,now,both,right⟩ := reach
  obtain rfl := slot.unique atSlot
  exact agree ys (both.symm.trans both) right

theorem Aligned.declared (reach : Aligned t U s Γ f T args i (.forallE a b))
    (agree : DeclaredDomains t U s Γ f T) (atSlot : Parameters T (args.take i) (.forallE A B)) :
    TypeGeneration.Path t U s Γ A a := by
  obtain ⟨ys,C,slot,now,both,right⟩ := reach
  obtain rfl := slot.unique atSlot
  exact (agree now right (both.symm.trans both)).symm

theorem Aligned.advance (reach : Aligned t U s Γ f T args i (.forallE a b))
    (hit : args[i]? = some v) (atSlot : Parameters T (args.take i) (.forallE A B))
    (pair : Revision.Derives t U s Γ v w A) (arg : Revision.Derives t U s Γ w w a) :
    Aligned t U s Γ f T args (i+1) (b.inst w) := by
  obtain ⟨ys,C,slot,now,both,right⟩ := reach
  obtain rfl := slot.unique atSlot
  have longer : args.take (i+1) = args.take i ++ [v] := by
    obtain ⟨inside,rfl⟩ := List.getElem?_eq_some_iff.mp hit
    exact List.take_succ_eq_append_getElem inside
  rw [Aligned,longer]
  refine ⟨ys ++ [w],_,ReadbackWalk.join atSlot (.apply .start),
    ReadbackWalk.join now (.apply .start),?_,?_⟩
  · rw [Expr.appN_append,Expr.appN_append]
    exact .appDF both pair
  · rw [Expr.appN_append]
    exact .appDF right arg

theorem Aligned.further (reach : Aligned t U s Γ f T args i (.forallE a b))
    (hit : args[i]? = some v) (atSlot : Parameters T (args.take i) (.forallE A B))
    (eqv : TypeGeneration.Path t U s Γ A a) (typed : Revision.Derives t U s Γ v v A)
    (read : b.hasLooseBVar 0 = true → Revision.Derives t U s Γ w v a) :
    Aligned t U s Γ f T args (i+1) (b.inst w) := by
  cases used : b.hasLooseBVar 0 with
  | false =>
    have unchanged : b.inst w = b.inst v := by
      by_cases eq : w = v
      · rw [eq]
      · exact (Expr.inst_eq_iff_unused eq b 0).mpr used
    rw [unchanged]
    exact reach.advance hit atSlot typed (eqv.cast typed)
  | true =>
    have compared := read used
    exact reach.advance hit atSlot (eqv.symm.cast compared.symm) (compared.trans compared.symm)

theorem Aligned.select {n : Nat} {test : Expr → Prop}
    (first : Aligned t U s Γ f T args n C)
    (steps : Select test owner x 0 i C A)
    (step : ∀ j d b, j < i → Aligned t U s Γ f T args (n+j) (.forallE d b) →
      (b.hasLooseBVar 0 = true → Select test owner x 0 j C d) →
      Aligned t U s Γ f T args (n+j+1) (b.inst (.proj owner j x))) :
    ∃ b, Aligned t U s Γ f T args (n+i) (.forallE A b) := by
  have go : ∀ j now, Select test owner x j i now A →
      Aligned t U s Γ f T args (n+j) now →
      (∀ m d, Select test owner x j m now d → Select test owner x 0 m C d) →
      ∃ b, Aligned t U s Γ f T args (n+i) (.forallE A b) := by
    clear steps
    intro j now read
    induction read with
    | here _ => intro reach _; exact ⟨_,reach⟩
    | @later j m d b result need tail ih =>
      intro reach extend
      have next := step j d b tail.le reach (fun used => extend _ _ (.here (need used)))
      exact ih step next (fun _ _ more => extend _ _ (.later need more))
  exact go 0 _ steps first (fun _ _ p => p)

theorem projected_domain {is : List Expr}
    (row : Row t U s Γ owner r ls ps is) (grant : t.allow Features.projections owner)
    (agree : Domains t U s Γ (.const r.ctorNm ls))
    (length : args.length = r.nP + r.nF)
    (obj : Revision.Derives t U s Γ (typeOf r.ctorNm ls args) (typeOf r.ctorNm ls args)
      (typeOf owner ls (ps ++ is)))
    (path : Through (Typed t U s Γ) 0 (r.ctorTy.instL ls) args z) (params : args.take r.nP = ps)
    (inside : i < r.nF)
    (selected : Reads (Allowed t U s Γ (r.lT.inst ls)) owner (typeOf r.ctorNm ls args) ps i
      (r.ctorTy.instL ls) a)
    (atSlot : Parameters (r.ctorTy.instL ls) (args.take (r.nP+i)) (.forallE A B)) :
    Equivalent t U s Γ A a := by
  obtain ⟨start,head,steps⟩ := selected
  have first := Aligned.start row.constructor path (i := r.nP) (C := start) (by rwa [params])
  refine (Exists.elim (first.select steps ?_) fun _ reach => reach.current agree atSlot)
  intro j d b prior reach extend
  have earlier : r.nP+j < args.length := by omega
  have hit : args[r.nP+j]? = some args[r.nP+j] := List.getElem?_eq_getElem earlier
  obtain ⟨X,Y,slot⟩ := ReadbackRecords.at_argument path earlier
  have change := reach.current agree slot
  have value := TypedProjection.consumed path hit slot
  exact reach.further hit slot (equivalent_path change) value
    (fun used => row.compute grant (by omega) obj ⟨_,head,extend used⟩ length path hit slot change)

/-- The inferred constructor type is used first at the actual
arguments, then along the dependent projection path. -/
theorem constructor_path {is : List Expr}
    (row : Row t U s Γ owner r ls ps is)
    (result : ∃ us ys, r.BC = typeOf owner us ys)
    (agree : Domains t U s Γ (.const r.ctorNm ls))
    (separate : Disjoint t U s Γ (.const r.ctorNm ls) owner)
    (seen : Spine t U s Γ (typeOf r.ctorNm ls args))
    (obj : Revision.Derives t U s Γ (typeOf r.ctorNm ls args) (typeOf r.ctorNm ls args)
      (typeOf owner ls (ps ++ is))) :
    args.length = r.nP + r.nF ∧
      ∃ z, Through (Typed t U s Γ) 0 (r.ctorTy.instL ls) args z := by
  obtain ⟨us,ys,eq⟩ := result
  have fn := row.constructor
  rw [StructRec.ctorTy,Expr.instL_forallTel,eq,typeOf,Expr.instL_appN] at fn ⊢
  obtain ⟨size,path⟩ := Spine.complete (i := 0) (f := .const r.ctorNm ls)
    (us := us.map (VLevel.inst ls)) (ys := ys.map (·.instL ls)) seen (by nofun) agree separate fn obj
  rw [List.length_map,row.length] at size
  exact ⟨size,path⟩

theorem arguments {N : Type} {R : CoreReadback.Book N U} {is : List Expr}
    (row : Row R.theory U R.safety Γ owner r ls ps is)
    (grant : R.theory.allow Features.projections owner)
    (result : ∃ us ys, r.BC = typeOf owner us ys)
    (agree : Domains R.theory U R.safety Γ (.const r.ctorNm ls))
    (separate : Disjoint R.theory U R.safety Γ (.const r.ctorNm ls) owner)
    (seen : Spine R.theory U R.safety Γ x)
    (obj : Revision.Derives R.theory U R.safety Γ x x (typeOf owner ls (ps ++ is))) :
    ReadbackRecords.Arguments R Γ owner r ls ps x := by
  intro xs eq
  rw [typeOf,← Expr.appN_append] at eq
  subst x
  obtain ⟨size,z,path⟩ := constructor_path (args := ps ++ xs) row result agree separate seen obj
  have exactParams : (ps ++ xs).take r.nP = ps := by rw [← row.params,List.take_left]
  refine ⟨?_,⟨z,path⟩,?_⟩
  · rw [List.length_append,row.params] at size
    exact Nat.add_left_cancel size
  · intro j a A B inside selected slot
    exact projected_domain row grant agree size obj path exactParams inside selected slot

end TypedSpine
end Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource
