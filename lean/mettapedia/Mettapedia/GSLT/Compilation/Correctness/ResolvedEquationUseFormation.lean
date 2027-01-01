module

public import Mettapedia.GSLT.Compilation.Correctness.ResolvedEquationUse
import all Mettapedia.GSLT.Compilation.Correctness.ResolvedEquationReading

/-! # Formation is available at every selected law

The signature of an ordinary language contains only nullary sort
declarations. The equation site has no open sort parameters. Thus
each sort in the reconstructed context has an ordinary expression.
Reconstruction of a law gives an equation at a single sort. Reading
these sorts for execution cannot discard a selected declaration.
-/

@[expose] public section

set_option autoImplicit false
namespace Mettapedia.GSLT.Compilation.Correctness.ResolvedEquations.Use

open Mettapedia.OSLF.MeTTaIL Syntax
open Mettapedia.GSLT.LanguageDef.Parametric
open Mettapedia.GSLT.LanguageDef.ModuleSource
open ParametricDecode (heads Declarations)
open ParametricSource (At Read Environment)
open TypedOccurrenceReader (Reading original)
open ScopedEquationExecution (Orientation)
open LbnfDecode (Decode)

variable {notationLanguage l : LanguageDef.Source} {R : Reading l}

private theorem families (r : Reading l) :
    r.source.families = l.types.map fun a => ParametricDecode.Family.mk a [] := by
  obtain ⟨sigs,c,h⟩ := r
  dsimp only
  unfold TypedOccurrenceReader.signature at h
  simp only [bind,Except.bind] at h
  split at h
  · contradiction
  · rename_i raw core
    split at h
    · contradiction
    · cases checked_names h
      unfold CollectionViews.vocabulary at core
      simp only [bind,Except.bind] at core
      repeat' first | contradiction | split at core
      cases checked_names core
      rfl

private theorem nullary {label n} (hit : heads R.source.families label = some n) : n = 0 := by
  obtain ⟨f,found,rfl⟩ := Option.map_eq_some_iff.mp hit
  have inside := List.mem_of_find?_eq_some found
  rw [families] at inside
  obtain ⟨_,_,rfl⟩ := List.mem_map.mp inside
  rfl

variable {H : Sorts} {V : Type}

private theorem closed {s : SortExpr (Parameter [])}
    (ok : s.formed (heads R.source.families) (fun _ => true)) :
    ∃ t, s.toTypeExpr? = some t := by
  induction s using SortExpr.structuralCases with
  | variableCase x => exact (List.not_mem_nil x.property).elim
  | constructorCase c args _ =>
    simp only [SortExpr.formed,Bool.and_eq_true,beq_iff_eq] at ok
    cases List.length_eq_zero_iff.mp (nullary ok.1)
    exact ⟨.base c,rfl⟩
  | arrowCase a b i j =>
    simp only [SortExpr.formed,Bool.and_eq_true] at ok
    obtain ⟨u,hu⟩ := i ok.1
    obtain ⟨v,hv⟩ := j ok.2
    exact ⟨.arrow u v,by simp [SortExpr.toTypeExpr?,hu,hv]⟩
  | binderCase a i =>
    obtain ⟨u,hu⟩ := i (by simpa only [SortExpr.formed] using ok)
    exact ⟨.multiBinder u,by simp [SortExpr.toTypeExpr?,hu]⟩
  | collectionCase k a i =>
    obtain ⟨u,hu⟩ := i (by simpa only [SortExpr.formed] using ok)
    exact ⟨.collection k u,by simp [SortExpr.toTypeExpr?,hu]⟩

private theorem readable (x : Ty (heads R.source.families) (Parameter [])) :
    ∃ a, original x = .ok a := by
  obtain ⟨a,h⟩ := closed x.valid
  exact ⟨a,by simp [original,h]⟩

private theorem traverse {A B : Type} {f : A → Decode B} (one : ∀ a, ∃ b, f a = .ok b)
    (xs : List A) : ∃ ys, xs.mapM f = .ok ys := by
  induction xs with
  | nil => exact ⟨[],by rw [List.mapM_nil]; rfl⟩
  | cons x _ ih =>
    obtain ⟨b,h⟩ := one x
    obtain ⟨bs,k⟩ := ih
    exact ⟨b::bs,by rw [List.mapM_cons,h,k]; rfl⟩

private theorem local_sorts {d : Declarations (heads R.source.families)}
    (E : Environment d (Parameter [])) : ∃ ctx, TypedOccurrenceReader.locals E = .ok ctx := by
  unfold TypedOccurrenceReader.locals
  refine traverse ?_ E.context
  intro p
  obtain ⟨xs,read⟩ := traverse readable (ParametricSource.arity E p).1
  obtain ⟨a,ok⟩ := readable (ParametricSource.arity E p).2
  exact ⟨(p.1,xs,a),by simp [read,ok,bind,Except.bind,pure,Except.pure]⟩

private theorem next {A B : Type} {act : Read H V A} {cont : A → Read H V B} {before after out}
    (ok : (act >>= cont).run before = .ok (out,after)) :
    ∃ a mid, act.run before = .ok (a,mid) ∧ (cont a).run mid = .ok (out,after) := by
  rw [StateT.run_bind] at ok
  cases h : act.run before with
  | error msg => rw [h] at ok; contradiction
  | ok pair =>
    obtain ⟨a,mid⟩ := pair
    rw [h] at ok
    exact ⟨a,mid,rfl,ok⟩

private theorem observation {d : Declarations (heads R.source.families)}
    {E : Environment d (Parameter [])} {x y : Pattern} {before after} {c : At E []}
    (done : (ParametricSource.conclusion E (.equation x y)).run before = .ok (c,after))
    (name : String) : ∃ a, commonSort name c.head = .ok a := by
  rw [ParametricSource.conclusion] at done
  obtain ⟨left,_,_,later⟩ := next done
  obtain ⟨right,_,_,end_⟩ := next later
  cases found : ParametricSource.observe E (.holds .equation) left right none with
  | error msg => rw [found] at end_; contradiction
  | ok result =>
    rw [found] at end_
    cases end_
    unfold ParametricSource.observe at found
    simp only [bind,Except.bind] at found
    split at found
    · contradiction
    · cases found
      obtain ⟨a,ok⟩ := readable left.1
      refine ⟨a,?_⟩
      simp [commonSort,ok,bind,Except.bind,pure,Except.pure]

private theorem reconstructed {d : Declarations (heads R.source.families)}
    {s : EquationFormation.Schema R} {ts result x y}
    (read : ParametricSource.reconstruct d s ts = .ok result) (shape : s.goal = .equation x y)
    (name : String) : ∃ t, commonSort name result.2.head = .ok t := by
  unfold ParametricSource.reconstruct at read
  dsimp only at read
  split at read
  · simp only [bind,Except.bind] at read
    split at read
    · contradiction
    · rename_i pair action
      obtain ⟨body,rest⟩ := pair
      dsimp only at read
      have same : body = result := by
        by_cases exhausted : rest.isEmpty = true
        · erw [ite_eq_left exhausted] at read
          exact Except.ok.inj read
        · erw [ite_eq_right exhausted] at read
          contradiction
      subst result
      obtain ⟨_,_,_,later⟩ := next action
      obtain ⟨term,_,done,final⟩ := next later
      cases final
      rw [shape] at done
      exact observation done name
  · contradiction

private theorem equation_goal {origin q} (f : EquationFormation.ReadingAt R origin q) :
    ∃ x y, f.choice.schema.goal = .equation x y := by
  obtain ⟨_,_,_,_,_,_,prepared⟩ := EquationFormation.prepared R f.exactSource
  unfold ParametricImports.preparedRule at prepared
  simp only [bind,Except.bind] at prepared
  repeat' first | contradiction | split at prepared
  exact ⟨_,_,by rw [← Except.ok.inj prepared]⟩

private theorem parts {s : EquationFormation.Schema R}
    (shape : ∃ x y, s.goal = .equation x y)
    (site : FamilyFormation.Site (EquationFormation.declarations R s)) (name : String) :
    (∃ t, commonSort name site.body.2.head = .ok t) ∧
      ∃ ctx, TypedOccurrenceReader.locals
        (FamilyFormation.Scope (EquationFormation.declarations R s)
          site.position site.arguments) = .ok ctx := by
  obtain ⟨i,args,body,ok⟩ := site
  have zero : i = ⟨0,Nat.zero_lt_succ _⟩ := by
    apply Fin.ext
    have small : i.val < 1 := i.isLt
    exact Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ small)
  subst i
  obtain ⟨x,y,h⟩ := shape
  have read := ((FamilyFormation.validate_iff ..).mp ok).terms
  exact ⟨reconstructed (R := R) (s := s) read h name,local_sorts (R := R) _⟩

/-- Neither the endpoint nor the local declarations introduce another
acceptance condition. The sort is shared by the two orientations. -/
theorem formation_total (v : Visit notationLanguage R) :
    ∃ a, endpoint v = .ok a ∧ ∀ side : Orientation, ∃ ctx,
      formation v side = .ok ⟨a,a,ctx,(v.direction side).demands⟩ := by
  obtain ⟨⟨a,sort⟩,rows,typed⟩ :=
    parts (equation_goal v.formation) v.formation.choice.site v.law.name
  refine ⟨a,sort,fun side => ?_⟩
  let ctx := rows.map fun (x,Δ,t) => (x,((scopes v side).lookup x).getD Δ,t)
  refine ⟨ctx,(formation_iff ..).mpr ⟨sort,rfl,?_,rfl⟩⟩
  simp only [locals,typed]
  rfl

#print axioms formation_total

end Mettapedia.GSLT.Compilation.Correctness.ResolvedEquations.Use
