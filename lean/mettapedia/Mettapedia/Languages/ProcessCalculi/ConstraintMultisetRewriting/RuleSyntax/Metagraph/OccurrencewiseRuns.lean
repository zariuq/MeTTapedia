module

public import Mettapedia.Logic.Relation.Normalization
public import Mathlib.Data.Finset.Basic
public import Mathlib.Logic.Function.Basic

/-! # Independent changes to finitely many stored occurrences
A finite sequence of one-occurrence edits is exactly a sequence at each
live occurrence, with every other label untouched. This uses no rank,
normal form, or scheduling choice. Equal-valued occurrences are independent
coordinates; the theorem does not deduplicate them. -/

@[expose] public section
namespace Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.OccurrencewiseRuns
open Relation
variable {O A : Type} [DecidableEq O] (D : Finset O) (R : A → A → Prop)

def Step (s t : O → A) := ∃ i ∈ D, ∃ v, R (s i) v ∧ t = Function.update s i v

theorem project {s t : O → A} (h : ReflTransGen (Step D R) s t) :
    (∀ i ∈ D, ReflTransGen R (s i) (t i)) ∧ ∀ i ∉ D, s i = t i := by
  induction h with
  | refl => exact ⟨fun _ _ => .refl,fun _ _ => rfl⟩
  | tail _ step ih =>
    obtain ⟨i,hi,v,edit,rfl⟩ := step
    constructor
    · intro j hj; by_cases eq : j = i
      · subst j; simpa using (ih.1 i hi).tail edit
      · simpa [Function.update_of_ne eq] using ih.1 j hj
    · intro j hj; have diff : j ≠ i := fun eq => hj (eq ▸ hi)
      simpa [Function.update_of_ne diff] using ih.2 j hj

theorem lift_one (s : O → A) (i : O) (active : i ∈ D) {a b : A} (h : ReflTransGen R a b) :
    ReflTransGen (Step D R) (Function.update s i a) (Function.update s i b) := by
  induction h with
  | refl => exact .refl
  | tail _ e ih => exact ih.tail ⟨i,active,_,by simpa using e,by simp⟩

private theorem enlarge {D U : Finset O} (sub : D ⊆ U) {s t : O → A}
    (h : ReflTransGen (Step D R) s t) : ReflTransGen (Step U R) s t := by
  induction h with
  | refl => exact .refl
  | tail _ step ih =>
    obtain ⟨i,hi,v,edit,rfl⟩ := step; exact ih.tail ⟨i,sub hi,v,edit,rfl⟩

theorem assemble (s t : O → A) (runs : ∀ i ∈ D, ReflTransGen R (s i) (t i)) (outside : ∀ i ∉ D, s i = t i) :
    ReflTransGen (Step D R) s t := by
  induction D using Finset.induction_on generalizing s with
  | empty => have eq : s = t := funext (fun i => outside i (by simp)); exact eq ▸ .refl
  | @insert i d absent ih =>
    have first : ReflTransGen (Step (insert i d) R) s (Function.update s i (t i)) := by
      simpa using lift_one (insert i d) R s i (Finset.mem_insert_self i d) (runs i (by simp))
    apply first.trans
    apply enlarge R (Finset.subset_insert i d)
    apply ih
    · intro j hj
      have ne : j ≠ i := fun eq => absent (eq ▸ hj)
      simpa [Function.update_of_ne ne] using runs j (Finset.mem_insert_of_mem hj)
    · intro j hj
      by_cases eq : j = i
      · subst j; simp
      · simpa [Function.update_of_ne eq] using outside j (by simp [eq,hj])

theorem runs_exact (s t : O → A) :
    ReflTransGen (Step D R) s t ↔ (∀ i ∈ D, ReflTransGen R (s i) (t i)) ∧ ∀ i ∉ D, s i = t i :=
  ⟨project D R,fun ⟨inner,outer⟩ => assemble D R s t inner outer⟩

theorem confluent (conf : Mettapedia.Logic.Relation.Confluent R) : Mettapedia.Logic.Relation.Confluent (Step D R) := by
  classical
  intro s l r left right
  obtain ⟨ls,lo⟩ := project D R left
  obtain ⟨rs,ro⟩ := project D R right
  have join (i : O) (hi : i ∈ D) := conf _ _ _ (ls i hi) (rs i hi)
  let t (i : O) := if hi : i ∈ D then (join i hi).choose else s i
  exact ⟨t,assemble D R l t (fun i hi => by simpa [t,hi] using (join i hi).choose_spec.1)
    (fun i hi => by simpa [t,hi] using (lo i hi).symm),
    assemble D R r t (fun i hi => by simpa [t,hi] using (join i hi).choose_spec.2)
      (fun i hi => by simpa [t,hi] using (ro i hi).symm)⟩

/-- A nonempty space also reflects confluence: it can run either branch
at one fixed occurrence. The empty space alone cannot witness any fork. -/
theorem confluent_iff (live : D.Nonempty) :
    Mettapedia.Logic.Relation.Confluent (Step D R) ↔ Mettapedia.Logic.Relation.Confluent R := by
  refine ⟨?_,confluent D R⟩
  intro conf x a b left right
  obtain ⟨i,hi⟩ := live
  let src : O → A := fun _ => x
  obtain ⟨t,l,r⟩ := conf _ _ _ (lift_one D R src i hi left) (lift_one D R src i hi right)
  exact ⟨t i,by simpa using (project D R l).1 i hi,by simpa using (project D R r).1 i hi⟩

end Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.OccurrencewiseRuns
