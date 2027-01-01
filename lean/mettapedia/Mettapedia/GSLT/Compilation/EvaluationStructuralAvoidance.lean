module

public import Mettapedia.GSLT.Compilation.EvaluationStructuralConvergence
public import Mettapedia.GSLT.Compilation.EvaluationStructuralValueMust

/-! # Source witnesses of infinite avoidance on the emitted evaluator

A finite set of undemanded redexes can witness failure of a must query even
when some of its members also have successful derivations. The test only
requires one successor inside the set for each member.
-/

@[expose] public section

set_option autoImplicit false
namespace Mettapedia.GSLT.Compilation.EvaluationStructuralValues.Physical
open Mettapedia.OSLF.MeTTaIL Syntax ReferenceStep
open EvaluationMachineLowering
open BindingExecution (Object)
open LanguageDef.WellSorted
open InevitableObservation (Inevitable)

def avoids (p : Program) (sort : String) (ts : List Pattern) : Bool :=
  ts.all fun t => match t with
    | .apply h _ =>
      checkOpenPatternWellSorted p.language FreeTypeContext.empty [] (.base sort) t &&
      (p.code.fields h).isNone && (p.code.demand.order h).isEmpty &&
      (p.scan t).any (fun row => ts.contains row.2)
    | _ => false

private theorem avoiding_set {A : Type} {step : A → A → Prop} {hit safe : A → Prop}
    (apart : ∀ x, safe x → ¬hit x) (move : ∀ x, safe x → ∃ y, step x y ∧ safe y)
    {x : A} (inSet : safe x) : ¬ Inevitable step hit x := by
  intro must
  induction must with
  | hit h => exact apart _ inSet h
  | progress _ _ ih => obtain ⟨y,edge,kept⟩ := move _ inSet; exact ih y edge kept

private theorem avoiding_step {p : Program} {n : Layout} {l : LanguageDef.Source} (guest target : Engine.RelationEnv)
    (ok : executionCheck p n l = true) {sort : String} {ts : List Pattern} (checked : avoids p sort ts = true)
    {t : Pattern} (inSet : t ∈ ts) (k : Pattern) :
    Fixed.Step target l (.apply (n.eval sort) [t,k]) (.apply (n.reduce sort) [t,k]) ∧
      ∃ u ∈ ts, Fixed.Step target l (.apply (n.reduce sort) [t,k]) (.apply (n.eval sort) [u,k]) := by
  have observed := List.all_eq_true.mp checked t inSet
  cases t with
  | apply h xs =>
    obtain ⟨⟨⟨typed,active⟩,lazy_⟩,next⟩ := (by simpa only [Bool.and_eq_true,Option.isNone_iff_eq_none,List.isEmpty_iff] using observed :
      ((checkOpenPatternWellSorted p.language FreeTypeContext.empty [] (.base sort) (.apply h xs) = true ∧
        p.code.fields h = none) ∧ p.code.demand.order h = []) ∧ _)
    obtain ⟨g,found,rfl,_,cat,args⟩ := hasType_apply_inversion (checkOpenPatternWellSorted_sound typed).1
    obtain rfl := TypeExpr.base.inj cat
    have row := List.all_eq_true.mp ok g found
    obtain ⟨enter,table⟩ := (by simpa [executionRow,lazy_,active,entryAction,resumes,Bool.and_eq_true] using row :
      wholeMove n l g (n.eval g.category) (n.reduce g.category) = true ∧
        ScopedContraction.table n p.language l g.category g.label = true)
    obtain ⟨⟨proof,u⟩,output,kept⟩ := List.any_eq_true.mp next
    exact ⟨((whole_only_reading (mode := .literal) enter target args (checkOpenPatternWellSorted_sound typed).2.1 k).one_iff _).mpr rfl,
      u, List.contains_iff_mem.mp kept,
      (ScopedContraction.step_iff table target guest xs k _).mpr ⟨u,⟨proof,(p.accurate guest ..).mp output⟩,rfl⟩⟩
  | _ => contradiction

theorem not_must_of_avoids {p : Program} {n : Layout} {l : LanguageDef.Source} (guest target : Engine.RelationEnv)
    (ok : executionCheck p n l = true) {sort : String} {ts : List Pattern} (checked : avoids p sort ts = true)
    {t : Pattern} (start : t ∈ ts) (k : Pattern) :
    ¬ Inevitable (Fixed.Step target l) (fun x => ∃ v, x = value n sort v) (.apply (n.eval sort) [t,k]) := by
  let safe (x : Pattern) := ∃ a ∈ ts, x = .apply (n.eval sort) [a,k] ∨ x = .apply (n.reduce sort) [a,k]
  apply avoiding_set (safe := safe) _ _ ⟨t,start,Or.inl rfl⟩
  · rintro x ⟨a,_,rfl | rfl⟩ ⟨v,published⟩ <;> simp [value] at published
  · rintro x ⟨a,mem,rfl | rfl⟩
    · exact ⟨_,(avoiding_step guest target ok checked mem k).1,a,mem,Or.inr rfl⟩
    · obtain ⟨b,inSet,move⟩ := (avoiding_step guest target ok checked mem k).2
      exact ⟨_,move,b,inSet,Or.inl rfl⟩

end Mettapedia.GSLT.Compilation.EvaluationStructuralValues.Physical
