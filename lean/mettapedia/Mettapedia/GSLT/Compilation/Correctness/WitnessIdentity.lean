module

public import Mettapedia.GSLT.Compilation.Correctness.WitnessComposition

/-!
# Identity on valid proof trees

Each initial assignment has one value per matched variable. A merge
retains a single value at an existing key. A quantified premise first
shadows its local key. These facts give the distinctness needed to
read each proof from its assignments in its own declaration order.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.ReplacementInterpretations

open Mettapedia.OSLF.MeTTaIL Syntax Match ReferenceStep
open MatchOrder (Names keys pattern)
open Control.OperatorTemplates (Action term compose applied unit)

theorem Assignment.identity {bs : Bindings} (h : (keys bs).Nodup) : Assignment [] bs bs :=
  ⟨h,by simp [unit]⟩

namespace Readback

private theorem distinct {xs : Names} (h : xs.Nodup) (ys : Names) :
    (MatchOrder.merge xs ys).Nodup := by
  induction ys generalizing xs with
  | nil => exact h
  | cons y ys ih =>
    rw [MatchOrder.merge]
    apply ih
    split
    · exact h
    · exact List.nodup_cons.mpr ⟨by assumption,h⟩

private theorem names (x : Pattern) : (pattern x).Nodup := by
  have args (xs : List Pattern) (good : ∀ p ∈ xs, (pattern p).Nodup)
      (tail : Names) (ok : tail.Nodup) : (MatchOrder.fields xs tail).Nodup := by
    cases xs with
    | nil => exact ok
    | cons hd rest => exact distinct (good _ List.mem_cons_self) _
  induction x using Pattern.inductionOn with
  | hfvar | hbvar => simp [pattern]
  | hlambda _ _ ih | hmultiLambda _ _ _ ih => exact ih
  | hsubst _ _ left _ => exact distinct left _
  | happly _ _ ih => exact args _ ih [] .nil
  | hcollection k xs tail ih =>
    rw [pattern]
    split
    · exact distinct (args _ ih [] .nil) _
    · exact args _ ih _ (by cases tail <;> simp)

variable {env : Engine.RelationEnv} {l : Syntax.LanguageDef.Source} {T : Setoid Pattern}

mutual
theorem self {x y : Pattern} (d : Witness)
    (ok : StepValid env l x d y (.equational T)) : Carries [] id d d := by
  cases ok with
  | equationalRule present hit yes _ =>
    have first := Assignment.identity (bs := _) ((MatchOrder.head hit).symm ▸ names _)
    exact .rule _ first (selfPorts _ first yes)
termination_by sizeOf d

theorem selfPremise {site : Frame} {bs out : Bindings} {p : Premise}
    (d : Witness) (input : Assignment [] bs bs)
    (ok : Inputs.PremiseValid .schematic env l site bs p d out (.equational T)) :
    Carries [] id d d ∧ Assignment [] out out := by
  cases ok with
  | equationalFreshness fresh =>
    change _ ∈ Guard.fresh _ _ _ at fresh
    unfold Guard.fresh at fresh
    split at fresh
    · split at fresh
      · obtain rfl := List.mem_singleton.mp fresh
        exact ⟨.base input,input⟩
      · contradiction
    · contradiction
  | equationalQuery query =>
    obtain ⟨_,_,_,_,_,_,done⟩ := query
    have result : Assignment [] out out := Assignment.identity (by
      rw [MatchOrder.merged (test := (· == ·)) done]; exact distinct input.unique _)
    exact ⟨.base result,result⟩
  | equationalStep _ _ _ child _ seen merged =>
    obtain ⟨_,_,hit⟩ := seen
    obtain ⟨_,known,eq⟩ := Option.bind_eq_some_iff.mp merged
    have output := Assignment.identity (bs := _) ((MatchOrder.output hit).symm ▸ names _)
    have result : Assignment [] out out := Assignment.identity (by
      rw [MatchOrder.merged (test := Frame.agrees) eq,MatchOrder.at_request known]
      exact distinct (distinct input.unique _) _)
    refine ⟨?_,result⟩
    simpa only [unit] using Carries.step _ (self _ child) output result
  | equationalForAll _ every =>
    exact ⟨.all (selfMembers _ input every),input⟩
termination_by sizeOf d

theorem selfPorts {site : Frame} {bs out : Bindings} {ps : List Premise}
    (ds : List Witness) (input : Assignment [] bs bs)
    (ok : Inputs.PremisesValid .schematic env l site bs ps ds out (.equational T)) :
    List.Forall₂ (Carries [] id) ds ds := by
  cases ok with
  | equationalNil => exact .nil
  | equationalCons h t =>
    obtain ⟨one,middle⟩ := selfPremise _ input h
    exact .cons one (selfPorts _ middle t)
termination_by sizeOf ds

theorem selfMembers {site : Frame} {bs : Bindings} {p : Premise}
    {x : String} {xs : List Pattern} (ds : List Witness) (input : Assignment [] bs bs)
    (ok : Inputs.ForAllValid .schematic env l site bs x p xs ds (.equational T)) :
    List.Forall₂ (Carries [] id) ds ds := by
  cases ok with
  | equationalNil => exact .nil
  | equationalCons h t =>
    refine .cons (selfPremise _ ?_ h).1 (selfMembers _ input t)
    simpa only [unit] using input.shadow x _
termination_by sizeOf ds
end

theorem identity {x y : Pattern} {d : Witness} (ok : StepValid env l x d y) :
    transfer [] id l env l env x d = some (d,y) := by
  apply (transfer_iff ..).mpr
  exact ⟨y,ok,self _ (stepValid_equational_of_presentation ⊥ d ok),by rw [unit,unit];exact ok,unit _⟩

#print axioms identity

end Readback
end Mettapedia.GSLT.Compilation.Correctness.ReplacementInterpretations
