module

public import Mettapedia.GSLT.LanguageDef.Collections.TypedCalls.HEPullSymbolComparison
public import Mettapedia.Languages.MeTTa.HE.ClassTypeComparison
public import Mettapedia.Languages.MeTTa.HE.ContextualUnificationFrame

@[expose] public section

/-!
# Pull comparisons at a reached type class

A free variable or a free alias class extends the frame; a class already
carrying closed types compares against its retained value. A mismatch in
that class is definitive and allows backtracking. Remaining structural
comparisons need their own unification evidence.
-/

set_option autoImplicit false

namespace Mettapedia.GSLT.LanguageDef.Collections.TypedCalls.HEPullClassComparison

open Mettapedia.Languages.MeTTa.HE
open Mettapedia.Languages.MeTTa.OSLFCore (Atom)
open Spec.Eval Spec.Eval.Completed Spec.Type
open Spec.Type.Presentation (TypeSubst)
open ClassTypeComparison (Closed)
open HEImportedPullApplicability (Comparison)
open Spec.Type.MatchModels (Widens)

instance (value : Atom) : Decidable (Closed value) :=
  inferInstanceAs (Decidable (Spec.Type.Presentation.TypeSubst.typeVars value = []))

instance (before : Bindings) (name : String) :
    Decidable (∀ prior ∈ before.classValues name, Closed prior) := List.decidableBAll _ _

/-- The raw constraint mentions the original variable. The contextual write
addresses its free representative, which may be a different variable. -/
def constrainFreeClass (policy : Policy) (before : Frame) (name representative : String) (value : Atom)
    (closed : Closed value) (notUndefined : value ≠ Atom.undefinedType) (notAtom : value ≠ Atom.atomType)
    (unvalued : before.bindings.classValues name = [])
    (resolved : Entry.Value.resolve before.environment name = .var representative) :
    {after : Frame // Frame.TypeRenewRel policy (.var name) value before after ∧
      Frame.TypeRenewRel policy value (.var name) before after ∧
      after.bindings = before.bindings.assign name value} := by
  let output := before.bindings.assign name value
  let environment := Entry.Value.bind policy.rebuilding before.environment representative (.ofAtom value)
  have supply := ClassTypeComparison.source_iff before.bindings name value closed notUndefined notAtom
    (by simp [unvalued]) output
  have present : output ∈ ClassTypeComparison.compare before.bindings name value := by
    simp [output, ClassTypeComparison.compare, unvalued]
  have materialized : Entry.Value.substitute policy.rebuilding (Entry.Value.resolve before.environment)
      (.ofAtom (.var name)) = .var representative := by
    simp only [Entry.Value.ofAtom, Entry.Value.substitute, resolved]
  have valueFixed : Entry.Value.substitute policy.rebuilding (Entry.Value.resolve before.environment)
      (.ofAtom value) = .ofAtom value := by
    apply ContextualUnificationFrame.closed_read policy before
    simpa only [Entry.Value.erase_ofAtom] using (show TypeSubst.typeVars value = [] from closed)
  have absent : representative ∉ TypeSubst.typeVars (Entry.Value.ofAtom value).erase := by
    simpa only [Entry.Value.erase_ofAtom, show TypeSubst.typeVars value = [] from closed] using
      (List.not_mem_nil (a := representative))
  have nonvar : ∀ other, (Entry.Value.ofAtom value).erase ≠ .var other := by
    intro other same
    rw [Entry.Value.erase_ofAtom] at same
    simp [ClassTypeComparison.Closed, same, TypeSubst.typeVars] at closed
  have forward : Entry.Value.UnifyRel policy.rebuilding before.environment
      (.ofAtom (.var name)) (.ofAtom value) environment := by
    apply Entry.Value.UnifyRel.ordinary
    rw [materialized, valueFixed]
    exact .bindLeft absent
  have reverse : Entry.Value.UnifyRel policy.rebuilding before.environment
      (.ofAtom value) (.ofAtom (.var name)) environment := by
    apply Entry.Value.UnifyRel.ordinary
    rw [materialized, valueFixed]
    exact .bindRight nonvar absent
  have ordinary : ¬ Widens (.var name) value := by
    unfold Widens
    rintro (bad | bad | bad | bad)
    · cases bad
    · cases bad
    · exact notUndefined bad
    · exact notAtom bad
  let reached := HEPullApplicability.checkedStructuralFrame policy before (.var name) value output environment
    (supply.1.mpr present) ordinary forward
  have other : policy.matching.Rel value (.var name) before.bindings reached.val.bindings := by
    rw [reached.property.2]
    cases policy.matching with
    | raw => exact supply.2.mpr present
    | finite =>
      refine ⟨supply.2.mpr present, ?_⟩
      rw [← reached.property.2]
      exact reached.val.certified.satisfiable
  exact ⟨reached.val, reached.property.1, .unified other reverse, reached.property.2⟩

def variableFamily (policy : Policy) (before : Frame) (name : String) (value : Atom) : Option (List Frame) :=
  if typed : Closed value ∧ value ≠ Atom.undefinedType ∧ value ≠ Atom.atomType then
    match values : before.bindings.classValues name with
    | [] =>
      match resolved : Entry.Value.resolve before.environment name with
      | .var representative => some [(constrainFreeClass policy before name representative value
          typed.1 typed.2.1 typed.2.2 values resolved).val]
      | _ => none
    | prior :: _ =>
      if ∀ previous ∈ before.bindings.classValues name, Closed previous then
        some (if prior = value then [before] else [])
      else none
  else none

noncomputable def variableDepth (before : Bindings) (name : String) (value : Atom) : Nat :=
  match before.classValues name with
  | [] => 0
  | prior :: _ => sizeOf prior + sizeOf value + 2

abbrev Checked (policy : Policy) (before : Frame) (left right : Atom) (frames : List Frame) :=
  ∃ answer, TypeCheckRel policy left before right answer ∧ frames = checkedFrames [answer]

private theorem variable_exact (policy : Policy) (before : Frame) (name : String) (value : Atom)
    (frames : List Frame) (returned : variableFamily policy before name value = some frames) :
    Checked policy before (.var name) value frames ∧ Checked policy before value (.var name) frames ∧
      (∀ depth, variableDepth before.bindings name value ≤ depth →
        frames.map Frame.bindings = matchTypes (.var name) value before.bindings (depth + 2) ∧
        frames.map Frame.bindings = matchTypes value (.var name) before.bindings (depth + 2)) := by
  unfold variableFamily at returned
  split at returned
  next typed =>
    split at returned
    next empty =>
      split at returned
      next representative resolved =>
        let assigned := constrainFreeClass policy before name representative value typed.1 typed.2.1 typed.2.2 empty resolved
        have same : frames = [assigned.val] := (Option.some.inj returned).symm
        subst frames
        refine ⟨⟨_, .accepted assigned.property.1, rfl⟩,
          ⟨_, .accepted assigned.property.2.1, rfl⟩, ?_⟩
        intro depth _
        obtain ⟨left, right⟩ := ClassTypeComparison.ordered_family before.bindings name value depth
          typed.1 typed.2.1 typed.2.2 (by simp [empty]) (by simp [empty])
        exact ⟨by rw [left]; simp [ClassTypeComparison.compare, empty, assigned.property.2.2],
          by rw [right]; simp [ClassTypeComparison.compare, empty, assigned.property.2.2]⟩
      all_goals cases returned
    next prior rest members =>
      split at returned
      next closedValues =>
          simp only [Option.some.injEq] at returned
          obtain ⟨valuation, model⟩ := before.certified.satisfiable
          have coherent := ClassTypeComparison.coherent_of_model before.bindings name model closedValues
          have raw (depth : Nat) (enough : variableDepth before.bindings name value ≤ depth) :=
            ClassTypeComparison.ordered_family before.bindings name value depth typed.1 typed.2.1 typed.2.2
              coherent (by
                intro head tail same
                have twins := members.symm.trans same
                obtain ⟨rfl, rfl⟩ := List.cons.inj twins
                simpa only [variableDepth, members] using enough)
          have source := ClassTypeComparison.source_iff before.bindings name value typed.1 typed.2.1 typed.2.2 coherent
          by_cases same : prior = value
          · simp only [ite_eq_left same] at returned
            subst frames
            have present : before.bindings ∈ ClassTypeComparison.compare before.bindings name value := by
              simp [ClassTypeComparison.compare, members, same]
            have fwd := before.preserved_type_match policy ((source before.bindings).1.mpr present)
            have rev := before.preserved_type_match policy ((source before.bindings).2.mpr present)
            refine ⟨⟨_, .accepted (.unchanged fwd), rfl⟩, ⟨_, .accepted (.unchanged rev), rfl⟩, ?_⟩
            intro depth enough
            obtain ⟨left, right⟩ := raw depth enough
            exact ⟨by rw [left]; simp [ClassTypeComparison.compare, members, same],
              by rw [right]; simp [ClassTypeComparison.compare, members, same]⟩
          · simp only [ite_eq_right same] at returned
            subst frames
            have missing : ClassTypeComparison.compare before.bindings name value = [] := by
              simp [ClassTypeComparison.compare, members, same]
            have noLeft : ∀ output, ¬policy.matching.Rel (.var name) value before.bindings output := by
              intro output matched
              have present := (source output).1.mp matched.source
              simp [missing] at present
            have noRight : ∀ output, ¬policy.matching.Rel value (.var name) before.bindings output := by
              intro output matched
              have present := (source output).2.mp matched.source
              simp [missing] at present
            refine ⟨⟨_, .rejected noLeft, rfl⟩, ⟨_, .rejected noRight, rfl⟩, ?_⟩
            intro depth enough
            obtain ⟨left, right⟩ := raw depth enough
            exact ⟨(left.trans missing).symm, (right.trans missing).symm⟩
      next _ => cases returned
  next _ => cases returned

def nonclosedFamily (policy : Policy) (before : Frame) : Atom → Atom → Option (List Frame)
  | .var name, value => variableFamily policy before name value
  | value, .var name => variableFamily policy before name value
  | _, _ => none

def family (policy : Policy) (before : Frame) (left right : Atom) : Option (List Frame) :=
  match HEPullSymbolComparison.closedFamily before left right with
  | some frames => some frames
  | none => nonclosedFamily policy before left right

/-- Rejection is absence in the independent source judgment; approval uses
the exact contextual frame at this reached occurrence. -/
theorem checked_family (policy : Policy) (before : Frame) (left right : Atom) (frames : List Frame)
    (returned : family policy before left right = some frames) : Checked policy before left right frames := by
  cases closedAnswer : HEPullSymbolComparison.closedFamily before left right with
  | some known =>
    simp only [family, closedAnswer, Option.some.injEq] at returned
    exact HEPullSymbolComparison.checked_family policy before left right frames (closedAnswer.trans (congrArg some returned))
  | none =>
    simp only [family, closedAnswer] at returned
    have fwd (name : String) (value : Atom) (known : variableFamily policy before name value = some frames) :
        Checked policy before (.var name) value frames := (variable_exact policy before name value frames known).1
    have rev (name : String) (value : Atom) (known : variableFamily policy before name value = some frames) :
        Checked policy before value (.var name) frames := (variable_exact policy before name value frames known).2.1
    cases left <;> cases right <;> simp only [nonclosedFamily] at returned
    all_goals first | exact fwd _ _ returned | exact rev _ _ returned | cases returned

theorem ordered_variable_family (policy : Policy) (before : Frame) (name : String) (value : Atom)
    (frames : List Frame) (returned : variableFamily policy before name value = some frames)
    (depth : Nat) (enough : variableDepth before.bindings name value ≤ depth) :
    frames.map Frame.bindings = matchTypes (.var name) value before.bindings (depth + 2) ∧
    frames.map Frame.bindings = matchTypes value (.var name) before.bindings (depth + 2) :=
  (variable_exact policy before name value frames returned).2.2 depth enough

def comparison (policy : Policy) : Comparison (List Frame) :=
  Comparison.ofFamily fun thread before left right => .pure (family policy before left right, thread)

/-- This is also a comparison instance for the independent batched plan.
Only a returned empty family licenses negative type evidence. -/
def readings (policy : Policy) (operator operand : HEOrderedApplicability.Lookup) :
    HEOrderedApplicability.Readings policy where
  operator := operator
  infer := operand
  compare := fun left right before frames => family policy before left right = some frames
  negative := by
    intro left right before returned
    obtain ⟨answer, checked, shape⟩ := checked_family policy before left right [] returned
    cases checked with
    | rejected absent => exact absent
    | accepted _ => simp [checkedFrames] at shape
  positive := by
    intro left right before frames returned frame member
    obtain ⟨answer, checked, rfl⟩ := checked_family policy before left right frames returned
    cases checked with
    | rejected _ => simp [checkedFrames] at member
    | accepted renewed =>
      obtain rfl := List.mem_singleton.mp (show frame ∈ [_] from member)
      exact renewed

#print axioms checked_family
#print axioms ordered_variable_family

end Mettapedia.GSLT.LanguageDef.Collections.TypedCalls.HEPullClassComparison

end
