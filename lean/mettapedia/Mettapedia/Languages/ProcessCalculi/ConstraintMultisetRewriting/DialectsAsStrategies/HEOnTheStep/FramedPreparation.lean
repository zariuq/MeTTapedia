module

public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.DialectsAsStrategies.HEOnTheStep.FramedMachines

/-!
# Preparatory control for a framed machine

A preparatory instruction has a local pop/push footprint. It may stay in
preparation or enter ordinary control. It cannot publish, and ordinary
control does not acquire any extra moves. The world, continuation cells,
and ordered answer history are shared rather than recreated at entry.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.DialectsAsStrategies.HEOnTheStep

open Mettapedia.Machines.ProgressObservation (observePath)

namespace FramedPreparation

variable {W P C F A : Type}

/-- One instruction names only the stack prefix it consumes and produces. -/
abbrev Instruction (W P C F : Type) := W → P → List F → W → (P ⊕ C) → List F → Prop

def machine (ordinary : FramedMachine W C F A) (prepare : Instruction W P C F) :
    FramedMachine W (P ⊕ C) F A where
  transition world before reached after :=
    match before.1, after.1 with
    | .inl work, destination =>
      ∃ pop push base, before.2 = pop ++ base ∧ after.2 = push ++ base ∧
        prepare world work pop reached destination push
    | .inr control, .inr destination => ordinary.transition world (control, before.2) reached (destination, after.2)
    | .inr _, .inl _ => False
  publish
    | .inl _ => none
    | .inr control => (ordinary.publish control).map (fun (answer, next) => (answer, .inr next))

def ordinaryConfig (P : Type) (configuration : Config W C F A) : Config W (P ⊕ C) F A :=
  ⟨configuration.world, .inr configuration.control, configuration.stack, configuration.emitted⟩

theorem local_of_local (ordinary : FramedMachine W C F A) (prepare : Instruction W P C F)
    (locality : ordinary.Local) : (machine ordinary prepare).Local := by
  intro world reached control destination stack next moved
  cases control with
  | inl work =>
    obtain ⟨pop,push,base,before,after,executed⟩ := moved
    exact ⟨pop,push,base,before,after,fun suffix => ⟨pop,push,suffix,rfl,rfl,executed⟩⟩
  | inr control =>
    cases destination with
    | inl _ => exact False.elim moved
    | inr destination =>
      obtain ⟨pop,push,base,before,after,framed⟩ := locality
        (show ordinary.transition world (control,stack) reached (destination,next) from moved)
      exact ⟨pop,push,base,before,after,fun suffix => framed suffix⟩

theorem preparation_step {ordinary : FramedMachine W C F A} {prepare : Instruction W P C F}
    {world reached : W} {work : P} {out : P ⊕ C} {pop push : List F}
    (instruction : prepare world work pop reached out push) (base : List F) (history : List A) :
    (machine ordinary prepare).Step ⟨world,.inl work,pop ++ base,history⟩
      ⟨reached,out,push ++ base,history⟩ :=
  .internal ⟨pop,push,base,rfl,rfl,instruction⟩

theorem ordinary_step {ordinary : FramedMachine W C F A} {prepare : Instruction W P C F} {before after : Config W C F A}
    (move : ordinary.Step before after) :
    (machine ordinary prepare).Step (ordinaryConfig P before) (ordinaryConfig P after) := by
  cases move with
  | internal moved => exact .internal moved
  | publish emitted =>
    apply FramedMachine.Step.publish
    simp only [machine, emitted, Option.map_some]

/-- Once ordinary control is reached, an added instruction cannot offer
an alternative or change the publication. -/
theorem reflects_ordinary_step {ordinary : FramedMachine W C F A} {prepare : Instruction W P C F}
    {before : Config W C F A} {after : Config W (P ⊕ C) F A}
    (move : (machine ordinary prepare).Step (ordinaryConfig P before) after) :
    ∃ destination, after = ordinaryConfig P destination ∧ ordinary.Step before destination := by
  obtain ⟨world,control,stack,history⟩ := before
  cases move with
  | @internal _ reached _ destination _ pushed _ moved =>
    cases destination with
    | inl _ => exact False.elim moved
    | inr destination => exact ⟨⟨reached,destination,pushed,history⟩,rfl,.internal moved⟩
  | publish published =>
    change (ordinary.publish control).map (fun (a,next) => (a, Sum.inr next)) = some _ at published
    cases reply : ordinary.publish control with
    | none => simp [reply] at published
    | some pair =>
      obtain ⟨a,next⟩ := pair
      simp only [reply, Option.map_some, Option.some.injEq, Prod.mk.injEq] at published
      obtain ⟨rfl,rfl⟩ := published
      exact ⟨⟨world,next,[],history ++ [a]⟩,rfl,.publish reply⟩

theorem any_preparation_preserves_history {ordinary : FramedMachine W C F A} {prepare : Instruction W P C F}
    {world : W} {work : P} {stack : List F} {history : List A} {after : Config W (P ⊕ C) F A}
    (move : (machine ordinary prepare).Step ⟨world,.inl work,stack,history⟩ after) :
    after.emitted = history := by
  cases move with
  | internal _ => rfl
  | publish emitted => cases emitted

/-- One physical path runs the preparation and the ordinary continuation.
The word is read from its actual firings, not recovered from a final bag. -/
theorem prepared_path_fires {ordinary : FramedMachine W C F A} {prepare : Instruction W P C F}
    (locality : ordinary.Local) {start : Config W (P ⊕ C) F A} {boundary finish : Config W C F A}
    (preparing : Relation.ReflTransGen (machine ordinary prepare).Step start (ordinaryConfig P boundary))
    (running : Relation.ReflTransGen ordinary.Step boundary finish) :
    ∃ (first last : Fired (machine ordinary prepare)) (path : Quiver.Path first last),
      Represents first start ∧ Represents last (ordinaryConfig P finish) ∧
      observePath (publication (machine ordinary prepare)) path = finish.emitted.drop start.emitted.length := by
  have rest := Relation.ReflTransGen.lift (ordinaryConfig P)
    (fun _ _ step => ordinary_step (prepare := prepare) step) _ _ running
  have entire := preparing.trans rest
  obtain ⟨initial,represented⟩ := exists_represents start
  obtain ⟨_,word,trace⟩ := (machine ordinary prepare).path_has_answerTrace entire
  obtain ⟨last,path,finished,_,read⟩ := answerTrace_fires (local_of_local ordinary prepare locality) represented trace
  have history := FramedMachine.answerTrace_emitted trace
  change finish.emitted = start.emitted ++ word at history
  refine ⟨initial,last,path,represented,finished,?_⟩
  rw [read, history, List.drop_left]

#print axioms local_of_local
#print axioms reflects_ordinary_step
#print axioms any_preparation_preserves_history
#print axioms prepared_path_fires

end FramedPreparation

end Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.DialectsAsStrategies.HEOnTheStep
