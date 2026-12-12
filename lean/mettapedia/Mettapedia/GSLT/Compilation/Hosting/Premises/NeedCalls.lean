module

public import Mettapedia.GSLT.Compilation.Hosting.Premises.CallReturn
public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.Step.ProgramNeedSource

/-! # Sequential call by need with private returns

The reference semantics threads the heap through calls. A force marks
one allocation busy; its private return closes over that location and
settles it in the returned heap. A later demand reads the settled value.
The heap in this model describes the state seen by each call. A native
occurrence-store implementation can carry the allocation identity and
perform the relevant cell edits in its current store.
-/

@[expose] public section

set_option autoImplicit false
namespace Mettapedia.GSLT.Compilation.Hosting.Premises.NeedCalls
open CallReturn (Body Evaluation Walk walk_iff)
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.ProgramNeed
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.ProgramRows (Sx)

inductive Request where
  | eval (heap : Heap) (code : NEx)
  | apply (heap : Heap) (argument : Sx)

abbrev Reply := Heap × Sx
abbrev Settlement := Heap × Nat
abbrev Code := Body Request Reply Settlement

inductive Site where
  | value
  | pair
  | application
  | equation (ordinal : Nat)
  | allocate (location : Nat)
  | cached (location : Nat)
  | force (location : Nat)

def forward (request : Request) : Code := .invoke request .yield

inductive Entry (prog : Program) : Request → Site → Code → Prop where
  | value (heap : Heap) (value : Sx) : Entry prog (.eval heap (.val value)) .value (.yield (heap,value))
  | pair (heap : Heap) (a b : NEx) : Entry prog (.eval heap (.pair a b)) .pair
      (.invoke (.eval heap a) fun (afterA,v) => .invoke (.eval afterA b) fun (afterB,w) => .yield (afterB,.cell v w))
  | application (heap : Heap) (argument : NEx) : Entry prog (.eval heap (.call argument)) .application
      (.invoke (.eval heap argument) fun (after,value) => forward (.apply after value))
  | equation {heap : Heap} {value : Sx} (j : Fin prog.length) (θ : Nat → Sx)
      (matched : (prog.get j).lhs.inst θ = value) : Entry prog (.apply heap value) (.equation j.val)
        (forward (.eval heap (instE θ (prog.get j).rhs)))
  | allocate {heap : Heap} {location : Nat} {code scope : NEx} (fresh : heap location = .empty) :
      Entry prog (.eval heap (.bind location code scope)) (.allocate location)
        (forward (.eval (heap.set location (.thunk code)) scope))
  | cached {heap : Heap} {location : Nat} {value : Sx} (stored : heap location = .value value) :
      Entry prog (.eval heap (.loc location)) (.cached location) (.yield (heap,value))
  | force {heap : Heap} {location : Nat} {code : NEx} (stored : heap location = .thunk code) :
      Entry prog (.eval heap (.loc location)) (.force location)
        (.invoke (.eval (heap.set location .busy) code) fun (after,value) =>
          .check (after,location) (.yield (after.set location (.value value),value)))

def controller (prog : Program) : CallReturn.Program Request Reply Settlement Site where
  entry := Entry prog
  holds settlement := settlement.1 settlement.2 = .busy

private def Meaning (prog : Program) : Request → Reply → Prop
  | .eval heap code,(after,value) => NEval prog heap code after value
  | .apply heap argument,(after,value) => ∃ j : Fin prog.length, ∃ θ,
      (prog.get j).lhs.inst θ = argument ∧ NEval prog heap (instE θ (prog.get j).rhs) after value

private theorem entered {prog : Program} {request : Request} {site : Site} {body : Code} {reply : Reply}
    (selected : Entry prog request site body)
    (returns : body.holdsIn (controller prog).holds (Meaning prog) reply) : Meaning prog request reply := by
  cases selected with
  | value =>
    obtain rfl : _ = reply := returns
    exact .val _ _
  | pair =>
    obtain ⟨⟨_,_⟩,left,⟨_,_⟩,right,rfl⟩ := returns
    exact .pair left right
  | application =>
    obtain ⟨⟨_,_⟩,argument,⟨_,_⟩,⟨j,θ,matched,answer⟩,rfl⟩ := returns
    exact .call j θ argument matched answer
  | equation j θ matched =>
    obtain ⟨⟨_,_⟩,answer,rfl⟩ := returns
    exact ⟨j,θ,matched,answer⟩
  | allocate fresh =>
    obtain ⟨⟨_,_⟩,body,rfl⟩ := returns
    exact .bind fresh body
  | cached stored =>
    obtain rfl : _ = reply := returns
    exact .read stored
  | force stored =>
    obtain ⟨⟨_,_⟩,thunk,_,rfl⟩ := returns
    exact .force stored thunk

private theorem retains_claim {prog : Program} {heap after : Heap} {code : NEx} {value : Sx} {location : Nat}
    (source : NEval prog heap code after value) (busy : heap location = .busy) : after location = .busy := by
  induction source with
  | val _ _ | read _ => exact busy
  | pair _ _ left right => exact right (left busy)
  | call _ _ _ _ _ argument body => exact body (argument busy)
  | @bind initial _ slot code _ _ fresh _ ih =>
    have different : location ≠ slot := by
      intro same
      subst slot
      rw [busy] at fresh
      cases fresh
    exact ih ((Heap.set_other initial (.thunk code) different).trans busy)
  | @force initial returned slot code value stored _ ih =>
    have different : location ≠ slot := by
      intro same
      subst slot
      rw [busy] at stored
      cases stored
    exact (Heap.set_other returned (.value value) different).trans
      (ih ((Heap.set_other initial .busy different).trans busy))

private theorem realizes {prog : Program} {heap after : Heap} {code : NEx} {value : Sx}
    (source : NEval prog heap code after value) :
    ∃ trace, Evaluation (controller prog) (.call (.eval heap code)) (after,value) trace := by
  induction source with
  | val heap value => exact ⟨_,.enter (.value heap value) (.yield _)⟩
  | pair _ _ ihA ihB =>
    obtain ⟨_,left⟩ := ihA
    obtain ⟨_,right⟩ := ihB
    exact ⟨_,.enter (.pair ..) (.invoke left (.invoke right (.yield _)))⟩
  | call j θ _ matched _ ihArgument ihAnswer =>
    obtain ⟨_,argument⟩ := ihArgument
    obtain ⟨_,answer⟩ := ihAnswer
    have applied := Evaluation.enter (P := controller prog) (Entry.equation j θ matched)
      (.invoke answer (.yield _))
    exact ⟨_,.enter (.application ..) (.invoke argument (.invoke applied (.yield _)))⟩
  | bind fresh _ ih =>
    obtain ⟨_,body⟩ := ih
    exact ⟨_,.enter (.allocate fresh) (.invoke body (.yield _))⟩
  | read stored => exact ⟨_,.enter (.cached stored) (.yield _)⟩
  | force stored source ih =>
    obtain ⟨_,thunk⟩ := ih
    exact ⟨_,.enter (.force stored) (.invoke thunk (.check (retains_claim source (Heap.set_same ..)) (.yield _)))⟩

/-- Completed private-call executions and the independent natural
semantics have the same value and final heap. The update runs in the
private continuation of the force. -/
theorem walk_iff_need {prog : Program} {heap after : Heap} {code : NEx} {value : Sx} :
    (∃ trace, Walk (controller prog) ⟨.call (.eval heap code),[]⟩ trace ⟨.returned (after,value),[]⟩) ↔
      NEval prog heap code after value := by
  constructor
  · rintro ⟨trace,run⟩
    exact ((walk_iff _).mp run).sound _ (fun _ _ _ _ => entered)
  · intro source
    obtain ⟨trace,run⟩ := realizes source
    exact ⟨trace,run.walk _ []⟩

theorem walk_iff_machine {prog : Program} {heap after : Heap} {code : NEx} {value : Sx} :
    (∃ trace, Walk (controller prog) ⟨.call (.eval heap code),[]⟩ trace ⟨.returned (after,value),[]⟩) ↔
      Relation.ReflTransGen (NStep prog) (.ev code,[],heap) (.ret value,[],after) :=
  walk_iff_need.trans need_adequacy.symm

/-- A recursively demanded busy cell has no value return. Only the
private continuation of the force can perform its settlement. -/
theorem busy_no_return {prog : Program} {heap after : Heap} {location : Nat} {value : Sx}
    (busy : heap location = .busy) :
    ¬ ∃ trace, Walk (controller prog) ⟨.call (.eval heap (.loc location)),[]⟩ trace ⟨.returned (after,value),[]⟩ := by
  intro run
  cases walk_iff_need.mp run with
  | read stored => rw [busy] at stored; cases stored
  | force stored _ => rw [busy] at stored; cases stored

end Mettapedia.GSLT.Compilation.Hosting.Premises.NeedCalls
