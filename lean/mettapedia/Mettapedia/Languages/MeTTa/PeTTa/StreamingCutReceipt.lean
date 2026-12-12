module

public import Mettapedia.Machines.BoundedDeterministicRun.Receipt
public import Mettapedia.Languages.MeTTa.PeTTa.StreamingOnTheStep

/-! Check PeTTa's reached state and its original ordered cut observer from the same receipt. -/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.MeTTa.PeTTa.StreamingOnTheStep

open Streaming (State World)
open Unifying (Answer)
open Mettapedia.Machines.BoundedDeterministicRun (Receipt runAndRead run)

abbrev CutReceipt {View : Type} [DecidableEq View]
    (registry : SpaceSemantics.Program) (project : World → View)
    (fuel : Nat) (before final : State) (word : List (View × Option Answer)) : Prop :=
  Receipt (Streaming.step registry) (streamCut project) fuel before final word

theorem runAndRead_eq_advance_cutWord {View : Type} [DecidableEq View]
    (registry : SpaceSemantics.Program) (project : World → View) (fuel : Nat) (state : State) :
    runAndRead (Streaming.step registry) (streamCut project) fuel state =
      (Streaming.advance registry fuel state, cutWord registry project fuel state) := by
  induction fuel generalizing state with
  | zero => rfl
  | succ fuel ih =>
      cases moved : Streaming.step registry state with
      | none => simp only [runAndRead, Streaming.advance, run, cutWord, moved]
      | some next =>
          simpa only [runAndRead, Streaming.advance, run, cutWord, moved] using
            congrArg (fun (rest : State × List (View × Option Answer)) =>
              (rest.1, streamCut project state next ++ rest.2)) (ih next)

theorem CutReceipt.original {View : Type} [DecidableEq View]
    {registry : SpaceSemantics.Program} {project : World → View}
    {fuel : Nat} {before final : State} {word : List (View × Option Answer)}
    (receipt : CutReceipt registry project fuel before final word) :
    (Streaming.advance registry fuel before, cutWord registry project fuel before) = (final, word) :=
  (runAndRead_eq_advance_cutWord registry project fuel before).symm.trans (Receipt.exact receipt)

/-- Transport a checked postcondition to the original observers without reducing them again. -/
theorem CutReceipt.certify {View : Type} [DecidableEq View]
    {registry : SpaceSemantics.Program} {project : World → View}
    {fuel : Nat} {entry before final : State} {word : List (View × Option Answer)}
    (receipt : CutReceipt registry project fuel before final word) (starts : entry = before)
    (post : State → List (View × Option Answer) → Prop) (checked : post final word) :
    post (Streaming.advance registry fuel entry) (cutWord registry project fuel entry) := by
  subst entry
  obtain ⟨reached, read⟩ := Prod.mk.inj (CutReceipt.original receipt)
  rw [reached, read]
  exact checked

end Mettapedia.Languages.MeTTa.PeTTa.StreamingOnTheStep
