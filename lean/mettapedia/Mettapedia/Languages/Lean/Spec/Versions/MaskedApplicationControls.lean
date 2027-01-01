module

public import Mettapedia.Languages.Lean.Spec.Versions.MaskedApplications
public import Mettapedia.Languages.Lean.Spec.RetainedIndexControls

/-!
# Changing a proof, changing an index

A variable operator under binders prevents the computation of the
operator from hiding a change of input. The first example forgets
the second argument, retaining the first and all its positions.
Forgetting both at a data-valued call would equate two applications
which the typed relation separates.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.Lean.Spec.Revision.ProofArguments.Controls

open NatWeakHead NatShapeLogRel RetainedIndices RetainedIndices.Controls
open Mettapedia.Machines.ValueRewind.Probing

local notation "J" => Derives natTheory 0 _root_.Lean.DefinitionSafety.safe

def mask (i : Nat) : Bool := i == 1

def callType := Expr.forallE one (.forallE (.bvar 5) (.bvar 3))
def requested := [prop,Expr.bvar 2]
def stored := [prop,Expr.bvar 3]

theorem same_key : key mask 0 requested = key mask 0 stored ∧ requested ≠ stored := by
  exact ⟨rfl,by intro h; cases h⟩

theorem admissible :
    Duties (J proofScope) mask 0 callType requested stored (.bvar 1) := by
  have P : J proofScope (.bvar 4) (.bvar 4) prop :=
    .bvar (.succ (.succ (.succ (.succ .zeroC))))
  have left : J proofScope (.bvar 2) (.bvar 2) (.bvar 4) := .bvar (.succ (.succ .zeroC))
  have right : J proofScope (.bvar 3) (.bvar 3) (.bvar 4) := .bvar (.succ (.succ (.succ .zeroC)))
  exact .arg (lower _) nofun
    (.arg (B := .bvar 2) left (fun _ => ⟨_,P,right⟩) .done)

theorem replacement :
    J proofScope (result (.bvar 0) prop (.bvar 2))
      (result (.bvar 0) prop (.bvar 3)) (.bvar 1) :=
  equivalent (.bvar .zeroC) admissible same_key.1

/-- Even a one-slot table suffices for both requests. Only one
representative is present. -/
theorem one_slot [DecidableEq Keys] :
    let walk := fun _ : Keys => [false]
    let t := Function.update (fun _ : Bool => none) false (some (key mask 0 stored,stored))
    lookup t (key mask 0 requested) (walk (key mask 0 requested)) = some stored ∧
      J proofScope (result (.bvar 0) prop (.bvar 2))
        (result (.bvar 0) prop (.bvar 3)) (.bvar 1) := by
  intro walk index
  have built : Built walk (entries mask 0 [stored]) index := .step .empty rfl
  have selected : lookup index (key mask 0 requested) (walk (key mask 0 requested)) =
      some stored := by simp [walk,index,lookup,same_key.1]
  exact ⟨selected,(hit built selected (.bvar .zeroC) admissible).2⟩

def ignoreAll (_ : Nat) := true

theorem unsound_mask :
    key ignoreAll 0 [prop,prop] = key ignoreAll 0 [arrow,arrow] ∧
      ¬ J (scope [] (.succ (.succ .zero)) one one)
        (result (.bvar 0) prop prop) (result (.bvar 0) arrow arrow) (.bvar 1) :=
  ⟨rfl,variable_handler⟩

theorem no_admission :
    ¬ Duties (J (scope [] (.succ (.succ .zero)) one one)) ignoreAll 0
      (action one one).lift [prop,prop] [arrow,arrow] (.bvar 1) := by
  intro ok
  have op : J (scope [] (.succ (.succ .zero)) one one)
      (.bvar 0) (.bvar 0) (action one one).lift := .bvar .zeroC
  exact variable_handler (equivalent op ok unsound_mask.1)

end Mettapedia.Languages.Lean.Spec.Revision.ProofArguments.Controls
