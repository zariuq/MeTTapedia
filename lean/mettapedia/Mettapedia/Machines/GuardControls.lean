module

public import Mettapedia.Machines.GuardReach
public import Mettapedia.Machines.GuardAnswers
import Mathlib.Tactic.NormNum

/-! # Controls for grouping and deleting guard tests -/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Machines.GuardDischarge.Controls

open Mettapedia.GSLT.GuardedResolution
open GuardBitmap GraphInspection

def bucket := build (-10) 256 [-10, -2, 0, 0, 54, 117, 118, 245]

theorem signed_and_sparse :
    ([-11,-10,-9,-2,0,1,54,117,118,244,245,246] : List Int).map
      (fun x => probe bucket (offset (2^64) (-10) x)) =
        [false,true,false,true,true,false,true,true,true,false,true,false] ∧
    bucket.table.size = 4 := by decide +kernel

/-- Two offsets separated by a machine modulus are equal. A larger
integer needs its usual comparison with the subject. -/
theorem outside :
    offset (2^64) 0 (2^64 + 7) = offset (2^64) 0 7 ∧
    ¬ Immediate (2^64 + 7) := by
  constructor
  · rfl
  · unfold Immediate; norm_num

def seven : Scalar := ⟨7,by unfold Immediate; norm_num⟩

theorem separate :
    Key.number (Tag := Bool) none seven ≠ .number (some true) seven ∧
    Key.number (some true) seven ≠ .number (some false) seven ∧
    Key.nullary true ≠ .number (some true) seven := by decide

/-- Treating an empty view of a sequence as a distinct opaque key
would miss a stored empty expression. -/
inductive Spelling where
  | flatEmpty | sliceEmpty | exceptional
  deriving DecidableEq

def matchesValue : Spelling → Spelling → Bool
  | .exceptional,_ | _,.exceptional => false
  | _,_ => true

def separateView : Spelling → Option (Key Unit)
  | .flatEmpty => some (.nullary ())
  | _ => none

def extensionalView : Spelling → Option (Key Unit)
  | .flatEmpty | .sliceEmpty => some (.nullary ())
  | .exceptional => none

theorem missing_alias : ¬ Recognizes separateView matchesValue := by
  intro valid
  cases (valid .sliceEmpty .flatEmpty _ rfl).mp rfl

theorem same_empty : Recognizes extensionalView matchesValue := by
  intro x y k key
  cases x <;> cases y <;> cases key <;> decide

theorem nonreflexive :
    rejects extensionalView matchesValue (group extensionalView [.flatEmpty,.exceptional])
        .sliceEmpty = true ∧
    rejects extensionalView matchesValue (group extensionalView [.flatEmpty,.exceptional])
        .exceptional = false := by
  rw [exact_group _ _ same_empty,exact_group _ _ same_empty]
  exact ⟨rfl,rfl⟩

def graph (field : Read Bool Bool Bool) : Graph Nat Bool Bool Bool
  | 0 => some ⟨field,[(true,1)],2⟩
  | _ => none

def check (field : Read Bool Bool Bool) (budget : Nat) :=
  run (specialize (graph field) true) (fun _ => false) (fun n => decide (n = 2))
    (fun _ _ => true) (fun _ => true) 0 4 (initial 0 budget)

theorem fallthrough :
    check (.subject id) 2 = .absent [0,1] ∧
    check (.subject id) 1 = .incomplete [0] ∧
    check (.other id) 2 = .present 2 [0,2] ∧
    Arrives id (graph (.subject id)) 0 2 false := by
  refine ⟨by decide +kernel,by decide +kernel,by decide +kernel,?_⟩
  exact .child .root rfl List.mem_cons_self

def fire (n : Nat) : Arm Nat Bool Nat :=
  ⟨n,fun _ => .yes,fun _ w => (some n,w)⟩

def change : Arm Nat Bool Nat := ⟨1,fun _ => .yes,fun _ _ => (none,true)⟩

theorem after_effect :
    resolve .immediate [guarded id (fire 0),change,guarded (!·) (fire 2)] false =
      (.exhausted,true) ∧
    resolve .immediate [guarded id (fire 0),change,fire 2] false =
      (.commit 2 2,true) ∧
    resolve .speculative [guarded id (fire 0),change,guarded (!·) (fire 2)] false =
      (.commit 2 2,false) := by
  exact ⟨rfl,rfl,rfl⟩

theorem additional_failure :
    resolve .speculative [guarded id change,guarded (!·) (fire 2)] true =
      (.exhausted,true) ∧
    resolve .speculative [guarded id change,fire 2] true = (.commit 2 2,true) := by
  exact ⟨rfl,rfl⟩

end Mettapedia.Machines.GuardDischarge.Controls
