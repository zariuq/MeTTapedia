module

public import Mettapedia.GSLT.Compilation.Reachability.PaidRho
public import Mettapedia.OSLF.NativeTypes.Instances.Rho.CanonicalControls
import all Mathlib.Data.List.Sort

/-!
# Communication, reflection and a boundary of evaluation

A drop receives the quoted process on the input channel. Quoting
and dropping a name also leave the channel unchanged. Putting the
same active pair inside an output payload prevents communication.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Reachability.RhoSearch.Controls

open Mettapedia.OSLF.MeTTaIL.Syntax
open Mettapedia.OSLF.MeTTaIL.Engine (RelationEnv)
open Mettapedia.OSLF.NativeTypes.GeneratedLogic
open Mettapedia.OSLF.NativeTypes.Instances.Rho.Canonical.Controls
  (zero redex parallelRedex reflectiveRedex equivalentChannelRedex payloadRedex)
open Mettapedia.Languages.ProcessCalculi.RhoCalculus.LexCanonical (lexCanon)

abbrev world := RelationEnv.empty

def run (s : Pattern) (visits : ℕ) :=
  CoherentSearch.evaluate (Rho.forms world) visits s

theorem paused :
    status (run redex 1) true = .paused ∧ (run redex 1).forms = [] := by
  decide +kernel

theorem channels :
    [redex,parallelRedex,reflectiveRedex,equivalentChannelRedex].all
      (fun p => (run p 2).finished && (run p 2).forms == [zero]) = true := by
  decide +kernel

theorem guarded :
    status (run payloadRedex 1) true = .complete ∧
    (run payloadRedex 1).forms = [lexCanon payloadRedex] ∧
    lexCanon payloadRedex ≠ zero := by
  decide +kernel

def receiver := Rho.termOf reflectiveRedex (by decide +kernel)

theorem receive : Result world receiver zero := by
  apply reported world receiver (visits := 2) (by decide +kernel)
  unfold evaluate receiver
  rw [Rho.termOf_pattern]
  decide +kernel

theorem sealed :
    ¬ Result world (Rho.termOf payloadRedex (by decide +kernel)) zero := by
  have done : status (evaluate world (Rho.termOf payloadRedex (by decide +kernel)) 1) true = .complete := by
    unfold evaluate
    rw [Rho.termOf_pattern]
    exact guarded.1
  rw [← decides _ _ done (by decide +kernel)]
  unfold evaluate
  rw [Rho.termOf_pattern]
  decide +kernel

/-- No visit yet is different from an observed empty purse. -/
theorem no_visit : status (paid world receiver 0 0) true = .paused := by
  decide +kernel

theorem no_coin :
    status (paid world receiver 0 1) true = .complete ∧
    (paid world receiver 0 1).forms = [(key receiver,0)] := by
  decide +kernel

theorem one_coin :
    status (paid world receiver 1 1) true = .paused ∧
    status (paid world receiver 1 2) true = .complete ∧
    (paid world receiver 1 2).forms = [(zero,0)] := by
  unfold paid key receiver
  rw [Rho.termOf_pattern]
  decide +kernel

/-- A second coin is retained. The two visits have not cost two coins. -/
theorem change_left :
    status (paid world receiver 2 2) true = .complete ∧
    (paid world receiver 2 2).forms = [(zero,1)] := by
  unfold paid key receiver
  rw [Rho.termOf_pattern]
  decide +kernel

theorem no_double_charge : ¬ PaidResult receiver 2 (zero,0) := by
  rw [← paid_iff _ _ change_left.1, change_left.2]
  decide +kernel

end Mettapedia.GSLT.Compilation.Reachability.RhoSearch.Controls
