module

public import Mettapedia.GSLT.Core.PrefixVerdicts
public import Mettapedia.Languages.PartrecMachine.UndecidableEquivalence

/-! # A determined verdict can be uncomputable

At a known deterministic program, every future bounded evaluation is fixed.
The semantic verdict at that initial configuration therefore has a definite
truth value. Computing all those truth values would decide halting for the
authored partial-recursive machine. Fuel here indexes the universal
evaluator's observations.
-/


@[expose] public section

namespace Mettapedia.GSLT.PrefixVerdicts.UniversalProbe

open Mettapedia.Languages.PartrecMachine

def reports (i fuel : Nat) : Option Nat :=
  Nat.Partrec.Code.evaln fuel (Denumerable.ofNat Nat.Partrec.Code i) 0

def possible (i : Nat) (trace : Nat → Option Nat) : Prop := ∀ n, trace n = reports i n
def returns (trace : Nat → Option Nat) : Prop := ∃ n value, trace n = some value

theorem realizes (i : Nat) : ∃ trace, possible i trace := ⟨reports i, fun _ => rfl⟩

theorem observed_iff (i : Nat) : returns (reports i) ↔ Halts (probe i) := by
  rw [probe_halts_iff, Part.dom_iff_mem]
  constructor
  · rintro ⟨fuel, value, observed⟩
    exact ⟨value, Nat.Partrec.Code.evaln_sound observed⟩
  · rintro ⟨value, final⟩
    obtain ⟨fuel, observed⟩ := Nat.Partrec.Code.evaln_complete.mp final
    exact ⟨fuel,value,observed⟩

theorem yes_iff (i : Nat) :
    verdict possible returns i = some .yes ↔ Halts (probe i) := by
  rw [verdict_yes_iff (realizes i), ←observed_iff]
  constructor
  · exact fun all => all (reports i) (fun _ => rfl)
  · intro h trace allowed
    exact funext allowed ▸ h

/-- The negative verdict is equally determinate, even when no finite
sample reports a halt. -/
theorem no_iff (i : Nat) :
    verdict possible returns i = some .no ↔ ¬Halts (probe i) := by
  rw [verdict_no_iff (realizes i), ←observed_iff]
  constructor
  · exact fun all => all (reports i) (fun _ => rfl)
  · intro h trace allowed
    exact funext allowed ▸ h

theorem determined (i : Nat) :
    verdict possible returns i = some .yes ∨ verdict possible returns i = some .no := by
  by_cases halted : Halts (probe i)
  · exact .inl ((yes_iff i).mpr halted)
  · exact .inr ((no_iff i).mpr halted)

theorem no_total_verdict_decision :
    ¬ ComputablePred (fun i => verdict possible returns i = some .yes) :=
  fun computes => probe_halts_not_computable (ComputablePred.of_eq computes yes_iff)

end Mettapedia.GSLT.PrefixVerdicts.UniversalProbe
