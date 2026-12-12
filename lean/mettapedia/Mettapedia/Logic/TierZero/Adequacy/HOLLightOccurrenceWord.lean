module

/-! # Word equality at the occurrence-checker machine boundary

An executable may supply its own decidable comparison for occurrence keys.
A false positive or a false negative violates this interface. The full HOLR
driver supplies the `eqw` image and checks its SysV ABI and image identity.
-/

@[expose] public section
namespace Mettapedia.Logic.TierZero.Scoped.HOLLightOccurrenceReplay

structure WordGuard where
  compare : UInt64 → UInt64 → Bool
  accepts : ∀ a b, compare a b = true ↔ a = b

def WordGuard.decWordEq (g : WordGuard) (a b : UInt64) : Decidable (a = b) :=
  if h : g.compare a b = true then isTrue ((g.accepts a b).mp h)
  else isFalse (fun eq => h ((g.accepts a b).mpr eq))

theorem WordGuard.decide_eq (g : WordGuard) (a b : UInt64) :
    @decide (a = b) (g.decWordEq a b) = g.compare a b := by
  letI : DecidableEq UInt64 := g.decWordEq
  apply Bool.eq_iff_iff.mpr
  rw [decide_eq_true_eq,g.accepts]

end Mettapedia.Logic.TierZero.Scoped.HOLLightOccurrenceReplay
