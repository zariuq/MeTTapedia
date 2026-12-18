module

public import Mettapedia.Languages.MeTTa.PrimeComparisons.Atlas.CooperativeKeys
public import Mettapedia.Languages.MeTTa.PrimeComparisons.Atlas.PatternedSubstitution

/-!
# Four address policies under the same pair substitution

A typed filling of a pair variable is injective on raw terms and
not on conversion classes. Compare key extraction from syntax, uniform
projections, conversion-class addresses and separately named cells.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.MeTTa.PrimeComparisons.Atlas.AddressTransport

open Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId Presentation ScopedComputation
open LedgerService LedgerReindexing PatternedSubstitution PairKeyTransport

theorem syntax_injective : Function.Injective (subst fill) :=
  pairing_patterned.lift.subst_injective

theorem classes_collide :
    Function.Injective (subst fill) ∧ ¬ Function.Injective (ConversionKeys.transport fill) :=
  ⟨syntax_injective,not_injective⟩

theorem literal_fails : ¬ServiceCommutes fill := by
  intro good
  exact ((service_commutes_iff fill).mp good).2 1 ⟨.var 2,.var 1,rfl⟩

theorem projection_ok :
    CommutesAt fill (ValueKeys.act (subst fill)) (ValueKeys.op id) (ValueKeys.op id) := by
  rw [ValueKeys.commutes_iff]
  exact ⟨fun _ => rfl,fun _ _ h => syntax_injective h⟩

theorem separate_ok {N : Type} [DecidableEq N] :
    CommutesAt fill id (namedPrimitive (Name := N)) namedPrimitive :=
  named_commutes fill

/-- The particular program distinguishing the class-keyed semantics
    does commute with the syntax-keyed read, which always misses here. -/
theorem syntax_misses :
    results servicePrimitive ids witness (false,0) [] = [.snd (.pair rebuilt other)] ∧
    results servicePrimitive fill witness (false,0) [] =
      (results servicePrimitive ids witness (false,0) []).map (subst fill) := by
  decide

/-- All four observations concern a single map of formed contexts. -/
theorem comparison [DecidableEq (ConversionKeys.Key 2)] [DecidableEq (ConversionKeys.Key 3)] :
    FormationSensitive.CtxMor Tower.rules sourceCtx targetCtx fill ∧
    ¬ ServiceCommutes fill ∧
    CommutesAt fill (ValueKeys.act (subst fill)) (ValueKeys.op id) (ValueKeys.op id) ∧
    CommutesAt fill id (namedPrimitive (Name := Bool)) namedPrimitive ∧
    ¬ CommutesAt fill (ValueKeys.act (ConversionKeys.transport fill))
        (ValueKeys.op ConversionKeys.address) (ValueKeys.op ConversionKeys.address) := by
  refine ⟨fill_typed,literal_fails,projection_ok,separate_ok,fun h => ?_⟩
  exact not_injective ((ConversionKeys.reindex fill).mp (worlds_reindex_iff.mpr h))

end Mettapedia.Languages.MeTTa.PrimeComparisons.Atlas.AddressTransport
