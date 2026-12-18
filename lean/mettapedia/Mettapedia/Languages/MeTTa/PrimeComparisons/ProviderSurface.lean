module

public import Mettapedia.Languages.MeTTa.PrimeComparisons.StrategyReadTimes
public import Mettapedia.Languages.MeTTa.PrimeComparisons.Atlas.CommonObservation
public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.SourceLanguage.ExampleLiveRevision

/-!
# Comparing programs at the observed pair, not whole languages

The multiset surface executes equations on held code. The polarized
machine passes a strategy as a function. Both are observed as bags of
pairs with multiplicity; a malformed occurrence maps to the empty set
of answers at that position, not to removal of the position.

For live data, the surface pauses between logical uses. The clock of
the polarized program must be aligned with those pauses. The comparison
is not an identification of the transition systems, their types, or their
schedulers.
-/

@[expose] public section

set_option autoImplicit false

open Mettapedia.Machines.BranchLocalNeed
open Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId
open Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId
open Mettapedia.GSLT.Dynamics.EffectfulDemandAgreement (Strategy)
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting
open SourceLanguage SourceLanguage.Elaboration
open SourceLanguage.ExampleLiveRevision (P D supply Pat twoBody pause2S pause2V pause2F)

namespace Mettapedia.Languages.MeTTa.PrimeComparisons.ProviderSurface

open Mettapedia.Languages.MeTTa.PrimeCandidates.DeclarationBased
open Presentation NeedReference Presentation.PolarizedNeed
open PolarizedNeedInferenceService PolarizedNeedProviderWorkload
open Strategies ProviderStrategies StrategyReadTimes

def twoData : Source :=
  .choose (.returnValue (.native (NativeWireData.encode (.natural 1))))
    (.returnValue (.native (NativeWireData.encode (.natural 2))))

def askTwice (selector : Source) : Source := usePolicy selector twoData dataClient

theorem two_typed : Has twoData dataType :=
  .choose (.returnValue (.native (NativeWireData.encode_typing _ _)))
    (.returnValue (.native (NativeWireData.encode_typing _ _)))

theorem chosen_typed : Has (askTwice menu) (.returns (.native pairType)) :=
  usePolicy_typed (menu_typed (.returns (.native (data_formed .nil)))
    (.returns (.native (pair_type_formed .nil)))) two_typed client_typed

def number (x : Tower.Tm 0) : Option ℕ := do
  let .natural i ← NativeWireData.decode x | none
  return i

def numbers (r : Option (Tower.Tm 0)) : Option (ℕ × ℕ) := do
  let some (.pair x y) := r | none
  return (← number x, ← number y)

def results (eval : Service) (selector : Source) :=
  (run eval 64 [initial (askTwice selector)]).map fun m => (isHalted m, numbers (nativeResult m))

private def output (x : ℕ) : Tower.Tm 0 :=
  subst Fin.elim0 (NativeWireData.encode (.natural x))

private theorem decode_result (eval : Service) (selector : Source) (pairs : List (ℕ × ℕ))
    (raw : ((run eval 64 [initial (askTwice selector)]).map fun m => (isHalted m, nativeResult m)) =
      pairs.map fun p => (true, some (Tm.pair (output p.1) (output p.2)))) :
    results eval selector = pairs.map fun p => (true, some p) := by
  have eq := congrArg (List.map fun row => (row.1, numbers row.2)) raw
  simp only [List.map_map, Function.comp_def, output, NativeWireData.subst_encode] at eq
  simpa [results, numbers, number] using eq

def diagonal : List (ℕ × ℕ) := [(1,1), (2,2)]
def square : List (ℕ × ℕ) := [(1,1), (1,2), (2,1), (2,2)]

variable (eval : Service)

theorem shared_values :
    results eval byNeed = diagonal.map (fun p => (true, some p)) := by
  apply decode_result
  run_tac ProviderDeclaration.byConversion

theorem fresh_values :
    results eval byName = square.map (fun p => (true, some p)) := by
  apply decode_result
  run_tac ProviderDeclaration.byConversion

theorem chosen_values :
    results eval menu = (diagonal ++ square).map (fun p => (true, some p)) := by
  apply decode_result
  run_tac ProviderDeclaration.byConversion

def numericPair : Bool × Option (ℕ × ℕ) → Set MClosed
  | (true, some (x,y)) => {ctuple [csym "Pair", cnum x, cnum y]}
  | _ => ∅

def bag (eval : Service) (selector : Source) : Multiset (Set MClosed) :=
  (results eval selector).map numericPair

theorem shared_surface :
    SharedWorld.Outcomes D (Pat twoBody) supply (ExampleLiveRevision.start "Share") =
      {bag eval byNeed} := by
  rw [ExampleLiveRevision.share2_outcomes, bag, shared_values]
  congr 1
  exact Multiset.cons_swap _ _ _

theorem fresh_surface :
    SharedWorld.Outcomes D (Pat twoBody) supply (ExampleLiveRevision.start "Fresh") =
      {bag eval byName} := by
  rw [ExampleLiveRevision.fresh4_outcomes, bag, fresh_values]
  rfl

/-- The surface chooses between calls, while the polarized client
applies a single computed strategy. The shared observation counts
both diagonal answers twice. -/
theorem six_surface :
    SharedWorld.Outcomes D (Pat twoBody) supply ExampleLiveRevision.start6 =
      {bag eval menu} := by
  rw [ExampleLiveRevision.six_outcomes, bag, chosen_values]
  congr 1
  exact Multiset.cons_swap _ _ _

theorem let_bound_surface :
    SharedWorld.Outcomes D (Pat twoBody) supply ExampleLiveRevision.startLet =
      {bag eval menu} :=
  ExampleLiveRevision.let_outcomes.trans (six_surface eval)

theorem eager_values : results eval byValue = results eval byNeed := by
  rw [shared_values]
  apply decode_result
  run_tac ProviderDeclaration.byConversion

theorem value_surface :
    SharedWorld.Outcomes D (Pat twoBody) supply (ExampleLiveRevision.start "Value") =
      {bag eval byValue} := by
  rw [ExampleLiveRevision.value_share_agree, shared_surface, bag, bag, eager_values]

theorem multiplicity :
    bag eval menu = bag eval byNeed + bag eval byName := by
  rw [bag, bag, bag, chosen_values, shared_values, fresh_values, List.map_append, List.map_append]
  rfl

/-- Under this revision one emission denotes one inserted row. A
world or an arbitrary state effect is not reconstructed from the count. -/
def writes (s : Strategy) : Multiset (Set MClosed) × ℕ :=
  let rows := watched (fun _ => NativeWireData.encode (.natural 1)) (datum s)
  (rows.map (fun x => numericPair (x.1, numbers x.2.1)),
    (rows.map fun x => x.2.2.length).sum)

def mode : Strategy → String
  | .eager => "Value"
  | .lazy => "Share"
  | .resample => "Fresh"

theorem effect_surface (s : Strategy) :
    ExampleLiveRevision.EffectOutcomes (Pat ExampleLiveRevision.addBody)
      (ExampleLiveRevision.start (mode s)) = {writes s} := by
  obtain ⟨share, fresh, value, _⟩ := ExampleLiveRevision.writes_by_strategy
  have formula : writes s = ({ExampleLiveRevision.pairAnswer 1 1},
      if s = .resample then 2 else 1) := by
    rw [writes, datum_exact]
    simp [sampled, numbers, number]
    exact ⟨rfl, by cases s <;> rfl⟩
  rw [formula]
  cases s with
  | eager => exact value
  | lazy => exact share
  | resample => exact fresh

def namedPair : Option (String × String) → Set MClosed
  | some (x,y) => {ctuple [csym "Pair", csym x, csym y]}
  | none => ∅

def names (col : String) (s : Strategy) : Multiset (Set MClosed) :=
  (colours (edits 10 17 col) (datum s)).map namedPair

/-- All revisions at the second pause, including a return to a previous
color. No matching between individual administrative steps is assumed. -/
theorem live_surface (col : String) :
    SharedWorld.Outcomes D (P col) supply pause2S = {names col .lazy} ∧
    SharedWorld.Outcomes D (P col) supply pause2V = {names col .eager} ∧
    SharedWorld.Outcomes D (P col) supply pause2F = {names col .resample} := by
  obtain ⟨eager, lazy, fresh⟩ := aligned col
  dsimp only [names]
  rw [eager, lazy, fresh]
  exact ExampleLiveRevision.what_changes col

private theorem pair_injective (x y z w : String) :
    ctuple [csym "Pair", csym x, csym y] = ctuple [csym "Pair", csym z, csym w] ↔
      x = z ∧ y = w := by
  constructor
  · intro eq
    cases eq
    exact ⟨rfl, rfl⟩
  · rintro ⟨rfl, rfl⟩
    rfl

/-- At the returned pair, when does restarting with the latest color
happen to agree with the paused computation? -/
theorem restart_iff (col : String) (s : Strategy) :
    names col s =
        ((colours (fun _ => col) (datum s)).map namedPair : Multiset (Set MClosed)) ↔
      col = (if s = .eager then "red" else "blue") := by
  obtain ⟨eager, lazy, fresh⟩ := aligned col
  rw [names, data_colours s (fun _ => col)]
  cases s <;>
    simp [eager, lazy, fresh, namedPair, Set.singleton_eq_singleton_iff, pair_injective, eq_comm]

def providerPair (h : List Event) : Option (ℕ × ℕ) :=
  match Atlas.CommonObservation.called h with
  | [x,y] => some (if x then 2 else 1, if y then 2 else 1)
  | _ => none

/-- A second implementation exposes the choice in its calls rather
than in its returned data. No two-argument host dispatch is involved. -/
theorem provider_projection (a : Tower.Tm 0) (b : Tower.Tm 1) :
    let reported := (run eval 44 (ProviderStrategies.start a b)).map probe
    reported.map (fun p => (p.1.isSome, providerPair p.2)) = results eval menu ∧
    reported.map Prod.fst = List.replicate 6 (some (answer eval eval a b)) := by
  dsimp only
  rw [run_add eval 33 11, live_exact, chosen_values]
  exact ⟨rfl, rfl⟩

end Mettapedia.Languages.MeTTa.PrimeComparisons.ProviderSurface
