module

public import Mettapedia.Languages.MeTTa.PrimeComparisons.ProviderBoxing

/-!
# When the client samples a changing service

The first client shares or resamples a returned datum. The second
shares or resamples a function that reads the datum when invoked.
The clock below counts synchronous transitions of the polarized machine
from zero. A service may be replaced before every transition.

The test service answers a Data request, not a proof request. It exercises
the same input and output types as the checker without its validation law.
-/

@[expose] public section

set_option autoImplicit false

open Mettapedia.Machines.BranchLocalNeed
open Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId
open Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId
open Mettapedia.GSLT.Dynamics.EffectfulDemandAgreement (Strategy)

namespace Mettapedia.Languages.MeTTa.PrimeComparisons.StrategyReadTimes

open Mettapedia.Languages.MeTTa.PrimeCandidates.DeclarationBased
open Presentation NeedReference Presentation.PolarizedNeed Presentation.PolarizedNeedMachine
open PolarizedNeedInferenceService PolarizedNeedProviderWorkload
open ProviderStrategies Strategies
open ProviderBoxing (strategy)

def colour {n : Nat} : Tower.Tm n := NativeWireData.encode (.symbol "color")

def dataSource : Source := .emit .selecting (.call .check colour)

def dataClient : Source :=
  .valueLambda (.sequenceSigma (.forceThunk (.variable 0)) (.forceThunk (.variable 0)))

def datum (how : Strategy) : Source :=
  usePolicy (strategy how) dataSource dataClient

def reader : Source := .nativeLambda (.emit .selecting (.call .check (.var 0)))

def function : Strategy → Source
  | .eager => usePolicy byValue (.returnValue (.thunk reader))
      (unboxClient (twice colour colour))
  | .lazy => usePolicy byNeed reader (twice colour colour)
  | .resample => usePolicy byName reader (twice colour colour)

def dataType : CTy Tower.Head 0 := .returns (.native NativeWireData.dataType)

abbrev Has (p : Source) (type : CTy Tower.Head 0) :=
  ComputationTyping NativeWireData.rules signature .nil Fin.elim0 Fin.elim0 p type

theorem data_typed : Has dataSource dataType :=
  .emit (.call (operation_formed .check) (NativeWireData.encode_typing _ _))

theorem client_typed : Has dataClient (client dataType (.returns (.native pairType))) :=
  .valueLambda (.thunk (.returns (.native (data_formed .nil))))
    (.returns (.native (pair_type_formed .nil)))
    (.sequenceSigma (pair_type_formed .nil) (.forceThunk (.variable 0)) (.forceThunk (.variable 0)))

theorem reader_typed : Has reader providerType :=
  .nativeLambda (data_formed .nil) (.returns (.native (data_formed _)))
    (.emit (.call (operation_formed .check) (.var 0)))

theorem datum_typed (s : Strategy) : Has (datum s) (.returns (.native pairType)) := by
  have data := data_formed (.nil : Tower.Ctx 0)
  have out := pair_type_formed (.nil : Tower.Ctx 0)
  apply usePolicy_typed _ data_typed client_typed
  cases s with
  | eager => exact byValue_typed (.native data) (.returns (.native out))
  | lazy => exact byNeed_typed (.returns (.native data)) (.returns (.native out))
  | resample => exact byName_typed (.returns (.native data)) (.returns (.native out))

theorem function_typed (s : Strategy) : Has (function s) (.returns (.native pairType)) := by
  have consumer : Has (twice colour colour) (client providerType (.returns (.native pairType))) :=
    twice_typed .nil Fin.elim0 Fin.elim0 (NativeWireData.encode_typing _ _)
      (NativeWireData.encode_typing _ _)
  have p := provider_type_formed (.nil : Tower.Ctx 0)
  have r : ComputationFormation NativeWireData.rules .nil (.returns (.native pairType)) :=
    .returns (.native (pair_type_formed .nil))
  cases s with
  | eager =>
    exact usePolicy_typed (byValue_typed (.thunk p) r) (.returnValue (.thunk reader_typed))
      (unboxClient_typed p r consumer)
  | lazy => exact usePolicy_typed (byNeed_typed p r) reader_typed consumer
  | resample => exact usePolicy_typed (byName_typed p r) reader_typed consumer

def play (timeline : ℕ → Service) (src : Source) : ℕ → List State
  | 0 => [initial src]
  | k + 1 => run (timeline k) 1 (play timeline src k)

def readsAt : Strategy → ℕ × ℕ
  | .eager => (9, 9)
  | .lazy => (16, 16)
  | .resample => (12, 17)

def callsAt : Strategy → ℕ × ℕ
  | .eager => (34, 49)
  | .lazy => (20, 29)
  | .resample => (14, 21)

def sampled (feed : ℕ → Tower.Tm 0) (times : ℕ × ℕ) : Tower.Tm 0 :=
  .pair (feed times.1) (feed times.2)

def watched (feed : ℕ → Tower.Tm 0) (src : Source) :=
  (play (fun k _ _ => feed k) src 52).map fun m => (isHalted m, probe m)

variable (feed : ℕ → Tower.Tm 0) (s : Strategy)

set_option maxHeartbeats 600000 in
theorem datum_exact :
    watched feed (datum s) =
      [(true, some (sampled feed (readsAt s)),
        if s = .resample then [.selecting,.selecting] else [.selecting])] := by
  cases s <;> run_tac ProviderDeclaration.byConversion

set_option maxHeartbeats 600000 in
theorem function_exact :
    watched feed (function s) =
      [(true, some (sampled feed (callsAt s)), [.selecting,.selecting])] := by
  cases s <;> run_tac ProviderDeclaration.byConversion

def symbol (x : String) : Tower.Tm 0 := NativeWireData.encode (.symbol x)

def readName (x : Tower.Tm 0) : Option String := do
  let .symbol name ← NativeWireData.decode x | none
  return name

def pairNames (result : Option (Tower.Tm 0)) : Option (String × String) := do
  let some (.pair x y) := result | none
  return (← readName x, ← readName y)

def colours (w : ℕ → String) (program : Source) :=
  (play (fun k _ _ => symbol (w k)) program 52).map (fun m => pairNames (nativeResult m))

private theorem from_clock (times : ℕ × ℕ) (events : List Event)
    (w : ℕ → String) (src : Source)
    (h : watched (symbol ∘ w) src =
      [(true, some (sampled (symbol ∘ w) times), events)]) :
    colours w src = [some (w times.1, w times.2)] := by
  let get := fun (row : Bool × Option (Tower.Tm 0) × List Event) => pairNames row.2.1
  have read := congrArg (List.map get) h
  simp only [watched, List.map_map, List.map_cons, List.map_nil] at read
  change colours w src = [get (true, some (sampled (symbol ∘ w) times), events)] at read
  simpa [get, pairNames, sampled, readName, symbol] using read

theorem data_colours (w : ℕ → String) :
    colours w (datum s) = [some (w (readsAt s).1, w (readsAt s).2)] :=
  from_clock _ _ w _ (datum_exact _ s)

theorem function_colours (w : ℕ → String) :
    colours w (function s) = [some (w (callsAt s).1, w (callsAt s).2)] :=
  from_clock _ _ w _ (function_exact _ s)

def edits (i j : ℕ) (col : String) (k : ℕ) : String :=
  if k < i then "red" else if k < j then "blue" else col

theorem aligned (col : String) :
    let w := edits 10 17 col
    colours w (datum .eager) = [some ("red", "red")] ∧
    colours w (datum .lazy) = [some ("blue", "blue")] ∧
    colours w (datum .resample) = [some ("blue", col)] := by
  simp only [data_colours]
  exact ⟨rfl, rfl, rfl⟩

/-- All schedules of two ordered edits that realize this three-color
test on the fixed synchronous machine. The abstract surface uses named
pauses; these transition numbers are not a surface specification. -/
theorem alignment_iff (i j : ℕ) (ordered : i ≤ j) :
    let w := edits i j "green"
    (colours w (datum .eager) = [some ("red", "red")] ∧
     colours w (datum .lazy) = [some ("blue", "blue")] ∧
     colours w (datum .resample) = [some ("blue", "green")]) ↔
      10 ≤ i ∧ i ≤ 12 ∧ j = 17 := by
  have red (k : ℕ) : edits i j "green" k = "red" ↔ k < i := by
    unfold edits
    split_ifs <;> simp_all
  have blue (k : ℕ) : edits i j "green" k = "blue" ↔ i ≤ k ∧ k < j := by
    unfold edits
    split_ifs <;> simp_all
  have green (k : ℕ) : edits i j "green" k = "green" ↔ j ≤ k := by
    unfold edits
    split_ifs <;> simp_all
    omega
  simp only [data_colours, readsAt, List.cons.injEq, Option.some.injEq, Prod.mk.injEq,
    red, blue, green, and_true, and_self]
  omega

theorem share_function_not_reply :
    let w := edits 10 22 "green"
    colours w (datum .lazy) = [some ("blue", "blue")] ∧
    colours w (function .lazy) = [some ("blue", "green")] := by
  simp only [data_colours, function_colours]
  exact ⟨rfl, rfl⟩

/-- The extra closure affects the clock even without sharing.
This law states the exact interference with an externally timed edit. -/
theorem resample_iff (w : ℕ → String) :
    colours w (datum .resample) = colours w (function .resample) ↔
      w 12 = w 14 ∧ w 17 = w 21 := by
  simp only [data_colours, function_colours, readsAt, callsAt, List.cons.injEq,
    Option.some.injEq, Prod.mk.injEq, and_true]

theorem clock_visible :
    (∀ c, colours (fun _ => c) (datum .resample) =
      colours (fun _ => c) (function .resample)) ∧
    colours (edits 13 17 "green") (datum .resample) ≠
      colours (edits 13 17 "green") (function .resample) := by
  constructor
  · intro c; exact (resample_iff _).mpr ⟨rfl, rfl⟩
  · rw [Ne, resample_iff]
    decide

end Mettapedia.Languages.MeTTa.PrimeComparisons.StrategyReadTimes
