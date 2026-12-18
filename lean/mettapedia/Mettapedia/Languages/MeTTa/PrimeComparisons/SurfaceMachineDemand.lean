module

public import Mettapedia.Languages.MeTTa.PrimeComparisons.ProviderSurface
public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.SourceLanguage.ExampleComposition
public import Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Computation.PolarizedNeedDemandPair

/-!
# Comparing demand on a source bag with performed machine effects

The source predicts a multiset of answers and a change to the shared
world. The higher-order machine retains separate branches with receipt
graphs. The readout counts distinct emissions in the complete frontier,
not entries in the list of histories.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.MeTTa.PrimeComparisons.SurfaceMachineDemand

open Mettapedia.Machines.BranchLocalNeed NeedReference
open Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId Presentation
open PolarizedNeed PolarizedNeed.Strategies PolarizedNeedMachine PolarizedNeedMachine.Settlement
open Mettapedia.GSLT.Dynamics.EffectfulDemandAgreement (Strategy)
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting
open SourceLanguage SourceLanguage.Elaboration
open SourceLanguage.ExampleLiveRevision

variable {H O E F U : Type} {m n v k : ℕ}

def policy : Strategy → Computation H O E n v k
  | .lazy => byNeed
  | .eager => byValue
  | .resample => byName

def startAt (t : Closure H O E m) : NeedMachine H O E F U m :=
  ⟨⟨0, [], .empty, .empty, 0, 0⟩,.run (.evaluate t .done) [],{}⟩

def rows (api : API H O F U m) (t : Closure H O E m) (n : ℕ) :=
  NeedLocalSteps.runFrontier (extension api) n [startAt t]

def total (ss : List (NeedMachine H O E F U m)) :=
  (EffectOccurrences.visible (fun _ => true) ss).card

theorem actual {api : API H O F U m} {t : Closure H O E m} {xs : List (Tm H m)}
    {i : ℕ} (p : Produces api t xs i) :
    ∃ cut, ∀ n ≥ cut, let out := rows api t n
      out.all isHalted = true ∧ out.map haltedOutcome =
        xs.map (fun x => some (result x)) ∧ total out = i := by
  let root : NeedMachine H O E F U m := startAt t
  have stable := p.settles root.world (NeedAllocationBound.SlotBound.of_empty _ rfl) {}
  obtain ⟨cut, ok⟩ := stable.large_enough (EffectOccurrences.initial_valid _
    (s := root) (by simp [root,startAt,ReceiptGraph.SerialBound,ReceiptGraph.empty]))
  refine ⟨cut, fun n hn => ?_⟩
  have h := ok n hn
  have born : ((EffectOccurrences.book (fun _ : E => true)).archive [root]).toFinset.card = 0 := by
    simp [root, startAt, Mettapedia.GSLT.Distinction.FrontierOccurrences.Ledger.archive,
      EffectOccurrences.book, EffectOccurrences.ids, ReceiptGraph.empty]
  unfold rows
  rw [← NeedLocalSteps.ordered_run]
  exact ⟨h.1,h.2.1,h.2.2.trans ((congrArg (· + i) born).trans (zero_add i))⟩

def readPair (tag : Tm H m → MClosed) :
    Option (Outcome H O E F U m) → Set MClosed
  | some (.value (.returned (.native (.pair x y)))) => pairOf (tag x) (tag y)
  | _ => ∅

def report (tag : Tm H m → MClosed) (ss : List (NeedMachine H O E F U m)) :
    Multiset (Set MClosed) × ℕ :=
  ((ss.map haltedOutcome).map (readPair tag), total ss)

def viewOne (tag : Tm H m → MClosed) : Tm H m → Set MClosed
  | .pair a b => pairOf (tag a) (tag b)
  | _ => ∅

def viewed (tag : Tm H m → MClosed) (xs : List (Tm H m)) : Multiset (Set MClosed) :=
  xs.map (viewOne tag)

theorem mapped {api : API H O F U m} {t : Closure H O E m} {xs : List (Tm H m)}
    {i : ℕ} (p : Produces api t xs i) (tag : Tm H m → MClosed) :
    ∃ cut, ∀ n ≥ cut, let out := rows api t n
      out.all isHalted = true ∧ report tag out = (viewed tag xs, i) := by
  obtain ⟨cut, done⟩ := actual p
  refine ⟨cut, fun n hn => ?_⟩
  obtain ⟨finished, read, count⟩ := done n hn
  refine ⟨finished, ?_⟩
  have agree : (readPair tag ∘ (fun x => some (result (O := O) (E := E) (F := F)
      (U := U) x))) = viewOne tag := by
    funext x
    cases x <;> rfl
  simp only [report, read, List.map_map, count, agree, viewed]

variable (tag : Tm H m → MClosed) (xs ys : List (Tm H m))

theorem diagonal_view : viewed tag (diagonal xs) = diagBag (xs.map tag) := by
  induction xs with
  | nil => rfl
  | cons h t ih =>
    rw [List.map_cons, diagBag, ← ih]
    rfl

theorem row_view (x : Tm H m) :
    viewed tag (xs.map (.pair x)) = rowBag (tag x) (xs.map tag) := by
  induction xs with
  | nil => rfl
  | cons h t ih =>
    rw [List.map_cons (f := tag), rowBag, ← ih]
    rfl

theorem product_view :
    viewed tag (xs.flatMap fun x => ys.map (.pair x)) = prodBag (ys.map tag) (xs.map tag) := by
  induction xs with
  | nil => rfl
  | cons h t ih =>
    rw [List.flatMap_cons, List.map_cons, prodBag, ← ih, ← row_view]
    simp only [viewed, List.map_append, Multiset.coe_add]

theorem writes {api : API H O F U m} {t : Closure H O E m}
    (prod : Produces api t xs 1) (s : Strategy) :
    ∃ cut, ∀ n ≥ cut, let out := rows api (play t (policy s)) n
      out.all isHalted = true ∧
        EffectOutcomes (Pat (writeBody (xs.map tag))) (start (ProviderSurface.mode s)) =
          {report tag out} := by
  obtain ⟨share, fresh, strict⟩ := writes_by_strategy_bag (xs.map tag)
  cases s with
  | eager =>
    obtain ⟨cut, h⟩ := mapped prod.by_value tag
    exact ⟨cut, fun n hn => ⟨(h n hn).1, by
      rw [policy, ProviderSurface.mode, (h n hn).2, diagonal_view, strict]⟩⟩
  | lazy =>
    obtain ⟨cut, h⟩ := mapped prod.by_need tag
    exact ⟨cut, fun n hn => ⟨(h n hn).1, by
      rw [policy, ProviderSurface.mode, (h n hn).2, diagonal_view, share]⟩⟩
  | resample =>
    obtain ⟨cut, h⟩ := mapped prod.by_name tag
    exact ⟨cut, fun n hn => ⟨(h n hn).1, by
      rw [policy, ProviderSurface.mode, (h n hn).2, square, product_view,
        fresh, List.length_map, Nat.mul_one]⟩⟩

theorem no_writes {api : API H O F U m} {t : Closure H O E m}
    (prod : Produces api t xs 0) (s : Strategy) :
    ∃ cut, ∀ n ≥ cut, let out := rows api (play t (policy s)) n
      out.all isHalted = true ∧ total out = 0 ∧
        SharedWorld.Outcomes D (Pat (bagBody (xs.map tag))) supply
          (start (ProviderSurface.mode s)) = {(report tag out).1} := by
  cases s with
  | eager =>
    obtain ⟨cut, h⟩ := mapped prod.by_value tag
    refine ⟨cut, fun n hn => ⟨(h n hn).1, congrArg Prod.snd (h n hn).2, ?_⟩⟩
    rw [policy, ProviderSurface.mode, (h n hn).2, diagonal_view, value_bag]
  | lazy =>
    obtain ⟨cut, h⟩ := mapped prod.by_need tag
    refine ⟨cut, fun n hn => ⟨(h n hn).1, congrArg Prod.snd (h n hn).2, ?_⟩⟩
    rw [policy, ProviderSurface.mode, (h n hn).2, diagonal_view, share_bag]
  | resample =>
    obtain ⟨cut, h⟩ := mapped prod.by_name tag
    refine ⟨cut, fun n hn => ⟨(h n hn).1, ?_, ?_⟩⟩
    · exact (congrArg Prod.snd (h n hn).2).trans (by simp)
    · rw [policy, ProviderSurface.mode, (h n hn).2, square, product_view, fresh_bag]

/-- No label is reserved for failure: every completed row must
contain a returned term and each such term contributes one row. -/
theorem empty_obstruction {api : API H O F U m} {t : Closure H O E m} {i : ℕ}
    (prod : Produces api t xs i) :
    viewed tag xs ≠ 0 := by
  intro empty
  have n := congrArg Multiset.card empty
  simp only [viewed, Multiset.coe_card, List.length_map, Multiset.card_zero] at n
  exact prod.not_empty (List.length_eq_zero_iff.mp n)

open Toolkit

/-- Two nested source bindings, independently of the strategy
selector, and a dependent sequence on the machine. -/
theorem nested {api : API H O F U m} {t : Closure H O E m} {i : ℕ}
    (prod : Produces api t (xs.flatMap fun x => ys.map (.pair x)) i)
    (Q : SourceLanguage.Program mkeys [] () MTy) (give : ℕ → MClosed)
    (spaces : MClosed → Multiset (Row mkeys [] ())) :
    ∃ cut, ∀ n ≥ cut, let out := rows api t n
      out.all isHalted = true ∧ total out = i ∧
        SharedWorld.Outcomes D Q give (Config.initial spaces
          (ExampleComposition.nested (xs.map tag) (ys.map tag))) = {(report tag out).1} := by
  obtain ⟨cut, h⟩ := mapped prod tag
  refine ⟨cut, fun n hn => ⟨(h n hn).1, congrArg Prod.snd (h n hn).2, ?_⟩⟩
  rw [ExampleComposition.nested_outcomes, (h n hn).2, product_view]

end Mettapedia.Languages.MeTTa.PrimeComparisons.SurfaceMachineDemand
