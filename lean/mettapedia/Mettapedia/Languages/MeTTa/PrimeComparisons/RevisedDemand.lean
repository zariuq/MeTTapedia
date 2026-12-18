module

public import Mettapedia.GSLT.Distinction.FrontierScheduling
public import Mettapedia.Languages.MeTTa.PrimeComparisons.ScopedDemand

/-!
# Resuming a frontier in a revised world

One use has committed a value; its sibling has a distinct suspended
cell. Compare the same observation on a reachable surface position
and on a selected schedule of the polarized machine.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.MeTTa.PrimeComparisons.RevisedDemand

open Mettapedia.Machines.BranchLocalNeed
open Mettapedia.GSLT.Distinction.FrontierOccurrences
open Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId Presentation
open Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId
open PolarizedNeed Strategies PolarizedNeedMachine
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting
open SourceLanguage SourceLanguage.Elaboration
open SourceLanguage.ExampleLiveRevision SourceLanguage.ExampleComposition
open Mettapedia.Languages.MeTTa.PrimeCandidates.DeclarationBased
open PolarizedNeedInferenceService PolarizedNeedProviderWorkload
open ProviderStrategies StrategyReadTimes NeedReference

def twins : Source := .choose (datum .lazy) (datum .lazy)

theorem typed : Has twins (.returns (.native pairType)) :=
  .choose (datum_typed _) (datum_typed _)

def watch (_ : Event) := true

abbrev logbook : Ledger State ReceiptId := EffectOccurrences.book watch

def service (x : Tower.Tm 0) : Service := fun _ _ => x

def pulse (x : Tower.Tm 0) : Ledger.Stage logbook :=
  EffectOccurrences.stage watch (api (service x))

def first (s : State) := s.world.path.head? == some 0

def root := [initial twins]

def before (x : Tower.Tm 0) :=
  List.replicate 12 (pulse x) ++ List.replicate 12 (Ledger.restrict (pulse x) first)

def cut (x : Tower.Tm 0) := Ledger.resume (before x) root

def after (y : Tower.Tm 0) := List.replicate 40 (pulse y)

def finish (x y : Tower.Tm 0) := Ledger.resume (after y) (cut x)

def atSlot (s : State) (branch : ℕ) :=
  (s.world.heap.lookup ⟨0,[branch],1,0⟩).map CellRecord.cache

def snapshot (s : State) := (isHalted s,atSlot s 0,atSlot s 1,effects s)

def output (s : State) := (isHalted s, nativeResult s, effects s)

variable (x y : Tower.Tm 0)

set_option maxHeartbeats 600000 in
theorem reached :
    (cut x).map snapshot =
      [(false,some (.value (.returned (.native x))),none,[.selecting]),
       (false,none,some .suspended,[])] := by
  run_tac ProviderDeclaration.byConversion

set_option maxHeartbeats 600000 in
theorem delivered :
    (finish x y).map output =
      [(true,some (.pair x x),[.selecting]),(true,some (.pair y y),[.selecting])] := by
  run_tac ProviderDeclaration.byConversion

theorem root_valid : logbook.Valid root :=
  EffectOccurrences.initial_valid _ (s := initial twins)
    (by simp [initial,initialWorld,ReceiptGraph.SerialBound,ReceiptGraph.empty])

theorem valid : logbook.Valid (cut x) := Ledger.resume_valid _ root_valid

theorem no_replay :
    List.Disjoint (Ledger.trace (before x) root) (Ledger.trace (after y) (cut x)) :=
  Ledger.no_replay _ _ root_valid

set_option maxHeartbeats 600000 in
theorem charges :
    ((Ledger.trace (before x) root).length, (Ledger.trace (after y) (cut x)).length) =
      (1,1) := by
  run_tac ProviderDeclaration.byConversion

theorem charged_twice :
    (EffectOccurrences.visible watch (finish x y)).card = 2 := by
  have a := Ledger.count (before x) root_valid
  have b := Ledger.count (after y) (valid x)
  have old : (logbook.archive root).toFinset.card = 0 := by
    simp [Ledger.archive,root,logbook,initial,initialWorld,EffectOccurrences.book,
      EffectOccurrences.ids,ReceiptGraph.empty]
  have paid := charges x y
  change (logbook.archive (Ledger.resume (after y) (cut x))).toFinset.card = 2
  rw [b,(Prod.mk.inj paid).2,cut,a,old,(Prod.mk.inj paid).1]

def released (ss : List State) : List (Tower.Tm 0) :=
  ss.filterMap nativeResult

theorem none_yet : released (cut x) = [] := by
  run_tac ProviderDeclaration.byConversion

theorem cut_eq_iff : cut x = cut y ↔ x = y := by
  constructor
  · intro eq
    have same := congrArg (List.map snapshot) eq
    rw [reached,reached] at same
    simpa using same
  · rintro rfl; rfl

theorem releases :
    released (finish x y) = [.pair x x,.pair y y] := by
  run_tac ProviderDeclaration.byConversion

theorem sufficient_iff {A : Type*} (save : List State → A) :
    (∀ a b, save (cut a) = save (cut b) →
      ∀ next, released (finish a next) = released (finish b next)) ↔
      Function.Injective (save ∘ cut) := by
  constructor
  · intro test a b eq
    have same := test a b eq a
    rw [releases,releases] at same
    exact (Tm.pair.inj (List.cons.inj same).1).1
  · intro adequate a b eq next
    rw [adequate (show (save ∘ cut) a = (save ∘ cut) b from eq)]

theorem cannot_save_answers :
    ¬ ∀ a b, released (cut a) = released (cut b) →
      ∀ next, released (finish a next) = released (finish b next) := by
  intro test
  have wrong := (sufficient_iff released).mp test
    (a₁ := symbol "red") (a₂ := symbol "blue") (by simp [none_yet])
  have same := congrArg readName wrong
  simp [symbol,readName] at same

theorem all_or_none :
    (released (finish x y) = released (finish y y) ↔ x = y) ∧
    (released (finish x y) = released (finish x x) ↔ x = y) := by
  simp [releases,eq_comm]

open Toolkit

def surfaceCut (a : MClosed) : Config mkeys [] () MTy :=
  ⟨⟨5,0,sp⟩,filledA a ::ₘ pendingB ::ₘ deadCut a⟩

def row (x y : String) : Multiset (Set MClosed) :=
  ((finish (symbol x) (symbol y)).map fun s => ProviderSurface.namedPair (pairNames (nativeResult s)))

theorem reads (a b : String) :
    row a b = {pairOf (csym a) (csym a)} + diagBag [csym b] := by
  let look := fun r : Bool × Option (Tower.Tm 0) × List Event =>
    ProviderSurface.namedPair (pairNames r.2.1)
  have read := congrArg (List.map look) (delivered (symbol a) (symbol b))
  unfold row
  have test := congrArg (fun l : List (Set MClosed) => (l : Multiset (Set MClosed))) read
  simp only [List.map_map,List.map_cons,List.map_nil] at test
  refine test.trans ?_
  simp [look,ProviderSurface.namedPair,pairNames,readName,symbol,pairOf,diagBag,← Multiset.cons_coe]

theorem live (a b : String) :
    Runs D (Pat (bagBody [csym a])) supply startTwo (surfaceCut (csym a)) ∧
    SharedWorld.Outcomes D (Pat (letOperand [csym b])) supply (surfaceCut (csym a)) =
      {row a b} := by
  rw [reads]
  exact mixed_cut_revised (S := {[13]}) (csym a) (by simp [shareSites]) (letOperand_yields _)

/-- Holding the pending program fixed while changing its eventual
reply, or forgetting the already committed branch, both fail. -/
theorem bag_retains (a b c : String) :
    (row a c = row b c ↔ a = b) ∧ (row c a = row c b ↔ a = b) := by
  have cmp (i j : String) : pairOf (csym i) (csym i) = pairOf (csym j) (csym j) ↔ i = j := by
    refine ⟨fun h => ?_, by rintro rfl; rfl⟩
    have eq := (pairOf_inj h).1
    cases eq
    rfl
  simp only [reads,add_left_cancel_iff,add_right_cancel_iff,diagBag,add_zero,
    Multiset.singleton_inj,cmp,and_self]

end Mettapedia.Languages.MeTTa.PrimeComparisons.RevisedDemand
