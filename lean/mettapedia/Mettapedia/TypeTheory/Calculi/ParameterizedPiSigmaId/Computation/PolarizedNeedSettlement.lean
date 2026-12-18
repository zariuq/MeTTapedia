module

public import Mettapedia.GSLT.Distinction.FrontierSettlement
public import Mettapedia.Machines.BranchLocalNeed.EffectOccurrences
public import Mettapedia.Machines.BranchLocalNeed.AllocationBound
public import Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Computation.PolarizedNeedNaturalMachineLaws

/-!
# Whole-frontier reasoning for the polarized need machine

A continuation obligation covers all branches, including repeated
outcomes. Costs count performed emissions, not the sum of leaf logs.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation.PolarizedNeedMachine.Settlement

open Mettapedia.Machines.BranchLocalNeed NeedReference NeedAllocationBound
open Mettapedia.GSLT.Distinction.FrontierOccurrences
open Ledger.Stage

variable {H O E F U A : Type} {m : ℕ}

abbrev API (H O F U : Type) (m : ℕ) := O → Tm H m → Produced (Tm H m) F U

abbrev Ctrl (H O E F U : Type) (m : ℕ) :=
  Control (Local H O E F U m) (Resume H O E m) (Answer H O E m) F (Fault U)

abbrev Stk (H O E : Type) (m : ℕ) := List (Frame (Resume H O E m))

variable (api : API H O F U m) (see : NeedMachine H O E F U m → A)

def observe (api : API H O F U m) (E : Type) :=
  EffectOccurrences.stage (fun _ : E => true) (extension api)

def Finishes (w : NeedWorld H O E F U m) (c : Ctrl H O E F U m)
    (xs : List A) (cost : ℕ) : Prop :=
  ∀ work, (observe api E).Settles see [⟨w,c,work⟩] xs cost

variable {api see} {w w' : NeedWorld H O E F U m} {k k' : Ctrl H O E F U m}
    {xs ys : List A} {i j : ℕ}

theorem one {n : ℕ}
    (transition : ∀ work, ∃ nextWork,
      NeedLocalSteps.advance (extension api) ⟨w,k,work⟩ = [⟨w',k',nextWork⟩])
    (fee : ∀ work, ((observe api E).emit ⟨w,k,work⟩).length = n)
    (rest : Finishes api see w' k' xs j) :
    Finishes api see w k xs (n+j) := by
  intro work
  obtain ⟨after, step⟩ := transition work
  exact Settles.step ((NeedLocalSteps.ordered_advance ..).trans step) (fee work) (rest after)

theorem quiet
    (transition : ∀ work, ∃ nextWork,
      NeedLocalSteps.advance (extension api) ⟨w,k,work⟩ = [⟨w',k',nextWork⟩])
    (fee : ∀ work, (observe api E).emit ⟨w,k,work⟩ = [])
    (rest : Finishes api see w' k' xs j) :
    Finishes api see w k xs j := by
  simpa only [zero_add] using one (n := 0) transition
    (fun work => congrArg List.length (fee work)) rest

theorem two {v : NeedWorld H O E F U m} {c : Ctrl H O E F U m}
    (transition : ∀ work, ∃ left right,
      NeedLocalSteps.advance (extension api) ⟨w,k,work⟩ = [⟨w',k',left⟩,⟨v,c,right⟩])
    (fee : ∀ work, (observe api E).emit ⟨w,k,work⟩ = [])
    (left : Finishes api see w' k' xs i) (right : Finishes api see v c ys j) :
    Finishes api see w k (xs ++ ys) (i+j) := by
  intro work
  obtain ⟨a,b,step⟩ := transition work
  have pair := Settles.append (left a) (right b)
  rw [← Nat.zero_add (i+j)]
  exact Settles.step ((NeedLocalSteps.ordered_advance ..).trans step)
    (congrArg List.length (fee work)) pair

/-- The subcomputation may allocate and commit its private cells but
leaves all cells live on entry untouched. -/
structure Private (before after : NeedWorld H O E F U m) : Prop where
  bounded : SlotBound after
  next : before.nextCell ≤ after.nextCell
  old : ∀ c : CellId, c.slot < before.nextCell → after.heap.lookup c = before.heap.lookup c

theorem Private.refl (ok : SlotBound w) : Private w w :=
  ⟨ok,le_rfl,fun _ _ => rfl⟩

theorem Private.trans {v : NeedWorld H O E F U m} (h : Private w v) (g : Private v w') :
    Private w w' :=
  ⟨g.bounded, le_trans h.next g.next, fun c old =>
    (g.old c (lt_of_lt_of_le old h.next)).trans (h.old c old)⟩

theorem Private.allocate (ok : SlotBound w) {origin : Closure H O E m}
    {cell : CellId} (alloc : w.allocate? origin = some (w',cell)) :
    Private w w' := by
  refine ⟨ok.allocate alloc, (World.allocate?_nextCell alloc).symm ▸ Nat.le_succ _, ?_⟩
  intro c old
  apply World.allocate?_preserves_other alloc
  intro eq
  subst c
  rw [World.allocate?_fresh_cell alloc] at old
  exact Nat.lt_irrefl _ old

theorem Private.change {c : CellId} {entry : CellRecord (Closure H O E m) (Answer H O E m) F}
    (h : Private w w') (newSlot : w.nextCell ≤ c.slot) (hit : w'.heap.lookup c = some entry)
    (value : Cache (Answer H O E m) F) :
    Private w (w'.setKnownCache c entry value) := by
  refine ⟨h.bounded.setKnownCache hit value,h.next,?_⟩
  intro old occupied
  have ne : old ≠ c := fun eq => Nat.not_lt_of_ge newSlot (eq ▸ occupied)
  exact (Heap.setKnownCache_preserves_other _ _ _ ne).trans (h.old _ occupied)

theorem Private.log (h : Private w w')
    (p : ReceiptPayload (Closure H O E m) Rule (Answer H O E m) F (Fault U) E) :
    Private w (recorded w' p) :=
  ⟨h.bounded,h.next,h.old⟩

theorem Private.preserves (h : Private w w') (ok : SlotBound w) {c : CellId}
    {entry : CellRecord (Closure H O E m) (Answer H O E m) F}
    (hit : w.heap.lookup c = some entry) : w'.heap.lookup c = some entry :=
  (h.old _ (ok _ _ hit)).trans hit

open PolarizedNeedNaturalSemantics (enterWorld)

theorem Private.enter {v : NeedWorld H O E F U m} {c : CellId}
    {origin : Closure H O E m} (h : Private w v) (fresh : w.nextCell ≤ c.slot)
    (hit : v.heap.lookup c = some ⟨origin, .suspended⟩) (index : ℕ) (rule : Rule) :
    Private w (enterWorld v c origin index rule) := by
  let next := { v with nextEvaluator := v.nextEvaluator + 1 }
  have initial : Private w (next.fork index) := ⟨h.bounded,h.next,h.old⟩
  exact ((initial.change fresh hit (.evaluating v.nextEvaluator)).log
    (.evaluate c v.nextEvaluator)).log (.chooseRule c rule)

theorem enter_hit (v : NeedWorld H O E F U m) (c : CellId) (origin : Closure H O E m)
    (index : ℕ) (rule : Rule) :
    (enterWorld v c origin index rule).heap.lookup c =
      some ⟨origin,.evaluating v.nextEvaluator⟩ :=
  Heap.setKnownCache_lookup_same _ _ _ _

theorem commit {cell : CellId} {owner : EvaluatorId} {origin : Closure H O E m}
    {value : Answer H O E m} {stack : Stk H O E m}
    (hit : w.heap.lookup cell = some ⟨origin,.evaluating owner⟩)
    (rest : Finishes api see
      (recorded (w.setKnownCache cell ⟨origin,.evaluating owner⟩ (.value value))
        (.observe cell (.value value))) (.returned (.value value) stack) xs i) :
    Finishes api see w (.returned (.value value) (.commit cell owner :: stack)) xs i := by
  apply quiet _ _ rest
  · intro work
    refine ⟨work.bump 1 1 1 0, ?_⟩
    simp only [NeedLocalSteps.advance, NeedLocalSteps.step, NeedReference.step, hit,
      dite_true, finished]
  · intro work; rfl

theorem commit_private {cell : CellId} {owner : EvaluatorId} {origin : Closure H O E m}
    {value : Answer H O E m} {stack : Stk H O E m} (prev : Private w w')
    (fresh : w.nextCell ≤ cell.slot)
    (hit : w'.heap.lookup cell = some ⟨origin,.evaluating owner⟩)
    (rest : ∀ u, Private w u → u.heap.lookup cell = some ⟨origin,.value value⟩ →
      (∀ other, other ≠ cell → u.heap.lookup other = w'.heap.lookup other) →
      Finishes api see u (.returned (.value value) stack) xs i) :
    Finishes api see w' (.returned (.value value) (.commit cell owner :: stack)) xs i := by
  apply commit hit
  apply rest
  · exact (prev.change fresh hit (.value value)).log _
  · exact Heap.setKnownCache_lookup_same ..
  · exact fun _ diff => Heap.setKnownCache_preserves_other _ _ _ diff

theorem resume {token : Resume H O E m} {out : Outcome H O E F U m}
    {stack : Stk H O E m}
    (rest : Finishes api see w (.run (afterDemand token out) stack) xs i) :
    Finishes api see w (.returned out (.resume token :: stack)) xs i := by
  apply quiet _ _ rest
  · intro work; exact ⟨work.bump 0 0 0 0,rfl⟩
  · intro work; rfl

theorem demand {token : Resume H O E m} {cell : CellId} {stack : Stk H O E m}
    (rest : Finishes api see w (.force cell (.resume token :: stack)) xs i) :
    Finishes api see w (.run (.demand cell token) stack) xs i := by
  apply quiet _ _ rest
  · intro work; exact ⟨work.bump 0 0 0 0,rfl⟩
  · intro work; rfl

theorem local_step {state next : Local H O E F U m} {stack : Stk H O E m}
    (step : localStep state = some next)
    (rest : Finishes api see w (.run next stack) xs i) :
    Finishes api see w (.run state stack) xs i := by
  apply quiet _ _ rest
  · intro work
    exact ⟨work.bump 0 0 0 0, by
      simp only [NeedLocalSteps.advance, NeedLocalSteps.step, extension, step, finished]⟩
  · intro work
    simp only [observe, EffectOccurrences.stage, EffectOccurrences.issuedAt, extension, step]

theorem allocate_exact {state : Local H O E F U m} {stack : Stk H O E m}
    {origin : Closure H O E m} {token : Resume H O E m}
    (ok : SlotBound w) (fallback : localStep state = none)
    (action : PolarizedNeedMachine.action api state = .allocate origin token)
    (rest : ∀ v (c : CellId), Private w v → w.nextCell ≤ c.slot →
      v.heap.lookup c = some ⟨origin,.suspended⟩ →
      w.allocate? origin = some (v,c) →
      Finishes api see v (.run (afterAllocation token c) stack) xs i) :
    Finishes api see w (.run state stack) xs i := by
  obtain ⟨v,h⟩ := ok.allocate_succeeds origin 0
  apply quiet _ _ (rest v (w.freshCell 0) (Private.allocate ok h) le_rfl (World.allocate?_lookup_same h) h)
  · intro work
    exact ⟨work.bump 1 1 1 1, by
      simp only [NeedLocalSteps.advance, NeedLocalSteps.step, NeedReference.step,
        extension, reference, fallback, action, h, finished]⟩
  · intro work
    simp only [observe, EffectOccurrences.stage, EffectOccurrences.issuedAt, extension,
      reference, fallback, action]

theorem allocate {state : Local H O E F U m} {stack : Stk H O E m}
    {origin : Closure H O E m} {token : Resume H O E m}
    (ok : SlotBound w) (fallback : localStep state = none)
    (action : PolarizedNeedMachine.action api state = .allocate origin token)
    (rest : ∀ v (c : CellId), Private w v → w.nextCell ≤ c.slot →
      v.heap.lookup c = some ⟨origin,.suspended⟩ →
      Finishes api see v (.run (afterAllocation token c) stack) xs i) :
    Finishes api see w (.run state stack) xs i :=
  allocate_exact ok fallback action (fun v c ext fresh hit _ => rest v c ext fresh hit)

theorem entry {cell : CellId} {origin : Closure H O E m} {stack : Stk H O E m}
    (hit : w.heap.lookup cell = some ⟨origin,.suspended⟩)
    (single : alternatives (StableFault := F) (NativeFault := U) origin = [(.entry,.evaluate origin .done)])
    (rest : Finishes api see (enterWorld w cell origin 0 .entry)
      (.run (.evaluate origin .done) (.commit cell w.nextEvaluator :: stack)) xs i) :
    Finishes api see w (.force cell stack) xs i := by
  apply quiet _ _ rest
  · intro work
    exact ⟨work.bump 1 1 2 0, by
      simp only [NeedLocalSteps.advance, NeedLocalSteps.step, NeedReference.step,
        extension, reference, hit, single, finished, branchAlternatives, enterWorld, recorded]⟩
  · intro work; rfl

theorem fork {cell : CellId} {origin left right : Closure H O E m} {stack : Stk H O E m}
    (hit : w.heap.lookup cell = some ⟨origin,.suspended⟩)
    (choice : alternatives (StableFault := F) (NativeFault := U) origin =
      [(.left,.evaluate left .done),(.right,.evaluate right .done)])
    (one : Finishes api see (enterWorld w cell origin 0 .left)
      (.run (.evaluate left .done) (.commit cell w.nextEvaluator :: stack)) xs i)
    (other : Finishes api see (enterWorld w cell origin 1 .right)
      (.run (.evaluate right .done) (.commit cell w.nextEvaluator :: stack)) ys j) :
    Finishes api see w (.force cell stack) (xs ++ ys) (i+j) := by
  apply two _ _ one other
  · intro work
    exact ⟨work.bump 1 1 2 0, work.bump 1 1 2 0, by
      simp only [NeedLocalSteps.advance, NeedLocalSteps.step, NeedReference.step,
        extension, reference, hit, choice, finished, branchAlternatives, enterWorld, recorded]⟩
  · intro work; rfl

theorem cached {cell : CellId} {origin : Closure H O E m} {stack : Stk H O E m}
    {value : Answer H O E m} (hit : w.heap.lookup cell = some ⟨origin,.value value⟩)
    (rest : Finishes api see (recorded w (.observe cell (.value value)))
      (.returned (.value value) stack) xs i) :
    Finishes api see w (.force cell stack) xs i := by
  apply quiet _ _ rest
  · intro work
    exact ⟨work.bump 1 0 1 0, by
      simp only [NeedLocalSteps.advance, NeedLocalSteps.step, NeedReference.step,
        hit, finished]⟩
  · intro work; rfl

def result (x : Tm H m) : Outcome H O E F U m := .value (.returned (.native x))

theorem deliver_result (kont : Kont H O E m) (x : Tm H m) :
    deliver (StableFault := F) (NativeFault := U) (result x) kont =
      .complete (finish (result x) kont) := by
  induction kont generalizing x with
  | pair first _ ih => exact ih (.pair first x)
  | _ => rfl

theorem delivered {x : Tm H m} {kont : Kont H O E m} {stack : Stk H O E m}
    (rest : Finishes api see w (.returned (finish (result x) kont) stack) xs i) :
    Finishes api see w (.returned (result x) (.resume (.finish kont) :: stack)) xs i := by
  apply resume
  rw [afterDemand, deliver_result]
  apply quiet _ _ rest
  · intro work; exact ⟨work.bump 0 0 0 0,rfl⟩
  · intro work; rfl

end Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation.PolarizedNeedMachine.Settlement
