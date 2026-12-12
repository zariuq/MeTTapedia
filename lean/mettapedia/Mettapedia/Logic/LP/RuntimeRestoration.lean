module

public import Mettapedia.Logic.LP.RuntimeReadback
public import Mettapedia.Logic.LP.RuntimeUnification

/-!
# Restoration: memory-operation laws and exact choice-point recovery

Function-free heaps, the targeted readback equations and their fuel
monotonicity, complete inversions of the runtime's write/allocate/set
operations, machine stepping helpers, dereference-root laws — and the
`Extends` write/allocation history with its exact unwind/restore theorems:
restoring a checkpoint recovers the checkpointed memory verbatim.
-/


@[expose] public section

namespace Mettapedia.Logic.LP
namespace RuntimeUnificationSoundness

open RuntimeTerm RuntimeUnification RuntimeReadback
/-! ## Function-free heaps -/

/-- No compound cells anywhere in the heap. -/
def FunctionFree {σ : LPSignature} (heap : Heap σ) : Prop :=
  ∀ (address : Addr) (symbol : σ.functionSymbols) (args : Array Addr),
    heap[address]? ≠ some (Cell.app symbol args)

/-! ## Targeted readback equations -/

theorem readTermFuel_invalid {σ : LPSignature} (heap : Heap σ)
    (fuel address : Nat) (h : heap[address]? = none) :
    readTermFuel heap (fuel + 1) address =
      .error (.invalidAddress address) := by
  simp [readTermFuel, h]

theorem readTermFuel_app {σ : LPSignature} (heap : Heap σ)
    (fuel address : Nat) (symbol : σ.functionSymbols) (args : Array Addr)
    (h : heap[address]? = some (Cell.app symbol args)) :
    readTermFuel heap (fuel + 1) address =
      (do
        let children ← readListFuel heap fuel args.toList
        if hLength : children.length = σ.functionArity symbol then
          Except.ok (.app symbol
            fun index => children.get (Fin.cast hLength.symm index))
        else
          Except.error .arityMismatch) := by
  simp [readTermFuel, h]

/-! ## Fuel monotonicity of readback -/

theorem readListFuel_mono {σ : LPSignature} {heap : Heap σ} {fuel : Nat}
    (termMono : ∀ address term, readTermFuel heap fuel address = .ok term →
      readTermFuel heap (fuel + 1) address = .ok term) :
    ∀ (addresses : List Addr) (terms : List (Term σ)),
      readListFuel heap fuel addresses = .ok terms →
      readListFuel heap (fuel + 1) addresses = .ok terms := by
  intro addresses
  induction addresses with
  | nil => intro terms h; simpa [readListFuel] using h
  | cons head tail tailIh =>
      intro terms h
      simp only [readListFuel, Bind.bind, Except.bind] at h ⊢
      cases hHead : readTermFuel heap fuel head with
      | error e => rw [hHead] at h; simp at h
      | ok headTerm =>
          rw [hHead] at h
          rw [termMono head headTerm hHead]
          cases hTail : readListFuel heap fuel tail with
          | error e => rw [hTail] at h; simp at h
          | ok tailTerms =>
              rw [hTail] at h
              rw [tailIh tailTerms hTail]
              exact h

theorem readTermFuel_mono {σ : LPSignature} (heap : Heap σ) :
    ∀ (fuel : Nat) (address : Addr) (term : Term σ),
      readTermFuel heap fuel address = .ok term →
      readTermFuel heap (fuel + 1) address = .ok term := by
  intro fuel
  induction fuel with
  | zero => intro address term h; simp [readTermFuel] at h
  | succ fuel ih =>
      intro address term h
      cases hcell : heap[address]? with
      | none =>
          rw [readTermFuel_invalid heap fuel address hcell] at h
          exact absurd h (by simp)
      | some cell =>
          cases cell with
          | var identity link =>
              cases link with
              | none =>
                  rw [readTermFuel_unbound heap fuel address identity hcell] at h
                  rw [readTermFuel_unbound heap (fuel + 1) address identity hcell]
                  exact h
              | some target =>
                  rw [readTermFuel_link heap fuel address target identity hcell] at h
                  rw [readTermFuel_link heap (fuel + 1) address target identity hcell]
                  exact ih target term h
          | const symbol =>
              rw [readTermFuel_const heap fuel address symbol hcell] at h
              rw [readTermFuel_const heap (fuel + 1) address symbol hcell]
              exact h
          | app symbol args =>
              rw [readTermFuel_app heap fuel address symbol args hcell] at h
              rw [readTermFuel_app heap (fuel + 1) address symbol args hcell]
              simp only [Bind.bind, Except.bind] at h ⊢
              cases hArgs : readListFuel heap fuel args.toList with
              | error e => rw [hArgs] at h; simp at h
              | ok children =>
                  rw [hArgs] at h
                  rw [readListFuel_mono (fun a t => ih a t) args.toList
                    children hArgs]
                  exact h

theorem readTermFuel_mono_le {σ : LPSignature} (heap : Heap σ)
    {small large : Nat} (hle : small ≤ large) (address : Addr) (term : Term σ)
    (hRead : readTermFuel heap small address = .ok term) :
    readTermFuel heap large address = .ok term := by
  induction hle with
  | refl => exact hRead
  | step _ ih => exact readTermFuel_mono heap _ address term ih

/-! ## Root convergence -/

/-- Two addresses dereference to one shared root at some explicit fuel.  The
existential fuel makes the predicate budget-free: it is preserved verbatim when
later bindings lengthen chains elsewhere. -/
def ConvergedAt {σ : LPSignature} (heap : Heap σ) (left right : Addr) : Prop :=
  ∃ fuel root,
    Heap.derefLoop heap fuel left = .ok (.root root) ∧
    Heap.derefLoop heap fuel right = .ok (.root root)

/-- On a function-free heap, reading an address is reading its dereference
root: the chain fuel shifts out and the leaf costs one. -/
theorem readTermFuel_of_root {σ : LPSignature} {heap : Heap σ}
    (ff : FunctionFree heap) :
    ∀ (fuel : Nat) (address root : Addr),
      Heap.derefLoop heap fuel address = .ok (.root root) →
      ∀ extra, readTermFuel heap (fuel + extra) address =
        readTermFuel heap (1 + extra) root := by
  intro fuel
  induction fuel with
  | zero => intro address root h extra; simp [Heap.derefLoop] at h
  | succ fuel ih =>
      intro address root h extra
      cases hcell : heap[address]? with
      | none => simp [Heap.derefLoop, hcell] at h
      | some cell =>
          cases cell with
          | var identity link =>
              cases link with
              | some target =>
                  simp only [Heap.derefLoop, hcell] at h
                  have shift : fuel + 1 + extra = (fuel + extra) + 1 := by omega
                  rw [shift,
                    readTermFuel_link heap (fuel + extra) address target identity hcell]
                  exact ih target root h extra
              | none =>
                  simp only [Heap.derefLoop, hcell] at h
                  obtain rfl : address = root := by simpa using h
                  have shift : fuel + 1 + extra = (fuel + extra) + 1 := by omega
                  have shift' : 1 + extra = extra + 1 := by omega
                  rw [shift, shift',
                    readTermFuel_unbound heap (fuel + extra) address identity hcell,
                    readTermFuel_unbound heap extra address identity hcell]
          | const symbol =>
              simp only [Heap.derefLoop, hcell] at h
              obtain rfl : address = root := by simpa using h
              have shift : fuel + 1 + extra = (fuel + extra) + 1 := by omega
              have shift' : 1 + extra = extra + 1 := by omega
              rw [shift, shift',
                readTermFuel_const heap (fuel + extra) address symbol hcell,
                readTermFuel_const heap extra address symbol hcell]
          | app symbol args => exact absurd hcell (ff address symbol args)

/-- Walking a dereference chain down to its root never needs more readback
fuel.  Unlike `readTermFuel_of_root`, this statement is valid for application
roots: it transports one *successful* finite readback instead of equating two
different fuel budgets syntactically. -/
theorem readTermFuel_descend {σ : LPSignature} {heap : Heap σ} :
    ∀ (chainFuel : Nat) (address root : Addr),
      Heap.derefLoop heap chainFuel address = .ok (.root root) →
      ∀ (readFuel : Nat) (term : Term σ),
        readTermFuel heap readFuel address = .ok term →
        ∃ rootFuel ≤ readFuel,
          readTermFuel heap rootFuel root = .ok term := by
  intro chainFuel
  induction chainFuel with
  | zero =>
      intro address root h
      simp [Heap.derefLoop] at h
  | succ chainFuel ih =>
      intro address root h readFuel term hread
      cases hcell : heap[address]? with
      | none => simp [Heap.derefLoop, hcell] at h
      | some cell =>
          cases cell with
          | var identity link =>
              cases link with
              | some target =>
                  simp only [Heap.derefLoop, hcell] at h
                  cases readFuel with
                  | zero => simp [readTermFuel] at hread
                  | succ readFuel =>
                      rw [readTermFuel_link heap readFuel address target
                        identity hcell] at hread
                      obtain ⟨rootFuel, hle, hroot⟩ :=
                        ih target root h readFuel term hread
                      exact ⟨rootFuel, Nat.le_succ_of_le hle, hroot⟩
              | none =>
                  simp only [Heap.derefLoop, hcell] at h
                  obtain rfl : address = root := by simpa using h
                  exact ⟨readFuel, Nat.le_refl _, hread⟩
          | const symbol =>
              simp only [Heap.derefLoop, hcell] at h
              obtain rfl : address = root := by simpa using h
              exact ⟨readFuel, Nat.le_refl _, hread⟩
          | app symbol args =>
              simp only [Heap.derefLoop, hcell] at h
              obtain rfl : address = root := by simpa using h
              exact ⟨readFuel, Nat.le_refl _, hread⟩

/-- Converged addresses have equal finite readbacks on arbitrary heaps.
Application nodes are allowed; rational cycles remain excluded explicitly by
the two `.ok` premises. -/
theorem ConvergedAt.readTerm_eq_finite {σ : LPSignature} {heap : Heap σ}
    {left right : Addr} (converged : ConvergedAt heap left right)
    {leftTerm rightTerm : Term σ}
    (hLeft : Heap.readTerm heap left = .ok leftTerm)
    (hRight : Heap.readTerm heap right = .ok rightTerm) :
    leftTerm = rightTerm := by
  obtain ⟨chainFuel, root, hL, hR⟩ := converged
  let commonFuel := chainFuel + (heap.size + 1)
  have hLBig : readTermFuel heap commonFuel left = .ok leftTerm :=
    readTermFuel_mono_le heap (by
      dsimp [commonFuel]
      omega) left leftTerm hLeft
  have hRBig : readTermFuel heap commonFuel right = .ok rightTerm :=
    readTermFuel_mono_le heap (by
      dsimp [commonFuel]
      omega) right rightTerm hRight
  obtain ⟨leftFuel, hLeftLe, hLeftRoot⟩ :=
    readTermFuel_descend chainFuel left root hL commonFuel leftTerm hLBig
  obtain ⟨rightFuel, hRightLe, hRightRoot⟩ :=
    readTermFuel_descend chainFuel right root hR commonFuel rightTerm hRBig
  have hLeftCommon : readTermFuel heap commonFuel root = .ok leftTerm :=
    readTermFuel_mono_le heap hLeftLe root leftTerm hLeftRoot
  have hRightCommon : readTermFuel heap commonFuel root = .ok rightTerm :=
    readTermFuel_mono_le heap hRightLe root rightTerm hRightRoot
  have : (Except.ok leftTerm : Except ReadbackError (Term σ)) =
      .ok rightTerm := hLeftCommon.symm.trans hRightCommon
  simpa using this

/-- Converged addresses have equal finite readbacks: the load-bearing bridge
from machine facts to term equality.  Stated `.ok`-conditionally so cyclic
(rational) readbacks are excluded honestly rather than silently. -/
theorem ConvergedAt.readTerm_eq {σ : LPSignature} {heap : Heap σ}
    (_ff : FunctionFree heap) {left right : Addr}
    (converged : ConvergedAt heap left right)
    {leftTerm rightTerm : Term σ}
    (hLeft : Heap.readTerm heap left = .ok leftTerm)
    (hRight : Heap.readTerm heap right = .ok rightTerm) :
    leftTerm = rightTerm :=
  converged.readTerm_eq_finite hLeft hRight

/-! ## Write-frame facts for machine bindings -/

/-- Invert a successful `Memory.write`: the new heap is `set`, in bounds. -/
theorem write_ok_heap {σ : LPSignature} {memory memory' : Memory σ}
    {address : Addr} {cell : Cell σ}
    (h : memory.write address cell = .ok memory') :
    ∃ hlt : address < memory.heap.size,
      memory'.heap = memory.heap.set address cell hlt := by
  unfold Memory.write at h
  split at h
  · split at h
    · split at h
      · exact ⟨‹_›, by cases h; rfl⟩
      · rcases hfind :
            (Cell.references cell).find?
              (fun target => decide (memory.heap.size ≤ target)) with _ | t <;>
          rw [hfind] at h <;> cases h
    · cases h
  · cases h

theorem heap_set_size {σ : LPSignature} (heap : Heap σ) (address : Addr)
    (cell : Cell σ) (hlt : address < heap.size) :
    (heap.set address cell hlt).size = heap.size := by
  simp

theorem heap_set_get_ne {σ : LPSignature} (heap : Heap σ) {address other : Addr}
    (cell : Cell σ) (hlt : address < heap.size) (hne : other ≠ address) :
    (heap.set address cell hlt)[other]? = heap[other]? := by
  simp [hne.symm]

theorem heap_set_get_self {σ : LPSignature} (heap : Heap σ) {address : Addr}
    (cell : Cell σ) (hlt : address < heap.size) :
    (heap.set address cell hlt)[address]? = some cell := by
  simp [hlt]

/-! ## Dereference persistence under one binding -/

/-- Dereference results are monotone in fuel (root results). -/
theorem derefLoop_mono {σ : LPSignature} (heap : Heap σ) :
    ∀ (fuel : Nat) (address root : Addr),
      Heap.derefLoop heap fuel address = .ok (.root root) →
      Heap.derefLoop heap (fuel + 1) address = .ok (.root root) := by
  intro fuel
  induction fuel with
  | zero => intro address root h; simp [Heap.derefLoop] at h
  | succ fuel ih =>
      intro address root h
      cases hcell : heap[address]? with
      | none => simp [Heap.derefLoop, hcell] at h
      | some cell =>
          cases cell with
          | var identity link =>
              cases link with
              | some target =>
                  simp only [Heap.derefLoop, hcell] at h ⊢
                  exact ih target root h
              | none => simpa only [Heap.derefLoop, hcell] using h
          | const symbol => simpa only [Heap.derefLoop, hcell] using h
          | app symbol args => simpa only [Heap.derefLoop, hcell] using h

theorem derefLoop_mono_le {σ : LPSignature} (heap : Heap σ)
    {small large : Nat} (hle : small ≤ large) {address root : Addr}
    (h : Heap.derefLoop heap small address = .ok (.root root)) :
    Heap.derefLoop heap large address = .ok (.root root) := by
  induction hle with
  | refl => exact h
  | step _ ih => exact derefLoop_mono heap _ address root ih

/-- Chains that end at a root other than the freshly bound cell are untouched
by the binding: the bound cell was an unbound-variable *terminal*, so it can
only ever appear as a chain's endpoint. -/
theorem derefLoop_frame {σ : LPSignature} {heap heap' : Heap σ}
    {bound : Addr} {identity : σ.vars}
    (hBound : heap[bound]? = some (Cell.var identity none))
    (hFrame : ∀ other, other ≠ bound → heap'[other]? = heap[other]?) :
    ∀ (fuel : Nat) (address root : Addr),
      Heap.derefLoop heap fuel address = .ok (.root root) → root ≠ bound →
      Heap.derefLoop heap' fuel address = .ok (.root root) := by
  intro fuel
  induction fuel with
  | zero => intro address root h _; simp [Heap.derefLoop] at h
  | succ fuel ih =>
      intro address root h hroot
      by_cases hz : address = bound
      · subst hz
        simp only [Heap.derefLoop, hBound] at h
        obtain rfl : address = root := by simpa using h
        exact absurd rfl hroot
      · cases hcell : heap[address]? with
        | none => simp [Heap.derefLoop, hcell] at h
        | some cell =>
            have hcell' : heap'[address]? = some cell := by
              rw [hFrame address hz]; exact hcell
            cases cell with
            | var identity₂ link =>
                cases link with
                | some target₂ =>
                    simp only [Heap.derefLoop, hcell] at h
                    simp only [Heap.derefLoop, hcell']
                    exact ih target₂ root h hroot
                | none =>
                    simp only [Heap.derefLoop, hcell] at h
                    simp only [Heap.derefLoop, hcell']
                    exact h
            | const symbol =>
                simp only [Heap.derefLoop, hcell] at h
                simp only [Heap.derefLoop, hcell']
                exact h
            | app symbol args =>
                simp only [Heap.derefLoop, hcell] at h
                simp only [Heap.derefLoop, hcell']
                exact h

/-- Chains that ended at the freshly bound cell continue to the binding's
target root, one hop longer. -/
theorem derefLoop_redirect {σ : LPSignature} {heap heap' : Heap σ}
    {bound : Addr} {identity : σ.vars} {target : Addr}
    (hBound : heap[bound]? = some (Cell.var identity none))
    (hFrame : ∀ other, other ≠ bound → heap'[other]? = heap[other]?)
    (hBound' : heap'[bound]? = some (Cell.var identity (some target)))
    (hTargetLeaf : ∀ fuel, Heap.derefLoop heap' (fuel + 1) target =
      .ok (.root target)) :
    ∀ (fuel : Nat) (address : Addr),
      Heap.derefLoop heap fuel address = .ok (.root bound) →
      Heap.derefLoop heap' (fuel + 1) address = .ok (.root target) := by
  intro fuel
  induction fuel with
  | zero => intro address h; simp [Heap.derefLoop] at h
  | succ fuel ih =>
      intro address h
      by_cases hz : address = bound
      · subst hz
        simp only [Heap.derefLoop, hBound']
        exact hTargetLeaf fuel
      · cases hcell : heap[address]? with
        | none => simp [Heap.derefLoop, hcell] at h
        | some cell =>
            have hcell' : heap'[address]? = some cell := by
              rw [hFrame address hz]; exact hcell
            cases cell with
            | var identity₂ link =>
                cases link with
                | some target₂ =>
                    simp only [Heap.derefLoop, hcell] at h
                    simp only [Heap.derefLoop, hcell']
                    exact ih target₂ h
                | none =>
                    simp only [Heap.derefLoop, hcell] at h
                    obtain rfl : address = bound := by simpa using h
                    exact absurd rfl hz
            | const symbol =>
                simp only [Heap.derefLoop, hcell] at h
                obtain rfl : address = bound := by simpa using h
                exact absurd rfl hz
            | app symbol args =>
                simp only [Heap.derefLoop, hcell] at h
                obtain rfl : address = bound := by simpa using h
                exact absurd rfl hz

/-! ## Discharged pairs: the run invariant's currency -/

/-- Leaf cells are dereference fixed points. -/
theorem derefLoop_leaf {σ : LPSignature} {heap : Heap σ} {address : Addr}
    {cell : Cell σ} (hcell : heap[address]? = some cell)
    (hleaf : ∀ identity target, cell ≠ Cell.var identity (some target)) :
    ∀ fuel, Heap.derefLoop heap (fuel + 1) address = .ok (.root address) := by
  intro fuel
  cases cell with
  | var identity link =>
      cases link with
      | none => simp [Heap.derefLoop, hcell]
      | some target => exact absurd rfl (hleaf identity target)
  | const symbol => simp [Heap.derefLoop, hcell]
  | app symbol args => simp [Heap.derefLoop, hcell]

/-- A discharged unification pair: either both sides converge to one root, or
both roots hold the same constant.  Exactly the two ways the machine ever
discharges a pair on a function-free heap. -/
def GoodPair {σ : LPSignature} (heap : Heap σ) (left right : Addr) : Prop :=
  ConvergedAt heap left right ∨
  ∃ fuel leftRoot rightRoot symbol,
    Heap.derefLoop heap fuel left = .ok (.root leftRoot) ∧
    Heap.derefLoop heap fuel right = .ok (.root rightRoot) ∧
    heap[leftRoot]? = some (Cell.const symbol) ∧
    heap[rightRoot]? = some (Cell.const symbol)

theorem GoodPair.symm {σ : LPSignature} {heap : Heap σ} {left right : Addr}
    (h : GoodPair heap left right) : GoodPair heap right left := by
  rcases h with ⟨fuel, root, hL, hR⟩ | ⟨fuel, ρl, ρr, symbol, hL, hR, hCl, hCr⟩
  · exact .inl ⟨fuel, root, hR, hL⟩
  · exact .inr ⟨fuel, ρr, ρl, symbol, hR, hL, hCr, hCl⟩

/-- Discharge by shared root (identical-root and fresh-binding cases). -/
theorem GoodPair.of_same_root {σ : LPSignature} {heap : Heap σ}
    {left right root : Addr} {fuel : Nat}
    (hL : Heap.derefLoop heap fuel left = .ok (.root root))
    (hR : Heap.derefLoop heap fuel right = .ok (.root root)) :
    GoodPair heap left right :=
  .inl ⟨fuel, root, hL, hR⟩

/-- Discharge by equal constants. -/
theorem GoodPair.of_const {σ : LPSignature} {heap : Heap σ}
    {left right leftRoot rightRoot : Addr} {fuel : Nat} {symbol : σ.constants}
    (hL : Heap.derefLoop heap fuel left = .ok (.root leftRoot))
    (hR : Heap.derefLoop heap fuel right = .ok (.root rightRoot))
    (hCl : heap[leftRoot]? = some (Cell.const symbol))
    (hCr : heap[rightRoot]? = some (Cell.const symbol)) :
  GoodPair heap left right :=
  .inr ⟨fuel, leftRoot, rightRoot, symbol, hL, hR, hCl, hCr⟩

/-- Two addresses are semantically equal whenever both admit finite LP-term
readbacks.  The condition deliberately says nothing about a rational cycle,
whose readback is an explicit error. -/
def FiniteEqual {σ : LPSignature} (heap : Heap σ)
    (left right : Addr) : Prop :=
  ∀ {leftTerm rightTerm : Term σ},
    Heap.readTerm heap left = .ok leftTerm →
    Heap.readTerm heap right = .ok rightTerm →
    leftTerm = rightTerm

/-- Every allocated address has a finite canonical readback.  This is the
precise boundary between finite-term LP semantics and successful rational
graph states; it does not constrain the executable unifier.  Whole-heap
finiteness is intentional: an occurs-check-free cyclic unification in an
apparently irrelevant local variable can make a runtime branch succeed even
when no finite SLD resolution step exists. -/
def FiniteReadback {σ : LPSignature} (heap : Heap σ) : Prop :=
  ∀ address, address < heap.size →
    ∃ term, Heap.readTerm heap address = .ok term

theorem FiniteEqual.symm {σ : LPSignature} {heap : Heap σ}
    {left right : Addr} (h : FiniteEqual heap left right) :
    FiniteEqual heap right left := by
  intro rightTerm leftTerm hRight hLeft
  exact (h hLeft hRight).symm

/-- Reading through a dereference chain ending at a constant can only produce
that constant. -/
theorem readTerm_eq_const_of_root {σ : LPSignature} {heap : Heap σ}
    {address root : Addr} {fuel : Nat} {symbol : σ.constants}
    {term : Term σ}
    (hRoot : Heap.derefLoop heap fuel address = .ok (.root root))
    (hCell : heap[root]? = some (Cell.const symbol))
    (hRead : Heap.readTerm heap address = .ok term) :
    term = .const symbol := by
  obtain ⟨rootFuel, _hle, hRootRead⟩ :=
    readTermFuel_descend fuel address root hRoot (heap.size + 1) term hRead
  cases rootFuel with
  | zero => simp [readTermFuel] at hRootRead
  | succ rootFuel =>
      rw [readTermFuel_const heap rootFuel root symbol hCell] at hRootRead
      simpa using hRootRead.symm

/-- Every discharged leaf/convergence pair is finitely equal on an arbitrary
heap.  This is the semantic leaf used by the compound visited-graph
certificate; no function-free premise remains. -/
theorem GoodPair.finiteEqual {σ : LPSignature} {heap : Heap σ}
    {left right : Addr} (h : GoodPair heap left right) :
    FiniteEqual heap left right := by
  intro leftTerm rightTerm hLeft hRight
  rcases h with hConverged |
      ⟨fuel, leftRoot, rightRoot, symbol, hL, hR, hCl, hCr⟩
  · exact hConverged.readTerm_eq_finite hLeft hRight
  · have hLeftTerm : leftTerm = .const symbol :=
      readTerm_eq_const_of_root hL hCl hLeft
    have hRightTerm : rightTerm = .const symbol :=
      readTerm_eq_const_of_root hR hCr hRight
    exact hLeftTerm.trans hRightTerm.symm

/-- An equation is covered either by an already discharged leaf pair or by a
pair of application roots recorded in the graph unifier's visited set. -/
def VisitedRelated {σ : LPSignature} (heap : Heap σ)
    (visited : List (Addr × Addr)) (left right : Addr) : Prop :=
  GoodPair heap left right ∨
  ∃ leftFuel rightFuel leftRoot rightRoot,
    Heap.derefLoop heap leftFuel left = .ok (.root leftRoot) ∧
    Heap.derefLoop heap rightFuel right = .ok (.root rightRoot) ∧
    orderedPair leftRoot rightRoot ∈ visited

theorem VisitedRelated.symm {σ : LPSignature} {heap : Heap σ}
    {visited : List (Addr × Addr)} {left right : Addr}
    (h : VisitedRelated heap visited left right) :
    VisitedRelated heap visited right left := by
  rcases h with hGood |
      ⟨leftFuel, rightFuel, leftRoot, rightRoot, hLeft, hRight, hMem⟩
  · exact .inl hGood.symm
  · refine .inr ⟨rightFuel, leftFuel, rightRoot, leftRoot, hRight, hLeft, ?_⟩
    have hPair : orderedPair rightRoot leftRoot =
        orderedPair leftRoot rightRoot := by
      unfold orderedPair
      by_cases hlr : leftRoot ≤ rightRoot
      · by_cases hrl : rightRoot ≤ leftRoot
        · have heq := Nat.le_antisymm hlr hrl
          subst rightRoot
          simp
        · simp [hlr, hrl]
      · have hrl : rightRoot ≤ leftRoot :=
          Nat.le_of_lt (Nat.lt_of_not_ge hlr)
        simp [hlr, hrl]
    rw [hPair]
    exact hMem

/-- Every recorded application pair has matching heads and every pair of
corresponding children is itself covered.  This is a finite graph certificate,
not a second operational semantics. -/
def VisitedClosed {σ : LPSignature} (heap : Heap σ)
    (visited : List (Addr × Addr)) : Prop :=
  ∀ pair ∈ visited,
    ∃ symbol leftArgs rightArgs,
      heap[pair.1]? = some (Cell.app symbol leftArgs) ∧
      heap[pair.2]? = some (Cell.app symbol rightArgs) ∧
      leftArgs.size = rightArgs.size ∧
      ∀ k (hkLeft : k < leftArgs.size) (hkRight : k < rightArgs.size),
        VisitedRelated heap visited leftArgs[k] rightArgs[k]

/-- During a run, an equation is covered when it is already related or still
owned by the real comparison agenda. -/
def PendingRelated {σ : LPSignature} (heap : Heap σ)
    (agenda visited : List (Addr × Addr)) (left right : Addr) : Prop :=
  VisitedRelated heap visited left right ∨
    (left, right) ∈ agenda ∨ (right, left) ∈ agenda

/-- A fixed set of equations remains represented by the discharged graph or
the current agenda. -/
def EquationsCovered {σ : LPSignature} (heap : Heap σ)
    (agenda visited equations : List (Addr × Addr)) : Prop :=
  ∀ pair ∈ equations,
    PendingRelated heap agenda visited pair.1 pair.2

/-- Run-time form of `VisitedClosed`: children of a recorded application pair
may still be pending on the actual unifier agenda. -/
def VisitedCovered {σ : LPSignature} (heap : Heap σ)
    (agenda visited : List (Addr × Addr)) : Prop :=
  ∀ pair ∈ visited,
    ∃ symbol leftArgs rightArgs,
      heap[pair.1]? = some (Cell.app symbol leftArgs) ∧
      heap[pair.2]? = some (Cell.app symbol rightArgs) ∧
      leftArgs.size = rightArgs.size ∧
      ∀ k (hkLeft : k < leftArgs.size) (hkRight : k < rightArgs.size),
        PendingRelated heap agenda visited leftArgs[k] rightArgs[k]

theorem VisitedCovered.toClosed {σ : LPSignature} {heap : Heap σ}
    {visited : List (Addr × Addr)}
    (h : VisitedCovered heap [] visited) : VisitedClosed heap visited := by
  intro pair hPair
  obtain ⟨symbol, leftArgs, rightArgs, hLeft, hRight, hSizes,
    hChildren⟩ := h pair hPair
  refine ⟨symbol, leftArgs, rightArgs, hLeft, hRight, hSizes, ?_⟩
  intro k hkLeft hkRight
  rcases hChildren k hkLeft hkRight with hRelated | hPending
  · exact hRelated
  · rcases hPending with hForward | hReverse <;> simp at *

theorem VisitedRelated.mono_visited {σ : LPSignature} {heap : Heap σ}
    {visited visited' : List (Addr × Addr)} {left right : Addr}
    (hSub : ∀ pair ∈ visited, pair ∈ visited')
    (h : VisitedRelated heap visited left right) :
    VisitedRelated heap visited' left right := by
  rcases h with hGood |
      ⟨leftFuel, rightFuel, leftRoot, rightRoot, hLeft, hRight, hMem⟩
  · exact .inl hGood
  · exact .inr ⟨leftFuel, rightFuel, leftRoot, rightRoot,
      hLeft, hRight, hSub _ hMem⟩

theorem EquationsCovered.toRelated {σ : LPSignature} {heap : Heap σ}
    {visited equations : List (Addr × Addr)}
    (h : EquationsCovered heap [] visited equations) :
    ∀ pair ∈ equations, VisitedRelated heap visited pair.1 pair.2 := by
  intro pair hPair
  rcases h pair hPair with hRelated | hPending
  · exact hRelated
  · rcases hPending with hForward | hReverse <;> simp at *

theorem PendingRelated.consume {σ : LPSignature} {heap : Heap σ}
    {head : Addr × Addr} {rest visited : List (Addr × Addr)}
    {left right : Addr}
    (headRelated : VisitedRelated heap visited head.1 head.2)
    (h : PendingRelated heap (head :: rest) visited left right) :
    PendingRelated heap rest visited left right := by
  rcases h with hRelated | hPending
  · exact .inl hRelated
  · rcases hPending with hForward | hReverse
    · rcases List.mem_cons.mp hForward with hHead | hRest
      · have hEq : (left, right) = head := hHead
        cases hEq
        exact .inl headRelated
      · exact .inr (.inl hRest)
    · rcases List.mem_cons.mp hReverse with hHead | hRest
      · have hEq : (right, left) = head := hHead
        cases hEq
        exact .inl headRelated.symm
      · exact .inr (.inr hRest)

theorem EquationsCovered.consume {σ : LPSignature} {heap : Heap σ}
    {head : Addr × Addr} {rest visited equations : List (Addr × Addr)}
    (covered : EquationsCovered heap (head :: rest) visited equations)
    (headRelated : VisitedRelated heap visited head.1 head.2) :
    EquationsCovered heap rest visited equations := by
  intro pair hPair
  exact (covered pair hPair).consume headRelated

/-- Once the agenda head has become related, every pending reference to that
head can be discharged and the head removed from the agenda. -/
theorem VisitedCovered.consume {σ : LPSignature} {heap : Heap σ}
    {head : Addr × Addr} {rest visited : List (Addr × Addr)}
    (covered : VisitedCovered heap (head :: rest) visited)
    (headRelated : VisitedRelated heap visited head.1 head.2) :
    VisitedCovered heap rest visited := by
  intro pair hPair
  obtain ⟨symbol, leftArgs, rightArgs, hLeft, hRight, hSizes,
    hChildren⟩ := covered pair hPair
  refine ⟨symbol, leftArgs, rightArgs, hLeft, hRight, hSizes, ?_⟩
  intro k hkLeft hkRight
  rcases hChildren k hkLeft hkRight with hRelated | hPending
  · exact .inl hRelated
  · rcases hPending with hForward | hReverse
    · rcases List.mem_cons.mp hForward with hHead | hRest
      · have hEq : (leftArgs[k], rightArgs[k]) = head := hHead
        cases hEq
        exact .inl headRelated
      · exact .inr (.inl hRest)
    · rcases List.mem_cons.mp hReverse with hHead | hRest
      · have hEq : (rightArgs[k], leftArgs[k]) = head := hHead
        cases hEq
        exact .inl headRelated.symm
      · exact .inr (.inr hRest)

/-- Expanding one matching application pair transfers its child equations to
the front of the agenda and records the canonical root pair. -/
theorem VisitedCovered.expand {σ : LPSignature} {heap : Heap σ}
    {left right leftRoot rightRoot : Addr}
    {leftFuel rightFuel : Nat} {rest visited : List (Addr × Addr)}
    {symbol : σ.functionSymbols} {leftArgs rightArgs : Array Addr}
    (covered : VisitedCovered heap ((left, right) :: rest) visited)
    (hLeftRoot : Heap.derefLoop heap leftFuel left = .ok (.root leftRoot))
    (hRightRoot : Heap.derefLoop heap rightFuel right = .ok (.root rightRoot))
    (hLeftCell : heap[leftRoot]? = some (Cell.app symbol leftArgs))
    (hRightCell : heap[rightRoot]? = some (Cell.app symbol rightArgs))
    (hSizes : leftArgs.size = rightArgs.size) :
    VisitedCovered heap
      (leftArgs.toList.zip rightArgs.toList ++ rest)
      (orderedPair leftRoot rightRoot :: visited) := by
  have hParent : VisitedRelated heap
      (orderedPair leftRoot rightRoot :: visited) left right :=
    .inr ⟨leftFuel, rightFuel, leftRoot, rightRoot,
      hLeftRoot, hRightRoot, List.mem_cons_self⟩
  have liftRelated : ∀ {a b}, VisitedRelated heap visited a b →
      VisitedRelated heap (orderedPair leftRoot rightRoot :: visited) a b :=
    fun h => h.mono_visited (fun pair hp =>
      List.mem_cons_of_mem (orderedPair leftRoot rightRoot) hp)
  intro pair hPair
  rcases List.mem_cons.mp hPair with hNew | hOld
  · subst pair
    by_cases hOrder : leftRoot ≤ rightRoot
    · refine ⟨symbol, leftArgs, rightArgs, ?_, ?_, hSizes, ?_⟩
      · simpa [orderedPair, hOrder] using hLeftCell
      · simpa [orderedPair, hOrder] using hRightCell
      · intro k hkLeft hkRight
        have hkZip : k < (leftArgs.toList.zip rightArgs.toList).length := by
          simp only [List.length_zip, Array.length_toList]
          omega
        have hMem := List.getElem_mem hkZip
        rw [List.getElem_zip] at hMem
        exact .inr (.inl (List.mem_append.mpr (.inl (by simpa using hMem))))
    · refine ⟨symbol, rightArgs, leftArgs, ?_, ?_, hSizes.symm, ?_⟩
      · simpa [orderedPair, hOrder] using hRightCell
      · simpa [orderedPair, hOrder] using hLeftCell
      · intro k hkRight hkLeft
        have hkZip : k < (leftArgs.toList.zip rightArgs.toList).length := by
          simp only [List.length_zip, Array.length_toList]
          omega
        have hMem := List.getElem_mem hkZip
        rw [List.getElem_zip] at hMem
        exact .inr (.inr (List.mem_append.mpr (.inl (by simpa using hMem))))
  · obtain ⟨oldSymbol, oldLeftArgs, oldRightArgs,
      hOldLeft, hOldRight, hOldSizes, hOldChildren⟩ :=
      covered pair hOld
    refine ⟨oldSymbol, oldLeftArgs, oldRightArgs,
      hOldLeft, hOldRight, hOldSizes, ?_⟩
    intro k hkLeft hkRight
    rcases hOldChildren k hkLeft hkRight with hRelated | hPending
    · exact .inl (liftRelated hRelated)
    · rcases hPending with hForward | hReverse
      · rcases List.mem_cons.mp hForward with hHead | hRest
        · have hEq : (oldLeftArgs[k], oldRightArgs[k]) = (left, right) :=
            hHead
          cases hEq
          exact .inl hParent
        · exact .inr (.inl (List.mem_append.mpr (.inr hRest)))
      · rcases List.mem_cons.mp hReverse with hHead | hRest
        · have hEq : (oldRightArgs[k], oldLeftArgs[k]) = (left, right) :=
            hHead
          cases hEq
          exact .inl hParent.symm
        · exact .inr (.inr (List.mem_append.mpr (.inr hRest)))

theorem PendingRelated.expand {σ : LPSignature} {heap : Heap σ}
    {left right leftRoot rightRoot : Addr}
    {leftFuel rightFuel : Nat} {rest visited : List (Addr × Addr)}
    {leftArgs rightArgs : Array Addr} {a b : Addr}
    (hLeftRoot : Heap.derefLoop heap leftFuel left = .ok (.root leftRoot))
    (hRightRoot : Heap.derefLoop heap rightFuel right = .ok (.root rightRoot))
    (h : PendingRelated heap ((left, right) :: rest) visited a b) :
    PendingRelated heap (leftArgs.toList.zip rightArgs.toList ++ rest)
      (orderedPair leftRoot rightRoot :: visited) a b := by
  have hParent : VisitedRelated heap
      (orderedPair leftRoot rightRoot :: visited) left right :=
    .inr ⟨leftFuel, rightFuel, leftRoot, rightRoot,
      hLeftRoot, hRightRoot, List.mem_cons_self⟩
  rcases h with hRelated | hPending
  · exact .inl (hRelated.mono_visited (fun pair hp =>
      List.mem_cons_of_mem (orderedPair leftRoot rightRoot) hp))
  · rcases hPending with hForward | hReverse
    · rcases List.mem_cons.mp hForward with hHead | hRest
      · have hEq : (a, b) = (left, right) := hHead
        cases hEq
        exact .inl hParent
      · exact .inr (.inl (List.mem_append.mpr (.inr hRest)))
    · rcases List.mem_cons.mp hReverse with hHead | hRest
      · have hEq : (b, a) = (left, right) := hHead
        cases hEq
        exact .inl hParent.symm
      · exact .inr (.inr (List.mem_append.mpr (.inr hRest)))

theorem EquationsCovered.expand {σ : LPSignature} {heap : Heap σ}
    {left right leftRoot rightRoot : Addr}
    {leftFuel rightFuel : Nat} {rest visited equations : List (Addr × Addr)}
    {leftArgs rightArgs : Array Addr}
    (covered : EquationsCovered heap ((left, right) :: rest) visited equations)
    (hLeftRoot : Heap.derefLoop heap leftFuel left = .ok (.root leftRoot))
    (hRightRoot : Heap.derefLoop heap rightFuel right = .ok (.root rightRoot)) :
    EquationsCovered heap (leftArgs.toList.zip rightArgs.toList ++ rest)
      (orderedPair leftRoot rightRoot :: visited) equations := by
  intro pair hPair
  exact (covered pair hPair).expand hLeftRoot hRightRoot

/-- Membership in a covered visited set pins both actual (pre-ordering) roots
to matching application cells. -/
theorem VisitedCovered.root_apps {σ : LPSignature} {heap : Heap σ}
    {agenda visited : List (Addr × Addr)}
    (covered : VisitedCovered heap agenda visited)
    {leftRoot rightRoot : Addr}
    (hMem : orderedPair leftRoot rightRoot ∈ visited) :
    ∃ symbol leftArgs rightArgs,
      heap[leftRoot]? = some (Cell.app symbol leftArgs) ∧
      heap[rightRoot]? = some (Cell.app symbol rightArgs) := by
  obtain ⟨symbol, args₀, args₁, hCell₀, hCell₁, _hSizes, _hChildren⟩ :=
    covered (orderedPair leftRoot rightRoot) hMem
  by_cases hOrder : leftRoot ≤ rightRoot
  · have hPair : orderedPair leftRoot rightRoot = (leftRoot, rightRoot) := by
      simp [orderedPair, hOrder]
    rw [hPair] at hCell₀ hCell₁
    exact ⟨symbol, args₀, args₁, hCell₀, hCell₁⟩
  · have hPair : orderedPair leftRoot rightRoot = (rightRoot, leftRoot) := by
      simp [orderedPair, hOrder]
    rw [hPair] at hCell₀ hCell₁
    exact ⟨symbol, args₁, args₀, hCell₁, hCell₀⟩

/-- Discharged pairs survive one fresh binding: chains ending away from the
bound cell are framed, chains ending at it are redirected to the binding's
target, and constant roots can never be the bound (variable) cell. -/
theorem GoodPair.persist {σ : LPSignature} {heap heap' : Heap σ}
    {bound target : Addr} {identity : σ.vars}
    (hBound : heap[bound]? = some (Cell.var identity none))
    (hFrame : ∀ other, other ≠ bound → heap'[other]? = heap[other]?)
    (hBound' : heap'[bound]? = some (Cell.var identity (some target)))
    (hTargetLeaf : ∀ fuel,
      Heap.derefLoop heap' (fuel + 1) target = .ok (.root target))
    {left right : Addr} (h : GoodPair heap left right) :
    GoodPair heap' left right := by
  rcases h with ⟨fuel, root, hL, hR⟩ | ⟨fuel, ρl, ρr, symbol, hL, hR, hCl, hCr⟩
  · by_cases hroot : root = bound
    · subst hroot
      exact .inl ⟨fuel + 1, target,
        derefLoop_redirect hBound hFrame hBound' hTargetLeaf fuel left hL,
        derefLoop_redirect hBound hFrame hBound' hTargetLeaf fuel right hR⟩
    · exact .inl ⟨fuel, root,
        derefLoop_frame hBound hFrame fuel left root hL hroot,
        derefLoop_frame hBound hFrame fuel right root hR hroot⟩
  · have hρl : ρl ≠ bound := by
      intro e; subst e; simp [hBound] at hCl
    have hρr : ρr ≠ bound := by
      intro e; subst e; simp [hBound] at hCr
    refine .inr ⟨fuel, ρl, ρr, symbol,
      derefLoop_frame hBound hFrame fuel left ρl hL hρl,
      derefLoop_frame hBound hFrame fuel right ρr hR hρr, ?_, ?_⟩
    · rw [hFrame ρl hρl]; exact hCl
    · rw [hFrame ρr hρr]; exact hCr

theorem VisitedRelated.persist_binding {σ : LPSignature}
    {heap heap' : Heap σ} {agenda visited : List (Addr × Addr)}
    (covered : VisitedCovered heap agenda visited)
    {bound target : Addr} {identity : σ.vars}
    (hBound : heap[bound]? = some (Cell.var identity none))
    (hFrame : ∀ other, other ≠ bound → heap'[other]? = heap[other]?)
    (hBound' : heap'[bound]? = some (Cell.var identity (some target)))
    (hTargetLeaf : ∀ fuel,
      Heap.derefLoop heap' (fuel + 1) target = .ok (.root target))
    {left right : Addr} (h : VisitedRelated heap visited left right) :
    VisitedRelated heap' visited left right := by
  rcases h with hGood |
      ⟨leftFuel, rightFuel, leftRoot, rightRoot, hLeft, hRight, hMem⟩
  · exact .inl (hGood.persist hBound hFrame hBound' hTargetLeaf)
  · obtain ⟨symbol, leftArgs, rightArgs, hLeftApp, hRightApp⟩ :=
      covered.root_apps hMem
    have hLeftNe : leftRoot ≠ bound := by
      intro hEq
      subst leftRoot
      rw [hBound] at hLeftApp
      cases hLeftApp
    have hRightNe : rightRoot ≠ bound := by
      intro hEq
      subst rightRoot
      rw [hBound] at hRightApp
      cases hRightApp
    exact .inr ⟨leftFuel, rightFuel, leftRoot, rightRoot,
      derefLoop_frame hBound hFrame leftFuel left leftRoot hLeft hLeftNe,
      derefLoop_frame hBound hFrame rightFuel right rightRoot hRight hRightNe,
      hMem⟩

theorem PendingRelated.persist_binding {σ : LPSignature}
    {heap heap' : Heap σ} {agenda visited : List (Addr × Addr)}
    (covered : VisitedCovered heap agenda visited)
    {bound target : Addr} {identity : σ.vars}
    (hBound : heap[bound]? = some (Cell.var identity none))
    (hFrame : ∀ other, other ≠ bound → heap'[other]? = heap[other]?)
    (hBound' : heap'[bound]? = some (Cell.var identity (some target)))
    (hTargetLeaf : ∀ fuel,
      Heap.derefLoop heap' (fuel + 1) target = .ok (.root target))
    {left right : Addr}
    (h : PendingRelated heap agenda visited left right) :
    PendingRelated heap' agenda visited left right := by
  rcases h with hRelated | hPending
  · exact .inl (hRelated.persist_binding covered hBound hFrame hBound'
      hTargetLeaf)
  · exact .inr hPending

theorem EquationsCovered.persist_binding {σ : LPSignature}
    {heap heap' : Heap σ} {agenda visited equations : List (Addr × Addr)}
    (coveredVisited : VisitedCovered heap agenda visited)
    (coveredEquations : EquationsCovered heap agenda visited equations)
    {bound target : Addr} {identity : σ.vars}
    (hBound : heap[bound]? = some (Cell.var identity none))
    (hFrame : ∀ other, other ≠ bound → heap'[other]? = heap[other]?)
    (hBound' : heap'[bound]? = some (Cell.var identity (some target)))
    (hTargetLeaf : ∀ fuel,
      Heap.derefLoop heap' (fuel + 1) target = .ok (.root target)) :
    EquationsCovered heap' agenda visited equations := by
  intro pair hPair
  exact (coveredEquations pair hPair).persist_binding coveredVisited hBound
    hFrame hBound' hTargetLeaf

theorem VisitedCovered.persist_binding {σ : LPSignature}
    {heap heap' : Heap σ} {agenda visited : List (Addr × Addr)}
    (covered : VisitedCovered heap agenda visited)
    {bound target : Addr} {identity : σ.vars}
    (hBound : heap[bound]? = some (Cell.var identity none))
    (hFrame : ∀ other, other ≠ bound → heap'[other]? = heap[other]?)
    (hBound' : heap'[bound]? = some (Cell.var identity (some target)))
    (hTargetLeaf : ∀ fuel,
      Heap.derefLoop heap' (fuel + 1) target = .ok (.root target)) :
    VisitedCovered heap' agenda visited := by
  intro pair hPair
  obtain ⟨symbol, leftArgs, rightArgs, hLeft, hRight, hSizes,
    hChildren⟩ := covered pair hPair
  have hLeftNe : pair.1 ≠ bound := by
    intro hEq
    subst hEq
    rw [hBound] at hLeft
    cases hLeft
  have hRightNe : pair.2 ≠ bound := by
    intro hEq
    subst hEq
    rw [hBound] at hRight
    cases hRight
  refine ⟨symbol, leftArgs, rightArgs,
    (hFrame pair.1 hLeftNe).trans hLeft,
    (hFrame pair.2 hRightNe).trans hRight, hSizes, ?_⟩
  intro k hkLeft hkRight
  rcases hChildren k hkLeft hkRight with hRelated | hPending
  · exact .inl (hRelated.persist_binding covered hBound hFrame hBound'
      hTargetLeaf)
  · exact .inr hPending

/-- Establishment at a fresh binding: the side whose chain ended at the bound
cell redirects to the target; the other side's chain already ended at the
target. -/
theorem GoodPair.of_bind {σ : LPSignature} {heap heap' : Heap σ}
    {bound target : Addr} {identity : σ.vars}
    (hBound : heap[bound]? = some (Cell.var identity none))
    (hFrame : ∀ other, other ≠ bound → heap'[other]? = heap[other]?)
    (hBound' : heap'[bound]? = some (Cell.var identity (some target)))
    (hTargetLeaf : ∀ fuel,
      Heap.derefLoop heap' (fuel + 1) target = .ok (.root target))
    (hTargetNe : target ≠ bound)
    {left right : Addr} {fuel : Nat}
    (hL : Heap.derefLoop heap fuel left = .ok (.root bound))
    (hR : Heap.derefLoop heap fuel right = .ok (.root target)) :
    GoodPair heap' left right :=
  .inl ⟨fuel + 1, target,
    derefLoop_redirect hBound hFrame hBound' hTargetLeaf fuel left hL,
    derefLoop_mono heap' fuel right target
      (derefLoop_frame hBound hFrame fuel right target hR hTargetNe)⟩

theorem VisitedCovered.bind_consume {σ : LPSignature}
    {heap heap' : Heap σ} {left right : Addr}
    {rest visited : List (Addr × Addr)}
    (covered : VisitedCovered heap ((left, right) :: rest) visited)
    {bound target : Addr} {identity : σ.vars}
    (hBound : heap[bound]? = some (Cell.var identity none))
    (hFrame : ∀ other, other ≠ bound → heap'[other]? = heap[other]?)
    (hBound' : heap'[bound]? = some (Cell.var identity (some target)))
    (hTargetLeaf : ∀ fuel,
      Heap.derefLoop heap' (fuel + 1) target = .ok (.root target))
    (hTargetNe : target ≠ bound)
    {fuel : Nat}
    (hLeft : Heap.derefLoop heap fuel left = .ok (.root bound))
    (hRight : Heap.derefLoop heap fuel right = .ok (.root target)) :
    VisitedCovered heap' rest visited := by
  have persisted := covered.persist_binding hBound hFrame hBound' hTargetLeaf
  have headRelated : VisitedRelated heap' visited left right :=
    .inl (GoodPair.of_bind hBound hFrame hBound' hTargetLeaf hTargetNe
      hLeft hRight)
  exact persisted.consume headRelated

theorem EquationsCovered.bind_consume {σ : LPSignature}
    {heap heap' : Heap σ} {left right : Addr}
    {rest visited equations : List (Addr × Addr)}
    (coveredVisited : VisitedCovered heap ((left, right) :: rest) visited)
    (coveredEquations :
      EquationsCovered heap ((left, right) :: rest) visited equations)
    {bound target : Addr} {identity : σ.vars}
    (hBound : heap[bound]? = some (Cell.var identity none))
    (hFrame : ∀ other, other ≠ bound → heap'[other]? = heap[other]?)
    (hBound' : heap'[bound]? = some (Cell.var identity (some target)))
    (hTargetLeaf : ∀ fuel,
      Heap.derefLoop heap' (fuel + 1) target = .ok (.root target))
    (hTargetNe : target ≠ bound)
    {fuel : Nat}
    (hLeft : Heap.derefLoop heap fuel left = .ok (.root bound))
    (hRight : Heap.derefLoop heap fuel right = .ok (.root target)) :
    EquationsCovered heap' rest visited equations := by
  have persisted := coveredEquations.persist_binding coveredVisited hBound
    hFrame hBound' hTargetLeaf
  have headRelated : VisitedRelated heap' visited left right :=
    .inl (GoodPair.of_bind hBound hFrame hBound' hTargetLeaf hTargetNe
      hLeft hRight)
  exact persisted.consume headRelated

/-! ## Run-level helpers -/

theorem runSteps_terminal {σ : LPSignature} [DecidableEq σ.constants]
    [DecidableEq σ.functionSymbols] (fuel : Nat) (result : Terminal σ) :
    runSteps fuel (.terminal result) = .terminal result := by
  cases fuel with
  | zero => rfl
  | succ fuel => simp [runSteps, step]

theorem runSteps_succ_none {σ : LPSignature} [DecidableEq σ.constants]
    [DecidableEq σ.functionSymbols] {machine : Machine σ} {fuel : Nat}
    (h : step machine = none) :
    runSteps (fuel + 1) machine = machine := by
  simp [runSteps, h]

theorem runSteps_succ_some {σ : LPSignature} [DecidableEq σ.constants]
    [DecidableEq σ.functionSymbols] {machine next : Machine σ} {fuel : Nat}
    (h : step machine = some next) :
    runSteps (fuel + 1) machine = runSteps fuel next := by
  simp [runSteps, h]

/-- Finishing a rollback never yields `.success`, at any remaining fuel. -/
theorem rollbackTerminal_no_success {σ : LPSignature} [DecidableEq σ.constants]
    [DecidableEq σ.functionSymbols] (fuel : Nat) (reason : RollbackReason)
    (memory m : Memory σ) :
    runSteps fuel (rollbackTerminal reason memory) ≠
      .terminal (.success m) := by
  cases reason <;> simp [rollbackTerminal, runSteps_terminal]

/-- A machine in rollback phase can never reach `.success`: every rollback
step either stays in rollback or terminates with failure or a runtime
error. -/
theorem rollback_no_success {σ : LPSignature} [DecidableEq σ.constants]
    [DecidableEq σ.functionSymbols] :
    ∀ (fuel : Nat) (c : Configuration σ) (reason : RollbackReason)
      (m : Memory σ),
      c.phase = .rollback reason →
      runSteps fuel (.running c) ≠ .terminal (.success m) := by
  intro fuel
  induction fuel with
  | zero =>
      intro c reason m _ hrun
      rw [runSteps_zero] at hrun
      simp at hrun
  | succ fuel ih =>
      intro c reason m hphase hrun
      cases hstep : step (Machine.running c) with
      | none =>
          rw [runSteps_succ_none hstep] at hrun
          simp at hrun
      | some next =>
          rw [runSteps_succ_some hstep] at hrun
          simp only [step, hphase] at hstep
          split at hstep
          · cases hstep
            exact rollbackTerminal_no_success fuel reason c.memory m hrun
          · split at hstep
            · cases hundo : c.memory.undoLast with
              | ok memory' =>
                  simp only [hundo] at hstep
                  cases hstep
                  exact ih { c with memory := memory', phase := .rollback reason } reason m rfl hrun
              | error e =>
                  simp only [hundo] at hstep
                  cases hstep
                  rw [runSteps_terminal] at hrun
                  simp at hrun
            · cases hstep
              rw [runSteps_terminal] at hrun
              simp at hrun

/-- The cell at a dereference root is never a link. -/
theorem deref_root_cell {σ : LPSignature} (heap : Heap σ) :
    ∀ (fuel : Nat) (address root : Addr),
      Heap.derefLoop heap fuel address = .ok (.root root) →
      ∀ (identity : σ.vars) (target : Addr),
        heap[root]? ≠ some (Cell.var identity (some target)) := by
  intro fuel
  induction fuel with
  | zero => intro address root h; simp [Heap.derefLoop] at h
  | succ fuel ih =>
      intro address root h identity target hcell
      cases hc : heap[address]? with
      | none => simp [Heap.derefLoop, hc] at h
      | some cell =>
          cases cell with
          | var identity₂ link =>
              cases link with
              | some target₂ =>
                  simp only [Heap.derefLoop, hc] at h
                  exact ih target₂ root h identity target hcell
              | none =>
                  simp only [Heap.derefLoop, hc] at h
                  obtain rfl : address = root := by simpa using h
                  rw [hc] at hcell
                  simp at hcell
          | const symbol =>
              simp only [Heap.derefLoop, hc] at h
              obtain rfl : address = root := by simpa using h
              rw [hc] at hcell
              simp at hcell
          | app symbol args =>
              simp only [Heap.derefLoop, hc] at h
              obtain rfl : address = root := by simpa using h
              rw [hc] at hcell
              simp at hcell

/-- Function-freeness survives overwriting a cell with a variable cell. -/
theorem FunctionFree.set_var {σ : LPSignature} {heap : Heap σ}
    (ff : FunctionFree heap) {address : Addr} {identity : σ.vars}
    {link : Option Addr} (hlt : address < heap.size) :
    FunctionFree (heap.set address (Cell.var identity link) hlt) := by
  intro other symbol args h
  by_cases he : other = address
  · subst he
    rw [heap_set_get_self heap _ hlt] at h
    simp at h
  · rw [heap_set_get_ne heap _ hlt he] at h
    exact ff other symbol args h

/-! ## Stage 1: exact choice-point restoration

`WritesN.undoN_exact` already reverses pure write sequences.  The query
machine additionally *allocates* between checkpoints; `Extends` certifies an
arbitrary interleaving of successful writes and allocations, and
`Extends.restore_exact` proves `Memory.restore` recovers the checkpointed
memory exactly — the backtracking law every refinement case stands on. -/

/-- History certificate: `after` arises from `before` by successful trailed
writes and allocations, in any interleaving. -/
inductive Extends {σ : LPSignature} : Memory σ → Memory σ → Prop
  | refl (memory : Memory σ) : Extends memory memory
  | write {before middle after : Memory σ} {address : Addr} {cell : Cell σ}
      (history : Extends before middle)
      (step : middle.write address cell = .ok after) :
      Extends before after
  | alloc {before middle after : Memory σ} {address : Addr} {cell : Cell σ}
      (history : Extends before middle)
      (step : middle.allocate cell = .ok (address, after)) :
      Extends before after

/-- Invert a successful `Memory.write` completely. -/
theorem write_ok_inv {σ : LPSignature} {memory memory' : Memory σ}
    {address : Addr} {cell : Cell σ}
    (h : memory.write address cell = .ok memory') :
    ∃ hlt : address < memory.heap.size,
      memory' = {
        heap := memory.heap.set address cell hlt
        trail := memory.trail.push { address, previous := memory.heap[address] }
      } := by
  unfold Memory.write at h
  split at h
  · split at h
    · split at h
      · exact ⟨‹_›, by cases h; rfl⟩
      · rcases hfind :
            (Cell.references cell).find?
              (fun target => decide (memory.heap.size ≤ target)) with _ | t <;>
          rw [hfind] at h <;> cases h
    · cases h
  · cases h

/-- Invert a successful `Memory.allocate` completely. -/
theorem allocate_ok_inv {σ : LPSignature} {memory memory' : Memory σ}
    {address : Addr} {cell : Cell σ}
    (h : memory.allocate cell = .ok (address, memory')) :
    address = memory.heap.size ∧
      memory' = { memory with heap := memory.heap.push cell } := by
  unfold Memory.allocate at h
  split at h
  · split at h
    · refine ⟨?_, ?_⟩ <;> cases h <;> rfl
    · rcases hfind :
          (Cell.references cell).find?
            (fun target => decide (memory.heap.size ≤ target)) with _ | t <;>
        rw [hfind] at h <;> cases h
  · cases h

theorem Extends.heap_le {σ : LPSignature} {before after : Memory σ}
    (h : Extends before after) : before.heap.size ≤ after.heap.size := by
  induction h with
  | refl => exact Nat.le_refl _
  | write _ step ih =>
      obtain ⟨hlt, rfl⟩ := write_ok_inv step
      simpa using ih
  | alloc _ step ih =>
      obtain ⟨_, rfl⟩ := allocate_ok_inv step
      simp only [Array.size_push]
      omega

theorem Extends.trail_le {σ : LPSignature} {before after : Memory σ}
    (h : Extends before after) : before.trail.size ≤ after.trail.size := by
  induction h with
  | refl => exact Nat.le_refl _
  | write _ step ih =>
      obtain ⟨hlt, rfl⟩ := write_ok_inv step
      simp only [Array.size_push]
      omega
  | alloc _ step ih =>
      obtain ⟨_, rfl⟩ := allocate_ok_inv step
      simpa using ih

/-- `Memory.unwindLoop` commutes with pushing one fresh (untrailed) heap cell. -/
theorem unwindLoop_push {σ : LPSignature} :
    ∀ (steps : Nat) (memory unwound : Memory σ) (cell : Cell σ),
      Memory.unwindLoop steps memory = .ok unwound →
      Memory.unwindLoop steps
          { heap := memory.heap.push cell, trail := memory.trail } =
        .ok { heap := unwound.heap.push cell, trail := unwound.trail } := by
  intro steps
  induction steps with
  | zero =>
      intro memory unwound cell h
      cases h
      rfl
  | succ steps ih =>
      intro memory unwound cell h
      cases hback : memory.trail.back? with
      | none => simp [Memory.unwindLoop, hback] at h
      | some entry =>
          by_cases hlt : entry.address < memory.heap.size
          · simp only [Memory.unwindLoop, hback, dite_eq_left hlt] at h
            simp only [Memory.unwindLoop, hback]
            have hlt' : entry.address < (memory.heap.push cell).size := by
              simp only [Array.size_push]
              exact Nat.lt_succ_of_lt hlt
            rw [dite_eq_left hlt']
            have hcomm :
                (memory.heap.push cell).set entry.address entry.previous hlt' =
                  (memory.heap.set entry.address entry.previous hlt).push
                    cell := by
              apply Array.ext
              · simp
              · intro i hi₁ hi₂
                by_cases hie : i = entry.address
                · subst hie
                  simp [Array.getElem_push, hlt]
                · simp [Array.getElem_push, Array.getElem_set, Ne.symm hie]
            rw [hcomm]
            exact ih _ _ cell h
          · simp [Memory.unwindLoop, hback, dite_eq_right hlt] at h

/-- Unwinding back to a checkpointed trail size succeeds along any `Extends`
history, restores the checkpointed trail, preserves heap size, and restores
every checkpointed cell. -/
theorem Extends.unwind_exact {σ : LPSignature} {before after : Memory σ}
    (h : Extends before after) :
    ∃ unwound : Memory σ,
      after.unwindTrail before.trail.size = .ok unwound ∧
      unwound.trail = before.trail ∧
      unwound.heap.size = after.heap.size ∧
      ∀ address, address < before.heap.size →
        unwound.heap[address]? = before.heap[address]? := by
  induction h with
  | refl =>
      refine ⟨before, ?_, rfl, rfl, fun _ _ => rfl⟩
      unfold Memory.unwindTrail
      rw [dite_eq_left (Nat.le_refl _)]
      simp [Memory.unwindLoop]
  | write history step ih =>
      rename_i middle after address cell
      obtain ⟨unwound, hunwind, htrail, hsize, hcells⟩ := ih
      obtain ⟨hlt, rfl⟩ := write_ok_inv step
      refine ⟨unwound, ?_, htrail, by simpa using hsize, hcells⟩
      have hle := history.trail_le
      unfold Memory.unwindTrail at hunwind ⊢
      rw [dite_eq_left hle] at hunwind
      rw [dite_eq_left (by simp only [Array.size_push]; omega)]
      have hcount :
          (middle.trail.push
              { address := address,
                previous := middle.heap[address] }).size -
            before.trail.size =
          (middle.trail.size - before.trail.size) + 1 := by
        simp only [Array.size_push]
        omega
      rw [hcount]
      simp only [Memory.unwindLoop, Array.back?_push]
      rw [dite_eq_left (show address < (middle.heap.set address cell hlt).size by
        simpa using hlt)]
      have hundo :
          (middle.heap.set address cell hlt).set address middle.heap[address]
              (by simpa using hlt) = middle.heap := by
        apply Array.ext
        · simp
        · intro i hi₁ hi₂
          by_cases hie : i = address
          · subst hie
            simp
          · simp
      simp only [hundo, Array.pop_push]
      exact hunwind
  | alloc history step ih =>
      rename_i middle after address cell
      obtain ⟨unwound, hunwind, htrail, hsize, hcells⟩ := ih
      obtain ⟨rfl, rfl⟩ := allocate_ok_inv step
      have hle := history.trail_le
      unfold Memory.unwindTrail at hunwind ⊢
      rw [dite_eq_left hle] at hunwind
      refine ⟨{ heap := unwound.heap.push cell, trail := unwound.trail },
        ?_, htrail, ?_, ?_⟩
      · rw [dite_eq_left (show before.trail.size ≤
            ({ middle with heap := middle.heap.push cell } :
              Memory σ).trail.size from hle)]
        exact unwindLoop_push _ middle unwound cell hunwind
      · simp only [Array.size_push]
        omega
      · intro a ha
        have hau : a < unwound.heap.size := by
          have := history.heap_le
          omega
        have hne : a ≠ unwound.heap.size := by omega
        simp only [Array.getElem?_push, hne, ite_false]
        exact hcells a ha

/-- **Exact restoration**: along any write/allocate history, `restore`
recovers the checkpointed memory exactly, provided the checkpointed heap
passes the runtime's well-formedness gates. -/
theorem Extends.restore_exact {σ : LPSignature} {before after : Memory σ}
    (h : Extends before after)
    (hWF : before.heap.checkWellFormed = true)
    (hWS : before.heap.checkWellShaped = true) :
    after.restore before.checkpoint = .ok before := by
  obtain ⟨unwound, hunwind, htrail, hsize, hcells⟩ := h.unwind_exact
  have hheap : unwound.heap.extract 0 before.heap.size = before.heap := by
    apply Array.ext
    · simp only [Array.size_extract]
      have := h.heap_le
      omega
    · intro i hi₁ hi₂
      have hib : i < before.heap.size := hi₂
      have hiu : i < unwound.heap.size := by
        have := h.heap_le
        omega
      rw [Array.getElem_extract]
      have hcell := hcells i hib
      rw [Array.getElem?_eq_getElem (by simpa using hiu),
        Array.getElem?_eq_getElem hib] at hcell
      simpa using hcell
  simp only [Memory.restore, Memory.checkpoint, h.heap_le, hunwind,
    hheap, htrail, hWF, hWS, ite_true]

/-- A cell lookup pins the address in bounds. -/
theorem lt_of_getElem?_some {σ : LPSignature} {heap : Heap σ} {a : Addr}
    {cell : Cell σ} (h : heap[a]? = some cell) : a < heap.size := by
  cases Nat.lt_or_ge a heap.size with
  | inl hlt => exact hlt
  | inr hge => rw [Array.getElem?_eq_none hge] at h; cases h

theorem getElem?_push_lt {σ : LPSignature} (heap : Heap σ) (cell : Cell σ)
    {a : Addr} (ha : a < heap.size) :
    (heap.push cell)[a]? = heap[a]? := by
  have hne : a ≠ heap.size := Nat.ne_of_lt ha
  simp [Array.getElem?_push, hne]

/-- Two live cells never carry one variable identity.  Materialization
gives this for freshly copied structure; the machine's bindings preserve
it.  It makes `heapSubst` well-defined on identities. -/
def IdentityInjective {σ : LPSignature} (heap : Heap σ) : Prop :=
  ∀ (a b : Addr) (identity : σ.vars) (la lb : Option Addr),
    heap[a]? = some (Cell.var identity la) →
    heap[b]? = some (Cell.var identity lb) → a = b

/-- A cell of a pushed heap is an old cell or the pushed cell at the top. -/
theorem getElem?_push_cases {σ : LPSignature} {heap : Heap σ}
    {cell target : Cell σ} {a : Addr}
    (h : (heap.push cell)[a]? = some target) :
    (a < heap.size ∧ heap[a]? = some target) ∨
      (a = heap.size ∧ target = cell) := by
  have hsz : a < heap.size + 1 := by
    have := lt_of_getElem?_some h
    simpa using this
  rcases Nat.lt_or_ge a heap.size with hlt | hge
  · rw [getElem?_push_lt heap cell hlt] at h
    exact .inl ⟨hlt, h⟩
  · have heq : a = heap.size := Nat.le_antisymm (Nat.le_of_lt_succ hsz) hge
    subst heq
    have htop : (heap.push cell)[heap.size]? = some cell := by simp
    rw [htop] at h
    cases h
    exact .inr ⟨rfl, rfl⟩

/-- Every bound variable links strictly downward or to a constant cell. -/
def DescendingOrConst {σ : LPSignature} (heap : Heap σ) : Prop :=
  ∀ (address : Addr) (identity : σ.vars) (target : Addr),
    heap[address]? = some (Cell.var identity (some target)) →
    target < address ∨ ∃ symbol, heap[target]? = some (Cell.const symbol)

/-- The readback-wellfoundedness bundle threaded through machine runs. -/
def OrderedFF {σ : LPSignature} (heap : Heap σ) : Prop :=
  DescendingOrConst heap ∧ FunctionFree heap

/-- `heap₁` extends `heap₀` by bindings and fresh cells only: every old cell
is preserved verbatim, or was an unbound variable and acquired a link with
the *same identity*. -/
def BindingExtension {σ : LPSignature} (heap₀ heap₁ : Heap σ) : Prop :=
  heap₀.size ≤ heap₁.size ∧
  ∀ (a : Addr) (cell : Cell σ), heap₀[a]? = some cell →
    heap₁[a]? = some cell ∨
    ∃ identity target, cell = Cell.var identity none ∧
      heap₁[a]? = some (Cell.var identity (some target))

theorem Extends.trans {σ : LPSignature} {m₀ m₁ m₂ : Memory σ}
    (a : Extends m₀ m₁) (b : Extends m₁ m₂) : Extends m₀ m₂ := by
  induction b with
  | refl => exact a
  | write history step ih => exact .write ih step
  | alloc history step ih => exact .alloc ih step

end RuntimeUnificationSoundness
end Mettapedia.Logic.LP
