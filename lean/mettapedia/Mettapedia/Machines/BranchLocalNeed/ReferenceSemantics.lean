module

public import Mettapedia.Machines.TraceObservationBoundary
public import Mettapedia.Machines.ResourceOwnership
public import Mathlib.Data.List.Basic
public import Mathlib.Data.Finset.Union
public import Mathlib.Tactic

/-!
# Branch-local call-by-need reference semantics

This module defines a parameterized call-by-need abstract machine with
call-time choice, branch-local persistent heaps, deliberate resampling, and
causal receipt DAGs. Call-time choice, branch-local heaps, and resampling are
assumptions of this presentation, not necessities for every evaluation
strategy. Its original application was a MeTTa candidate; no MeTTa syntax or
rules are imported by the construction.

The core semantic mechanisms are explicit rather than delegated to a
host-language oracle:

* stable Need-cell identity, including allocation lineage and generation;
* persistent branch-local heaps with immutable origins and finite update spines;
* call-time choice as branching while a cell is being evaluated;
* cached values and stable faults versus uncached retryable faults;
* deliberate resampling into a fresh cell;
* exact list multiplicity of rule alternatives;
* effect and observation events in a causal receipt DAG; and
* an explicit additive machine-work account.

The language-facing `Spec` supplies rule alternatives and deterministic local
actions. It does not choose worlds, allocate cells, cache outcomes, classify
machine faults, or construct receipts. Consequently a language instance cannot
accidentally implement run-time choice while claiming call-time choice, nor can
it hide multiplicity in a set-valued oracle.

`Heap.current` is an abstract finite-map observation and `Heap.spine` is its
explicit persistent update history. A native implementation may refine the
current map to a hash table, trie, or compact arena index; the reference
machine therefore counts one semantic lookup rather than assuming that a
particular linked representation is constant-time.

The receipt projection reuses the shared chronological causal checker. Actual
reference instructions preserve fresh identities and existing predecessors,
including forks, retries, allocation, and resampling. These are recorded
predecessors; the projection does not assert minimal data dependence.

## References

* J. Launchbury, "A Natural Semantics for Lazy Evaluation", POPL 1993,
  pp. 144–154 (call-by-need heap semantics and blackhole update-in-place).
* P. Sestoft, "Deriving a Lazy Abstract Machine", *J. Funct. Program.*
  7(3):231–264, 1997 (small-step heap and update-frame stack machine).
* Z. M. Ariola and M. Felleisen, "The Call-by-Need Lambda Calculus",
  *J. Funct. Program.* 7(3):265–301, 1997 (syntactic foundations of sharing).
* H. Hussmann, "Nondeterministic Algebraic Specifications and Nonconfluent
  Term Rewriting", *J. Logic Program.* 12(3):237–255, 1992; and
  J. C. González-Moreno, M. T. Hortalá-González, F. J. López-Fraguas, and
  M. Rodríguez-Artalejo, "An Approach to Declarative Programming Based on a
  Rewriting Logic", *J. Logic Program.* 40(1):47–87, 1999 (call-time choice).
* S. Fischer, O. Kiselyov, and C.-c. Shan, "Purely Functional Lazy
  Nondeterministic Programming", *J. Funct. Program.* 21(4–5):413–465, 2011
  (branch-local sharing across nondeterministic worlds).
* L. Lamport, "Time, Clocks, and the Ordering of Events in a Distributed
  System", *Commun. ACM* 21(7):558–565, 1978 (monotone causal event histories).
-/


@[expose] public section

namespace Mettapedia.Machines.BranchLocalNeed.NeedReference

abbrev WorldPath := List Nat
abbrev LineageId := Nat
abbrev EvaluatorId := Nat

/-- Cells allocated before a branch retain their identity in all descendants.
Cells allocated after a branch include that branch in `birth`, so sibling
allocations cannot be confused.  `generation` distinguishes deliberate
resampling from ordinary sharing. -/
structure CellId where
  lineage : LineageId
  birth : WorldPath
  slot : Nat
  generation : Nat
deriving DecidableEq, Repr

/-- Event identifiers are local to a branch path.  Equal inherited events keep
their identifiers; new events in sibling branches are necessarily distinct. -/
structure ReceiptId where
  world : WorldPath
  serial : Nat
deriving DecidableEq, Repr

/-- Machine-owned retry causes.  Domain-specific retryable failures occupy
only the `domain` constructor; blackholes and scope failures cannot be hidden
inside a language instance. -/
inductive RetryReason (RetryableFault : Type*) where
  | domain (fault : RetryableFault)
  | blackhole (cell : CellId)
  | outOfScope (cell : CellId)
  | noRule (cell : CellId)
  | ownershipLost (cell : CellId) (expected actual : EvaluatorId)
  | allocationCollision (cell : CellId)
deriving DecidableEq, Repr

/-- Outcomes preserve the stable/retryable distinction.  Only values and
stable faults may enter a Need-cell cache. -/
inductive Produced (Value StableFault RetryableFault : Type*) where
  | value (value : Value)
  | stableFault (fault : StableFault)
  | retryableFault (reason : RetryReason RetryableFault)
deriving DecidableEq, Repr

/-- A cell cache mirrors the native four-state protocol. -/
inductive Cache (Value StableFault : Type*) where
  | suspended
  | evaluating (owner : EvaluatorId)
  | value (value : Value)
  | stableFault (fault : StableFault)
deriving DecidableEq, Repr

structure CellRecord (Origin Value StableFault : Type*) where
  origin : Origin
  cache : Cache Value StableFault
deriving DecidableEq, Repr

/-- The update history is semantic data rather than an implementation trace:
it records which stable cell was allocated or had its cache changed. -/
inductive HeapUpdate (Origin Value StableFault : Type*) where
  | allocate (cell : CellId) (origin : Origin)
  | cache (cell : CellId) (state : Cache Value StableFault)
deriving DecidableEq, Repr

def HeapUpdate.cell {Origin Value StableFault : Type*} :
    HeapUpdate Origin Value StableFault → CellId
  | .allocate cell _ | .cache cell _ => cell

/-- Persistent heap state.  `current` is the extensional map used by the
machine; `spine` retains the newest-first update history needed by the later
cost/refinement proof. -/
structure Heap (Origin Value StableFault : Type*) where
  current : CellId → Option (CellRecord Origin Value StableFault)
  spine : List (HeapUpdate Origin Value StableFault)

namespace Heap

variable {Origin Value StableFault : Type*}

def empty : Heap Origin Value StableFault where
  current := fun _ => none
  spine := []

def lookup (heap : Heap Origin Value StableFault) (cell : CellId) :
    Option (CellRecord Origin Value StableFault) :=
  heap.current cell

/-- Allocation is fail-closed.  It cannot shadow a live cell identifier. -/
def allocate? (heap : Heap Origin Value StableFault) (cell : CellId)
    (origin : Origin) : Option (Heap Origin Value StableFault) :=
  match heap.lookup cell with
  | some _ => none
  | none =>
      let record : CellRecord Origin Value StableFault :=
        { origin := origin, cache := .suspended }
      some
        { current := Function.update heap.current cell (some record)
          spine := .allocate cell origin :: heap.spine }

/-- Internal cache replacement takes the record obtained by the preceding
lookup.  Reusing that record is what makes origin immutability structural. -/
def setKnownCache (heap : Heap Origin Value StableFault) (cell : CellId)
    (record : CellRecord Origin Value StableFault)
    (state : Cache Value StableFault) :
    Heap Origin Value StableFault :=
  { current :=
      Function.update heap.current cell
        (some { record with cache := state })
    spine := .cache cell state :: heap.spine }

@[simp] theorem empty_lookup (cell : CellId) :
    (empty : Heap Origin Value StableFault).lookup cell = none := rfl

private theorem allocate?_eq_some
    {heap next : Heap Origin Value StableFault} {cell : CellId} {origin : Origin}
    (h : heap.allocate? cell origin = some next) :
    heap.lookup cell = none ∧
      next =
        { current := Function.update heap.current cell (some ⟨origin, .suspended⟩)
          spine := .allocate cell origin :: heap.spine } := by
  cases found : heap.lookup cell with
  | some _ => simp [allocate?, found] at h
  | none =>
      simp only [allocate?, found, Option.some.injEq] at h
      exact ⟨rfl, h.symm⟩

theorem allocate?_lookup_same
    {heap next : Heap Origin Value StableFault}
    {cell : CellId} {origin : Origin}
    (h : heap.allocate? cell origin = some next) :
    next.lookup cell = some { origin := origin, cache := Cache.suspended } := by
  obtain ⟨_, rfl⟩ := allocate?_eq_some h
  simp [lookup]

theorem allocate?_preserves_other
    {heap next : Heap Origin Value StableFault}
    {cell other : CellId} {origin : Origin}
    (hAllocate : heap.allocate? cell origin = some next)
    (hOther : other ≠ cell) :
    next.lookup other = heap.lookup other := by
  obtain ⟨_, rfl⟩ := allocate?_eq_some hAllocate
  simp [lookup, hOther]

@[simp] theorem setKnownCache_lookup_same
    (heap : Heap Origin Value StableFault) (cell : CellId)
    (record : CellRecord Origin Value StableFault)
    (state : Cache Value StableFault) :
    (heap.setKnownCache cell record state).lookup cell =
      some { record with cache := state } := by
  simp [setKnownCache, lookup]

/-- Cache updates cannot rewrite a cell origin. -/
theorem setKnownCache_preserves_origin
    (heap : Heap Origin Value StableFault) (cell : CellId)
    (record : CellRecord Origin Value StableFault)
    (state : Cache Value StableFault) :
    ((heap.setKnownCache cell record state).lookup cell).map CellRecord.origin =
      some record.origin := by
  simp

theorem setKnownCache_preserves_other
    (heap : Heap Origin Value StableFault) {cell other : CellId}
    (record : CellRecord Origin Value StableFault)
    (state : Cache Value StableFault) (hOther : other ≠ cell) :
    (heap.setKnownCache cell record state).lookup other = heap.lookup other := by
  simp [setKnownCache, lookup, hOther]

/-- Read the existing newest-first update history, retaining the original
allocation while applying the newest cache replacement. -/
def lookupSpine : List (HeapUpdate Origin Value StableFault) →
    CellId → Option (CellRecord Origin Value StableFault)
  | [], _ => none
  | .allocate allocated origin :: rest, queried =>
      if queried = allocated then some ⟨origin, .suspended⟩ else lookupSpine rest queried
  | .cache changed state :: rest, queried =>
      if queried = changed then
        (lookupSpine rest queried).map (fun record => { record with cache := state })
      else lookupSpine rest queried

/-- The extensional heap observation is justified by its finite retained
history. Arbitrary function-valued heaps need not satisfy this invariant. -/
def Recorded (heap : Heap Origin Value StableFault) : Prop :=
  ∀ cell, heap.lookup cell = lookupSpine heap.spine cell

/-- Allocation identities in the retained history. Cache updates change a
record but cannot add a cell to the allocation domain. -/
def allocatedSpine : List (HeapUpdate Origin Value StableFault) → Finset CellId
  | [] => ∅
  | .allocate cell _ :: rest => insert cell (allocatedSpine rest)
  | .cache _ _ :: rest => allocatedSpine rest

theorem lookupSpine_isSome_iff (history : List (HeapUpdate Origin Value StableFault))
    (cell : CellId) : (lookupSpine history cell).isSome ↔ cell ∈ allocatedSpine history := by
  induction history with
  | nil => simp [lookupSpine, allocatedSpine]
  | cons update rest ih =>
      cases update with
      | allocate allocated origin =>
          by_cases same : cell = allocated <;> simp [lookupSpine, allocatedSpine, same, ih]
      | cache changed state =>
          by_cases same : cell = changed <;> simp_all [lookupSpine, allocatedSpine]

/-- The finite allocation census is exact for a recorded heap. Arbitrary
function-valued heaps are not assumed to have finite support. -/
def allocated (heap : Heap Origin Value StableFault) : Finset CellId := allocatedSpine heap.spine

/-- Remove unretained current entries and their update history together.
The allocation counter belongs to the world and is not compacted here. -/
def restrict (heap : Heap Origin Value StableFault) (kept : Finset CellId) :
    Heap Origin Value StableFault :=
  let history := heap.spine.filter fun update => update.cell ∈ kept
  { current := lookupSpine history
    spine := history }

theorem lookupSpine_filter (history : List (HeapUpdate Origin Value StableFault))
    (kept : Finset CellId) (cell : CellId) :
    lookupSpine (history.filter fun update => update.cell ∈ kept) cell =
      if cell ∈ kept then lookupSpine history cell else none := by
  induction history with
  | nil => simp [lookupSpine]
  | cons update rest ih =>
      cases update with
      | allocate address _ | cache address _ =>
          by_cases retained : address ∈ kept <;> by_cases same : cell = address <;>
            simp_all [HeapUpdate.cell, lookupSpine]

/-- A retained source record is unchanged. This equation requires the input
lookup to be justified by its history, and the collector keeps no closure over
that original lookup map. -/
@[simp] theorem lookup_restrict (heap : Heap Origin Value StableFault) (kept : Finset CellId)
    (recorded : heap.Recorded) (cell : CellId) :
    (heap.restrict kept).lookup cell = if cell ∈ kept then heap.lookup cell else none := by
  change lookupSpine (heap.spine.filter fun update => update.cell ∈ kept) cell = _
  rw [lookupSpine_filter, recorded cell]

/-- The rebuilt lookup and filtered finite history agree for every input.
Faithfulness to the input lookup is established separately above. -/
theorem restrict_recorded (heap : Heap Origin Value StableFault) (kept : Finset CellId) :
    (heap.restrict kept).Recorded := fun _ => rfl

@[simp] theorem allocated_setKnownCache (heap : Heap Origin Value StableFault)
    (cell : CellId) (record : CellRecord Origin Value StableFault)
    (state : Cache Value StableFault) :
    (heap.setKnownCache cell record state).allocated = heap.allocated := rfl

theorem allocate?_allocated {heap next : Heap Origin Value StableFault}
    {cell : CellId} {origin : Origin} (success : heap.allocate? cell origin = some next) :
    next.allocated = insert cell heap.allocated := by
  obtain ⟨_, rfl⟩ := allocate?_eq_some success
  rfl

theorem allocated_iff_lookup (heap : Heap Origin Value StableFault) (recorded : heap.Recorded)
    (cell : CellId) : cell ∈ heap.allocated ↔ ∃ record, heap.lookup cell = some record := by
  rw [recorded cell, ← Option.isSome_iff_exists]
  exact (lookupSpine_isSome_iff heap.spine cell).symm

theorem allocated_restrict (heap : Heap Origin Value StableFault) (kept : Finset CellId)
    (recorded : heap.Recorded) : (heap.restrict kept).allocated = heap.allocated ∩ kept := by
  ext cell
  rw [allocated_iff_lookup _ (heap.restrict_recorded kept), Finset.mem_inter,
    allocated_iff_lookup _ recorded]
  by_cases retained : cell ∈ kept <;> simp [lookup_restrict heap kept recorded, retained]

/-- Reify a recorded heap in the common finite resource model. References
and weights are supplied by the representation; the caller proves the actual
reference edges resolve in the source heap. No synthetic cells are added. -/
def resourceHeap (heap : Heap Origin Value StableFault) (recorded : heap.Recorded)
    (references : CellRecord Origin Value StableFault → Finset CellId)
    (weight : CellRecord Origin Value StableFault → Nat)
    (closed : ∀ cell record, heap.lookup cell = some record →
      ∀ child ∈ references record, ∃ target, heap.lookup child = some target) :
    Mettapedia.Machines.ResourceOwnership.Heap CellId (CellRecord Origin Value StableFault) where
  lookup cell := (heap.lookup cell).map fun record => ⟨record, references record, weight record⟩
  allocated := heap.allocated
  allocated_iff := by
    intro cell
    rw [heap.allocated_iff_lookup recorded]
    exact ⟨fun ⟨r, h⟩ => ⟨⟨r, references r, weight r⟩, by simp [h]⟩, fun ⟨_, h⟩ =>
      let ⟨s, hs, _⟩ := Option.map_eq_some_iff.mp h; ⟨s, hs⟩⟩
  closed := by
    intro cell record found child reference
    obtain ⟨source, lookup, rfl⟩ := Option.map_eq_some_iff.mp found
    exact (heap.allocated_iff_lookup recorded child).mpr (closed cell source lookup child reference)

/-- Every resource lookup keeps the full captured origin and cache of the
actual source cell, together with its representation's outgoing edges. -/
theorem resourceHeap_lookup
    (heap : Heap Origin Value StableFault) (recorded : heap.Recorded)
    (references : CellRecord Origin Value StableFault → Finset CellId)
    (weight : CellRecord Origin Value StableFault → Nat)
    (closed : ∀ cell record, heap.lookup cell = some record →
      ∀ child ∈ references record, ∃ target, heap.lookup child = some target)
    {cell : CellId} {record : CellRecord Origin Value StableFault}
    (found : heap.lookup cell = some record) :
    (heap.resourceHeap recorded references weight closed).lookup cell =
      some ⟨record, references record, weight record⟩ := by
  simp only [resourceHeap, found, Option.map_some]

theorem empty_recorded : Recorded (empty : Heap Origin Value StableFault) := fun _ => rfl

theorem allocate?_recorded
    (heap next : Heap Origin Value StableFault) (valid : heap.Recorded)
    (cell : CellId) (origin : Origin) (allocated : heap.allocate? cell origin = some next) :
    next.Recorded := by
  obtain ⟨_, rfl⟩ := allocate?_eq_some allocated
  intro queried
  by_cases same : queried = cell
  · subst queried; simp [lookup, lookupSpine]
  · simpa [lookup, lookupSpine, same] using valid queried

theorem setKnownCache_recorded
    (heap : Heap Origin Value StableFault) (valid : heap.Recorded)
    (cell : CellId) (record : CellRecord Origin Value StableFault)
    (found : heap.lookup cell = some record) (state : Cache Value StableFault) :
    (heap.setKnownCache cell record state).Recorded := by
  intro queried
  by_cases same : queried = cell
  · subst queried
    simp [setKnownCache, lookup, lookupSpine, (valid cell).symm.trans found]
  · simpa [setKnownCache, lookup, lookupSpine, same] using valid queried

/-- Comparing finite retained histories is sufficient for the complete
function-valued heaps only when both have the recorded-history invariant. -/
theorem eq_of_spine_eq
    (left right : Heap Origin Value StableFault)
    (leftRecorded : left.Recorded) (rightRecorded : right.Recorded)
    (same : left.spine = right.spine) : left = right := by
  cases left; cases right; cases same
  congr 1; funext cell
  exact (leftRecorded cell).trans (rightRecorded cell).symm

/-- This procedure compares finite data; its reflection law requires that
the retained histories actually determine both maps. -/
def sameRecordedSpine [DecidableEq Origin] [DecidableEq Value] [DecidableEq StableFault]
    (left right : Heap Origin Value StableFault) : Bool :=
  decide (left.spine = right.spine)

theorem sameRecordedSpine_iff [DecidableEq Origin] [DecidableEq Value] [DecidableEq StableFault]
    (left right : Heap Origin Value StableFault)
    (leftRecorded : left.Recorded) (rightRecorded : right.Recorded) :
    sameRecordedSpine left right = true ↔ left = right := by
  simp only [sameRecordedSpine, decide_eq_true_eq]
  exact ⟨eq_of_spine_eq left right leftRecorded rightRecorded, congrArg Heap.spine⟩

/-- Recorded heaps have executable equality from their existing finite
update histories; no decision procedure for arbitrary functions is used. -/
instance [DecidableEq Origin] [DecidableEq Value] [DecidableEq StableFault] :
    DecidableEq {heap : Heap Origin Value StableFault // heap.Recorded} :=
  fun left right =>
    if same : left.val.spine = right.val.spine then
      isTrue (Subtype.ext (eq_of_spine_eq _ _ left.property right.property same))
    else isFalse (fun equal => same (congrArg (fun heap => heap.val.spine) equal))

namespace Controls

def cell : CellId := ⟨1, [], 0, 0⟩
def forgotten : Heap Unit Nat Unit :=
  ⟨fun c => if c = cell then some ⟨(), .value 7⟩ else none, []⟩

/-- A missing update makes finite-history comparison unsound on unrestricted
heaps: the complete maps differ although their recorded views agree. -/
theorem erased_update_invalidates_comparison :
    sameRecordedSpine forgotten empty = true ∧ forgotten ≠ empty ∧ ¬ forgotten.Recorded := by
  refine ⟨rfl, fun h => ?_, fun h => ?_⟩
  · simpa [forgotten, lookup, empty] using congrArg (fun heap => heap.lookup cell) h
  · simpa [forgotten, lookup, lookupSpine] using h cell

end Controls

end Heap

/-- Receipt payloads are semantic observations and effects, not every
evaluator instruction. -/
inductive ReceiptPayload
    (Origin Rule Value StableFault RetryableFault Effect : Type*) where
  | allocate (cell : CellId) (origin : Origin)
  | evaluate (cell : CellId) (owner : EvaluatorId)
  | chooseRule (cell : CellId) (rule : Rule)
  | observe (cell : CellId)
      (outcome : Produced Value StableFault RetryableFault)
  | retry (cell : CellId) (reason : RetryReason RetryableFault)
  | resample (source fresh : CellId)
  | effect (effect : Effect)
deriving DecidableEq, Repr

/-- Only an allocation receipt introduces a cell. Other receipt cell names
describe operations or diagnostics and do not allocate storage. -/
def ReceiptPayload.allocationCell?
    {Origin Rule Value StableFault RetryableFault Effect : Type*} :
    ReceiptPayload Origin Rule Value StableFault RetryableFault Effect → Option CellId
  | .allocate cell _ => some cell
  | _ => none

structure ReceiptNode
    (Origin Rule Value StableFault RetryableFault Effect : Type*) where
  id : ReceiptId
  parents : List ReceiptId
  payload :
    ReceiptPayload Origin Rule Value StableFault RetryableFault Effect
deriving DecidableEq, Repr

/-- `roots` is the exact current causal frontier.  Appending a node makes the
old roots its parents; inherited nodes remain shared across branch worlds. -/
structure ReceiptGraph
    (Origin Rule Value StableFault RetryableFault Effect : Type*) where
  nodes :
    List (ReceiptNode Origin Rule Value StableFault RetryableFault Effect)
  roots : List ReceiptId
  nextSerial : Nat
deriving DecidableEq, Repr

namespace ReceiptGraph

variable {Origin Rule Value StableFault RetryableFault Effect : Type*}

def empty : ReceiptGraph Origin Rule Value StableFault RetryableFault Effect where
  nodes := []
  roots := []
  nextSerial := 0

/-- Emitted effects in chronological order, retaining repeated occurrences.
Administrative receipts remain in the graph but are not source emissions. -/
def effects
    (graph : ReceiptGraph Origin Rule Value StableFault RetryableFault Effect) : List Effect :=
  graph.nodes.reverse.filterMap fun node =>
    match node.payload with
    | .effect effect => some effect
    | _ => none

@[simp] theorem effects_empty :
    (empty : ReceiptGraph Origin Rule Value StableFault RetryableFault Effect).effects = [] := rfl

/-- Allocation targets recovered from the actual receipt nodes. This does
not consult the heap or infer targets from the causal frontier alone. -/
def allocationCells (graph : ReceiptGraph Origin Rule Value StableFault RetryableFault Effect) :
    Finset CellId :=
  (graph.nodes.filterMap fun node => node.payload.allocationCell?).toFinset

@[simp] theorem allocationCells_empty :
    (empty : ReceiptGraph Origin Rule Value StableFault RetryableFault Effect).allocationCells = ∅ := rfl

/-- A history observer which dereferences every allocation target owns these
roots. Merely displaying receipt data has a different retention contract. -/
def allocationRoots {Owner : Type*} [DecidableEq Owner]
    (graph : ReceiptGraph Origin Rule Value StableFault RetryableFault Effect) (owner : Owner) :
    Mettapedia.Machines.ResourceOwnership.Roots Owner CellId :=
  graph.allocationCells.image fun cell => (owner, cell)

def append
    (graph : ReceiptGraph Origin Rule Value StableFault RetryableFault Effect)
    (path : WorldPath)
    (payload : ReceiptPayload Origin Rule Value StableFault RetryableFault Effect) :
    ReceiptGraph Origin Rule Value StableFault RetryableFault Effect × ReceiptId :=
  let id : ReceiptId := { world := path, serial := graph.nextSerial }
  let node : ReceiptNode Origin Rule Value StableFault RetryableFault Effect :=
    { id := id, parents := graph.roots, payload := payload }
  ({ nodes := node :: graph.nodes, roots := [id], nextSerial := graph.nextSerial + 1 }, id)

@[simp] theorem allocationCells_append
    (graph : ReceiptGraph Origin Rule Value StableFault RetryableFault Effect)
    (path : WorldPath)
    (payload : ReceiptPayload Origin Rule Value StableFault RetryableFault Effect) :
    (graph.append path payload).1.allocationCells =
      match payload.allocationCell? with
      | some cell => insert cell graph.allocationCells
      | none => graph.allocationCells := by
  cases payload <;> simp [allocationCells, append, ReceiptPayload.allocationCell?]

@[simp] theorem effects_append
    (graph : ReceiptGraph Origin Rule Value StableFault RetryableFault Effect)
    (path : WorldPath)
    (payload : ReceiptPayload Origin Rule Value StableFault RetryableFault Effect) :
    (graph.append path payload).1.effects = graph.effects ++
      (match payload with | .effect effect => [effect] | _ => []) := by
  cases payload <;> simp [effects, append]

@[simp] theorem append_roots
    (graph : ReceiptGraph Origin Rule Value StableFault RetryableFault Effect)
    (path : WorldPath)
    (payload : ReceiptPayload Origin Rule Value StableFault RetryableFault Effect) :
    (graph.append path payload).1.roots = [(graph.append path payload).2] := rfl

@[simp] theorem append_serial
    (graph : ReceiptGraph Origin Rule Value StableFault RetryableFault Effect)
    (path : WorldPath)
    (payload : ReceiptPayload Origin Rule Value StableFault RetryableFault Effect) :
    (graph.append path payload).2.serial = graph.nextSerial := rfl

@[simp] theorem append_parents
    (graph : ReceiptGraph Origin Rule Value StableFault RetryableFault Effect)
    (path : WorldPath)
    (payload : ReceiptPayload Origin Rule Value StableFault RetryableFault Effect) :
    (graph.append path payload).1.nodes.head?.map ReceiptNode.parents = some graph.roots := rfl

/-- Project the reference graph in chronological order, preserving every
identity and immediate predecessor. Payload interpretation is separate. -/
def toCausalReceipt (graph : ReceiptGraph Origin Rule Value StableFault RetryableFault Effect) :
    Mettapedia.Machines.CausalReceipt ReceiptId :=
  ⟨graph.roots, graph.nodes.reverse.map (fun node => ⟨node.id, node.parents⟩)⟩

/-- The serial allocator is above every retained event. This is needed for
freshness even when a caller revisits an existing branch path. -/
def SerialBound (graph : ReceiptGraph Origin Rule Value StableFault RetryableFault Effect) : Prop :=
  ∀ node ∈ graph.nodes, node.id.serial < graph.nextSerial

def Valid (graph : ReceiptGraph Origin Rule Value StableFault RetryableFault Effect) : Prop :=
  graph.SerialBound ∧ graph.toCausalReceipt.WellFormed []

theorem empty_valid :
    Valid (empty : ReceiptGraph Origin Rule Value StableFault RetryableFault Effect) := by
  simp [Valid, SerialBound, empty, toCausalReceipt,
    Mettapedia.Machines.CausalReceipt.WellFormed, Mettapedia.Machines.CausalReceipt.Ordered]

theorem projection_append
    (graph : ReceiptGraph Origin Rule Value StableFault RetryableFault Effect)
    (path : WorldPath)
    (payload : ReceiptPayload Origin Rule Value StableFault RetryableFault Effect) :
    (graph.append path payload).1.toCausalReceipt =
      ⟨[⟨path, graph.nextSerial⟩],
        graph.toCausalReceipt.events ++ [⟨⟨path, graph.nextSerial⟩, graph.roots⟩]⟩ := by
  simp [append, toCausalReceipt]

theorem fresh_receipt_id
    (graph : ReceiptGraph Origin Rule Value StableFault RetryableFault Effect)
    (bound : graph.SerialBound) (path : WorldPath) :
    (⟨path, graph.nextSerial⟩ : ReceiptId) ∉ graph.toCausalReceipt.known [] := by
  intro member
  simp only [toCausalReceipt, Mettapedia.Machines.CausalReceipt.known,
    Mettapedia.Machines.CausalReceipt.flattenedSupport, List.nil_append,
    List.map_map, Function.comp_def, List.mem_map, List.mem_reverse] at member
  obtain ⟨node, present, same⟩ := member
  have earlier := bound node present
  have serial : node.id.serial = graph.nextSerial := congrArg ReceiptId.serial same
  omega

theorem append_valid
    (graph : ReceiptGraph Origin Rule Value StableFault RetryableFault Effect)
    (valid : graph.Valid) (path : WorldPath)
    (payload : ReceiptPayload Origin Rule Value StableFault RetryableFault Effect) :
    (graph.append path payload).1.Valid := by
  refine ⟨fun node present => ?_, ?_⟩
  · simp only [append, List.mem_cons] at present
    rcases present with rfl | old
    · exact Nat.lt_succ_self _
    · exact Nat.lt_trans (valid.1 node old) (Nat.lt_succ_self _)
  · rw [projection_append]
    refine ⟨by simp, (Mettapedia.Machines.CausalReceipt.ordered_append [] _ _).mpr
      ⟨valid.2.2.1, fresh_receipt_id graph valid.1 path, valid.2.2.2, trivial⟩, ?_⟩
    intro root hroot
    simp only [List.mem_singleton] at hroot
    subst root
    simp [Mettapedia.Machines.CausalReceipt.known, Mettapedia.Machines.CausalReceipt.flattenedSupport]

theorem checked_projection
    (graph : ReceiptGraph Origin Rule Value StableFault RetryableFault Effect)
    (valid : graph.Valid) : graph.toCausalReceipt.check [] = true :=
  (Mettapedia.Machines.CausalReceipt.check_iff [] _).mpr valid.2

theorem sibling_event_ids_distinct
    (graph : ReceiptGraph Origin Rule Value StableFault RetryableFault Effect)
    (parent : WorldPath) (left right : Nat) (different : left ≠ right)
    (payload : ReceiptPayload Origin Rule Value StableFault RetryableFault Effect) :
    (graph.append (parent ++ [left]) payload).2 ≠
      (graph.append (parent ++ [right]) payload).2 := fun equal =>
  different (by simpa using List.append_cancel_left (congrArg ReceiptId.world equal))

end ReceiptGraph

/-- A branch world owns a persistent heap and receipt frontier. -/
structure World
    (Origin Rule Value StableFault RetryableFault Effect : Type*) where
  lineage : LineageId
  path : WorldPath
  heap : Heap Origin Value StableFault
  receipts : ReceiptGraph Origin Rule Value StableFault RetryableFault Effect
  nextCell : Nat
  nextEvaluator : EvaluatorId

namespace World

variable {Origin Rule Value StableFault RetryableFault Effect : Type*}

def fork
    (world : World Origin Rule Value StableFault RetryableFault Effect)
    (branch : Nat) :
    World Origin Rule Value StableFault RetryableFault Effect :=
  { world with path := world.path ++ [branch] }

def record
    (world : World Origin Rule Value StableFault RetryableFault Effect)
    (payload : ReceiptPayload Origin Rule Value StableFault RetryableFault Effect) :
    World Origin Rule Value StableFault RetryableFault Effect × ReceiptId :=
  let appended := world.receipts.append world.path payload
  ({ world with receipts := appended.1 }, appended.2)

def setKnownCache
    (world : World Origin Rule Value StableFault RetryableFault Effect)
    (cell : CellId) (record : CellRecord Origin Value StableFault)
    (state : Cache Value StableFault) :
    World Origin Rule Value StableFault RetryableFault Effect :=
  { world with heap := world.heap.setKnownCache cell record state }

/-- The heap's allocation history and the independently stored allocation
receipts identify exactly the same cells. -/
def AllocationReceiptsExact
    (world : World Origin Rule Value StableFault RetryableFault Effect) : Prop :=
  world.heap.allocated = world.receipts.allocationCells

def freshCell
    (world : World Origin Rule Value StableFault RetryableFault Effect)
    (generation : Nat) : CellId :=
  { lineage := world.lineage
    birth := world.path
    slot := world.nextCell
    generation := generation }

/-- Allocate a fresh cell in this branch and record the occurrence. -/
def allocate?
    (world : World Origin Rule Value StableFault RetryableFault Effect)
    (origin : Origin) (generation : Nat := 0) :
    Option (World Origin Rule Value StableFault RetryableFault Effect × CellId) :=
  let cell := world.freshCell generation
  match world.heap.allocate? cell origin with
  | none => none
  | some heap =>
      let advanced := { world with heap := heap, nextCell := world.nextCell + 1 }
      let recorded := advanced.record (.allocate cell origin)
      some (recorded.1, cell)

/-- Decompose a successful branch-local allocation into its fresh cell
identity, underlying heap allocation, and recorded successor world. -/
theorem allocate?_eq_some
    {world next : World Origin Rule Value StableFault RetryableFault Effect}
    {origin : Origin} {generation : Nat} {cell : CellId}
    (h : world.allocate? origin generation = some (next, cell)) :
    ∃ heap, cell = world.freshCell generation ∧
      world.heap.allocate? cell origin = some heap ∧
      next = ({ world with heap := heap, nextCell := world.nextCell + 1 }.record
        (.allocate cell origin)).1 := by
  cases hHeap : world.heap.allocate? (world.freshCell generation) origin with
  | none => simp [allocate?, hHeap] at h
  | some heap =>
      simp only [allocate?, hHeap, Option.some.injEq, Prod.mk.injEq] at h
      rcases h with ⟨rfl, rfl⟩
      exact ⟨heap, rfl, hHeap, rfl⟩

theorem allocate?_effects
    {world next : World Origin Rule Value StableFault RetryableFault Effect}
    {origin : Origin} {generation : Nat} {cell : CellId}
    (allocated : world.allocate? origin generation = some (next, cell)) :
    next.receipts.effects = world.receipts.effects := by
  obtain ⟨_, _, _, rfl⟩ := allocate?_eq_some allocated
  simp [record]

theorem fork_preserves_heap
    (world : World Origin Rule Value StableFault RetryableFault Effect) (branch : Nat) :
    (world.fork branch).heap = world.heap := rfl

theorem fork_preserves_existing_cell
    (world : World Origin Rule Value StableFault RetryableFault Effect)
    (branch : Nat) (cell : CellId) :
    (world.fork branch).heap.lookup cell = world.heap.lookup cell := rfl

theorem freshCell_sibling_ne
    (world : World Origin Rule Value StableFault RetryableFault Effect)
    {left right : Nat} (h : left ≠ right) (generation : Nat) :
    (world.fork left).freshCell generation ≠ (world.fork right).freshCell generation := fun hCells =>
  h (by simpa using List.append_cancel_left (congrArg CellId.birth hCells))

theorem allocate?_fresh_generation
    {world next : World Origin Rule Value StableFault RetryableFault Effect}
    {origin : Origin} {generation : Nat} {cell : CellId}
    (h : world.allocate? origin generation = some (next, cell)) :
    cell.generation = generation := by
  obtain ⟨_, rfl, _, _⟩ := allocate?_eq_some h
  rfl

theorem allocate?_fresh_cell
    {world next : World Origin Rule Value StableFault RetryableFault Effect}
    {origin : Origin} {generation : Nat} {cell : CellId}
    (h : world.allocate? origin generation = some (next, cell)) :
    cell = world.freshCell generation := by
  obtain ⟨_, rfl, _, _⟩ := allocate?_eq_some h
  rfl

theorem allocate?_lookup_same
    {world next : World Origin Rule Value StableFault RetryableFault Effect}
    {origin : Origin} {generation : Nat} {cell : CellId}
    (h : world.allocate? origin generation = some (next, cell)) :
    next.heap.lookup cell = some { origin := origin, cache := Cache.suspended } := by
  obtain ⟨_, _, hHeap, rfl⟩ := allocate?_eq_some h
  exact Heap.allocate?_lookup_same hHeap

theorem allocate?_preserves_other
    {world next : World Origin Rule Value StableFault RetryableFault Effect}
    {origin : Origin} {generation : Nat} {cell other : CellId}
    (h : world.allocate? origin generation = some (next, cell))
    (hOther : other ≠ cell) :
    next.heap.lookup other = world.heap.lookup other := by
  obtain ⟨_, _, hHeap, rfl⟩ := allocate?_eq_some h
  exact Heap.allocate?_preserves_other hHeap hOther

theorem allocate?_nextCell
    {world next : World Origin Rule Value StableFault RetryableFault Effect}
    {origin : Origin} {generation : Nat} {cell : CellId}
    (h : world.allocate? origin generation = some (next, cell)) :
    next.nextCell = world.nextCell + 1 := by
  obtain ⟨_, _, _, rfl⟩ := allocate?_eq_some h
  rfl

theorem allocate?_lineage
    {world next : World Origin Rule Value StableFault RetryableFault Effect}
    {origin : Origin} {generation : Nat} {cell : CellId}
    (h : world.allocate? origin generation = some (next, cell)) :
    next.lineage = world.lineage := by
  obtain ⟨_, _, _, rfl⟩ := allocate?_eq_some h
  rfl

/-- Allocation retains the branch and evaluator counter and records the
actual allocated identity. This supplies the metadata side of heap transport. -/
theorem allocate?_metadata
    {world next : World Origin Rule Value StableFault RetryableFault Effect}
    {origin : Origin} {generation : Nat} {cell : CellId}
    (success : world.allocate? origin generation = some (next, cell)) :
    next.path = world.path ∧ next.nextEvaluator = world.nextEvaluator ∧
      next.receipts = (world.receipts.append world.path (.allocate cell origin)).1 := by
  obtain ⟨_, _, _, rfl⟩ := allocate?_eq_some success
  exact ⟨rfl, rfl, rfl⟩

theorem record_receipts_valid
    (world : World Origin Rule Value StableFault RetryableFault Effect)
    (valid : world.receipts.Valid)
    (payload : ReceiptPayload Origin Rule Value StableFault RetryableFault Effect) :
    (world.record payload).1.receipts.Valid :=
  ReceiptGraph.append_valid _ valid _ _

theorem allocate?_receipts_valid
    (world next : World Origin Rule Value StableFault RetryableFault Effect)
    (valid : world.receipts.Valid) (origin : Origin) (generation : Nat) (cell : CellId)
    (allocated : world.allocate? origin generation = some (next, cell)) :
    next.receipts.Valid := by
  obtain ⟨_, _, _, rfl⟩ := allocate?_eq_some allocated
  exact ReceiptGraph.append_valid _ valid _ _

theorem allocate?_allocationReceiptsExact
    {world next : World Origin Rule Value StableFault RetryableFault Effect}
    (valid : world.AllocationReceiptsExact) {origin : Origin} {generation : Nat} {cell : CellId}
    (success : world.allocate? origin generation = some (next, cell)) :
    next.AllocationReceiptsExact := by
  obtain ⟨heap, _, hHeap, rfl⟩ := allocate?_eq_some success
  change heap.allocated = (world.receipts.append world.path (.allocate cell origin)).1.allocationCells
  rw [Heap.allocate?_allocated hHeap, ReceiptGraph.allocationCells_append]
  exact congrArg (insert cell) valid

end World

/-- Work is counted in semantic machine operations, forming an additive cost
monoid with identity `{}`. Representation-specific costs, such as probing a
hash table or shortening an indirection, belong to a later refinement theorem. -/
structure Work where
  transitions : Nat := 0
  heapLookups : Nat := 0
  heapUpdates : Nat := 0
  receiptAppends : Nat := 0
  allocations : Nat := 0
deriving DecidableEq, Repr

namespace Work

def add (left right : Work) : Work :=
  { transitions := left.transitions + right.transitions
    heapLookups := left.heapLookups + right.heapLookups
    heapUpdates := left.heapUpdates + right.heapUpdates
    receiptAppends := left.receiptAppends + right.receiptAppends
    allocations := left.allocations + right.allocations }

def operation (lookups updates receipts allocations : Nat) : Work :=
  { transitions := 1
    heapLookups := lookups
    heapUpdates := updates
    receiptAppends := receipts
    allocations := allocations }

def bump (work : Work) (lookups updates receipts allocations : Nat) : Work :=
  { transitions := work.transitions + 1
    heapLookups := work.heapLookups + lookups
    heapUpdates := work.heapUpdates + updates
    receiptAppends := work.receiptAppends + receipts
    allocations := work.allocations + allocations }

@[simp] theorem bump_transitions (work : Work) (lookups updates receipts allocations : Nat) :
    (work.bump lookups updates receipts allocations).transitions = work.transitions + 1 := rfl

@[simp] theorem add_zero (work : Work) : work.add {} = work := by cases work; rfl

@[simp] theorem zero_add (work : Work) : ({} : Work).add work = work := by
  cases work; simp [add]

theorem add_assoc (left middle right : Work) :
    (left.add middle).add right = left.add (middle.add right) := by
  cases left; cases middle; cases right; simp [add, Nat.add_assoc]

@[simp] theorem bump_eq_add_operation (work : Work) (lookups updates receipts allocations : Nat) :
    work.bump lookups updates receipts allocations =
      work.add (operation lookups updates receipts allocations) := rfl

end Work

/-- The deterministic action exposed by a language-local state. -/
inductive Action
    (Origin Local Resume Value StableFault RetryableFault Effect : Type*) where
  | done (outcome : Produced Value StableFault RetryableFault)
  | demand (cell : CellId) (resume : Resume)
  | allocate (origin : Origin) (resume : Resume)
  | resample (source : CellId) (resume : Resume)
  | perform (effect : Effect) (next : Local)

/-- Tight language interface.  The list of alternatives is occurrence
sensitive.  The core machine, rather than the instance, owns all branching. -/
structure Spec
    (Origin Local Resume Rule Value StableFault RetryableFault Effect : Type*)
    where
  alternatives : Origin → List (Rule × Local)
  action :
    Local →
      Action Origin Local Resume Value StableFault RetryableFault Effect
  afterDemand :
    Resume → Produced Value StableFault RetryableFault → Local
  afterAllocation : Resume → CellId → Local

inductive Frame (Resume : Type*) where
  | commit (cell : CellId) (owner : EvaluatorId)
  | resume (token : Resume)
  deriving DecidableEq

inductive Control
    (Local Resume Value StableFault RetryableFault : Type*) where
  | force (cell : CellId) (stack : List (Frame Resume))
  | run (state : Local) (stack : List (Frame Resume))
  | returned (outcome : Produced Value StableFault RetryableFault)
      (stack : List (Frame Resume))
  | halted (outcome : Produced Value StableFault RetryableFault)
  deriving DecidableEq

structure Machine
    (Origin Local Resume Rule Value StableFault RetryableFault Effect : Type*)
    where
  world : World Origin Rule Value StableFault RetryableFault Effect
  control : Control Local Resume Value StableFault RetryableFault
  work : Work := {}

section Dynamics

variable {Origin Local Resume Rule Value StableFault RetryableFault Effect : Type*}

def finished
    (machine : Machine Origin Local Resume Rule Value StableFault RetryableFault Effect)
    (world : World Origin Rule Value StableFault RetryableFault Effect)
    (control : Control Local Resume Value StableFault RetryableFault)
    (lookups updates receipts allocations : Nat) :
    Machine Origin Local Resume Rule Value StableFault RetryableFault Effect :=
  { world := world
    control := control
    work := machine.work.bump lookups updates receipts allocations }

def recorded
    (world : World Origin Rule Value StableFault RetryableFault Effect)
    (payload : ReceiptPayload Origin Rule Value StableFault RetryableFault Effect) :
    World Origin Rule Value StableFault RetryableFault Effect :=
  (world.record payload).1

def retryMachine
    (machine : Machine Origin Local Resume Rule Value StableFault RetryableFault Effect)
    (world : World Origin Rule Value StableFault RetryableFault Effect)
    (cell : CellId) (reason : RetryReason RetryableFault)
    (stack : List (Frame Resume))
    (lookups updates receipts allocations : Nat) :
    Machine Origin Local Resume Rule Value StableFault RetryableFault Effect :=
  let world := recorded world (.retry cell reason)
  finished machine world (.returned (.retryableFault reason) stack)
    lookups updates (receipts + 1) allocations

def branchAlternatives
    (machine : Machine Origin Local Resume Rule Value StableFault RetryableFault Effect)
    (base : World Origin Rule Value StableFault RetryableFault Effect)
    (cell : CellId) (record : CellRecord Origin Value StableFault)
    (owner : EvaluatorId) (stack : List (Frame Resume)) :
    Nat → List (Rule × Local) →
      List (Machine Origin Local Resume Rule Value StableFault RetryableFault Effect)
  | _, [] => []
  | index, (rule, state) :: rest =>
      let world := (base.fork index).setKnownCache cell record (.evaluating owner)
      let world := recorded world (.evaluate cell owner)
      let world := recorded world (.chooseRule cell rule)
      finished machine world (.run state (.commit cell owner :: stack)) 1 1 2 0 ::
        branchAlternatives machine base cell record owner stack (index + 1) rest

@[simp] theorem branchAlternatives_length
    (machine : Machine Origin Local Resume Rule Value StableFault RetryableFault Effect)
    (base : World Origin Rule Value StableFault RetryableFault Effect)
    (cell : CellId) (record : CellRecord Origin Value StableFault)
    (owner : EvaluatorId) (stack : List (Frame Resume))
    (index : Nat) (alternatives : List (Rule × Local)) :
    (branchAlternatives machine base cell record owner stack index alternatives).length =
      alternatives.length := by
  induction alternatives generalizing index with
  | nil => rfl
  | cons head tail ih => simp [branchAlternatives, ih]

private theorem mem_branchAlternatives
    {machine : Machine Origin Local Resume Rule Value StableFault RetryableFault Effect}
    {base : World Origin Rule Value StableFault RetryableFault Effect}
    {cell : CellId} {record : CellRecord Origin Value StableFault}
    {owner : EvaluatorId} {stack : List (Frame Resume)}
    {index : Nat} {alternatives : List (Rule × Local)}
    {candidate : Machine Origin Local Resume Rule Value StableFault RetryableFault Effect}
    (h : candidate ∈ branchAlternatives machine base cell record owner stack index alternatives) :
    ∃ branch rule state,
      candidate =
        finished machine
          (recorded
            (recorded ((base.fork branch).setKnownCache cell record (.evaluating owner))
              (.evaluate cell owner))
            (.chooseRule cell rule))
          (.run state (.commit cell owner :: stack)) 1 1 2 0 := by
  induction alternatives generalizing index with
  | nil => simp [branchAlternatives] at h
  | cons head tail ih =>
      rcases head with ⟨rule, state⟩
      simp only [branchAlternatives, List.mem_cons] at h
      rcases h with rfl | h
      · exact ⟨index, rule, state, rfl⟩
      · exact ih h

theorem branchAlternatives_transitions
    (machine : Machine Origin Local Resume Rule Value StableFault RetryableFault Effect)
    (base : World Origin Rule Value StableFault RetryableFault Effect)
    (cell : CellId) (record : CellRecord Origin Value StableFault)
    (owner : EvaluatorId) (stack : List (Frame Resume))
    (index : Nat) (alternatives : List (Rule × Local))
    {candidate : Machine Origin Local Resume Rule Value StableFault RetryableFault Effect}
    (hCandidate :
      candidate ∈ branchAlternatives machine base cell record owner stack index alternatives) :
    candidate.work.transitions = machine.work.transitions + 1 := by
  obtain ⟨_, _, _, rfl⟩ := mem_branchAlternatives hCandidate
  rfl

/-- One small step. A list is used deliberately: list position and duplicate
entries retain exact rule-occurrence multiplicity. -/
def step
    (spec : Spec Origin Local Resume Rule Value StableFault RetryableFault Effect)
    (machine : Machine Origin Local Resume Rule Value StableFault RetryableFault Effect) :
    List (Machine Origin Local Resume Rule Value StableFault RetryableFault Effect) :=
  match machine.control with
  | .halted _ => []
  | .force cell stack =>
      match machine.world.heap.lookup cell with
      | none =>
          [retryMachine machine machine.world cell (.outOfScope cell) stack 1 0 0 0]
      | some record =>
          match record.cache with
          | .value value =>
              let outcome : Produced Value StableFault RetryableFault := .value value
              let world := recorded machine.world (.observe cell outcome)
              [finished machine world (.returned outcome stack) 1 0 1 0]
          | .stableFault fault =>
              let outcome : Produced Value StableFault RetryableFault := .stableFault fault
              let world := recorded machine.world (.observe cell outcome)
              [finished machine world (.returned outcome stack) 1 0 1 0]
          | .evaluating _ =>
              [retryMachine machine machine.world cell (.blackhole cell) stack 1 0 0 0]
          | .suspended =>
              let owner := machine.world.nextEvaluator
              let base := { machine.world with nextEvaluator := owner + 1 }
              match spec.alternatives record.origin with
              | [] =>
                  let world := recorded base (.evaluate cell owner)
                  [retryMachine machine world cell (.noRule cell) stack 1 0 1 0]
              | alternatives =>
                  branchAlternatives machine base cell record owner stack 0 alternatives
  | .run state stack =>
      match spec.action state with
      | .done outcome =>
          [finished machine machine.world (.returned outcome stack) 0 0 0 0]
      | .demand cell resume =>
          [finished machine machine.world (.force cell (.resume resume :: stack)) 0 0 0 0]
      | .allocate origin resume =>
          let candidate := machine.world.freshCell 0
          match machine.world.allocate? origin with
          | none =>
              [retryMachine machine machine.world candidate
                (.allocationCollision candidate) stack 1 0 0 0]
          | some (world, cell) =>
              [finished machine world (.run (spec.afterAllocation resume cell) stack) 1 1 1 1]
      | .resample source resume =>
          match machine.world.heap.lookup source with
          | none =>
              [retryMachine machine machine.world source (.outOfScope source) stack 1 0 0 0]
          | some sourceRecord =>
              let candidate := machine.world.freshCell (source.generation + 1)
              match machine.world.allocate? sourceRecord.origin (source.generation + 1) with
              | none =>
                  [retryMachine machine machine.world candidate
                    (.allocationCollision candidate) stack 2 0 0 0]
              | some (world, fresh) =>
                  let world := recorded world (.resample source fresh)
                  [finished machine world (.run (spec.afterAllocation resume fresh) stack) 2 1 2 1]
      | .perform effect next =>
          let world := recorded machine.world (.effect effect)
          [finished machine world (.run next stack) 0 0 1 0]
  | .returned outcome stack =>
      match stack with
      | [] =>
          [finished machine machine.world (.halted outcome) 0 0 0 0]
      | .resume token :: rest =>
          [finished machine machine.world (.run (spec.afterDemand token outcome) rest) 0 0 0 0]
      | .commit cell owner :: rest =>
          match machine.world.heap.lookup cell with
          | none =>
              [retryMachine machine machine.world cell (.outOfScope cell) rest 1 0 0 0]
          | some record =>
              match record.cache with
              | .evaluating actual =>
                  if _hOwner : actual = owner then
                    let state : Cache Value StableFault :=
                      match outcome with
                      | .value value => .value value
                      | .stableFault fault => .stableFault fault
                      | .retryableFault _ => .suspended
                    let world := machine.world.setKnownCache cell record state
                    match outcome with
                    | .retryableFault reason =>
                        [retryMachine machine world cell reason rest 1 1 0 0]
                    | _ =>
                        let world := recorded world (.observe cell outcome)
                        [finished machine world (.returned outcome rest) 1 1 1 0]
                  else
                    [retryMachine machine machine.world cell
                      (.ownershipLost cell owner actual) rest 1 0 0 0]
              | _ =>
                  [retryMachine machine machine.world cell
                    (.ownershipLost cell owner 0) rest 1 0 0 0]

/-- A halted state remains in a bounded frontier rather than disappearing. -/
def advance
    (spec : Spec Origin Local Resume Rule Value StableFault RetryableFault Effect)
    (machine : Machine Origin Local Resume Rule Value StableFault RetryableFault Effect) :
    List (Machine Origin Local Resume Rule Value StableFault RetryableFault Effect) :=
  match step spec machine with
  | [] => [machine]
  | next => next

def isHalted
    (machine : Machine Origin Local Resume Rule Value StableFault RetryableFault Effect) : Bool :=
  match machine.control with
  | .halted _ => true
  | _ => false

def runFrontier
    (spec : Spec Origin Local Resume Rule Value StableFault RetryableFault Effect) :
    Nat →
      List (Machine Origin Local Resume Rule Value StableFault RetryableFault Effect) →
      List (Machine Origin Local Resume Rule Value StableFault RetryableFault Effect)
  | 0, states => states
  | fuel + 1, states =>
      if states.all isHalted then states
      else runFrontier spec fuel (states.flatMap (advance spec))

def haltedOutcome
    (machine : Machine Origin Local Resume Rule Value StableFault RetryableFault Effect) :
    Option (Produced Value StableFault RetryableFault) :=
  match machine.control with
  | .halted outcome => some outcome
  | _ => none

def answers
    (spec : Spec Origin Local Resume Rule Value StableFault RetryableFault Effect)
    (fuel : Nat)
    (machine : Machine Origin Local Resume Rule Value StableFault RetryableFault Effect) :
    List (Produced Value StableFault RetryableFault) :=
  (runFrontier spec fuel [machine]).filterMap haltedOutcome

/-! ## Generic laws -/

/-- For a suspended cell with at least one rule, one force step has exactly one
successor per rule occurrence. -/
theorem suspended_step_preserves_multiplicity
    (spec : Spec Origin Local Resume Rule Value StableFault RetryableFault Effect)
    (machine : Machine Origin Local Resume Rule Value StableFault RetryableFault Effect)
    (cell : CellId) (stack : List (Frame Resume))
    (record : CellRecord Origin Value StableFault)
    (hControl : machine.control = .force cell stack)
    (hLookup : machine.world.heap.lookup cell = some record)
    (hSuspended : record.cache = .suspended)
    (hNonempty : spec.alternatives record.origin ≠ []) :
    (step spec machine).length = (spec.alternatives record.origin).length := by
  cases hRules : spec.alternatives record.origin with
  | nil => exact (hNonempty hRules).elim
  | cons head tail =>
      simp only [step, hControl, hLookup, hSuspended, hRules]
      exact branchAlternatives_length _ _ _ _ _ _ _ _

/-- A bound on the number of rule occurrences bounds one machine step.
The lower bound of one includes stable faults, missing rules and all
nonbranching administration; this is not a non-failure or termination law. -/
theorem step_length_le
    (spec : Spec Origin Local Resume Rule Value StableFault RetryableFault Effect)
    (limit : Nat) (positive : 1 ≤ limit)
    (bounded : ∀ origin, (spec.alternatives origin).length ≤ limit)
    (machine : Machine Origin Local Resume Rule Value StableFault RetryableFault Effect) :
    (step spec machine).length ≤ limit := by
  rcases machine with ⟨world, control, work⟩
  cases control with
  | halted _ => simp [step]
  | force cell stack =>
      simp only [step]
      split
      · exact positive
      · rename_i record _
        split <;> try exact positive
        split
        · exact positive
        · rw [branchAlternatives_length]; exact bounded record.origin
  | run state stack =>
      simp only [step]
      split <;> repeat' first | split | exact positive
  | returned outcome stack =>
      simp only [step]
      split <;> repeat' first | split | exact positive

/-- At most one rule occurrence per origin permits at most one successor,
including failure and administrative outcomes. -/
theorem step_length_le_one
    (spec : Spec Origin Local Resume Rule Value StableFault RetryableFault Effect)
    (bounded : ∀ origin, (spec.alternatives origin).length ≤ 1)
    (machine : Machine Origin Local Resume Rule Value StableFault RetryableFault Effect) :
    (step spec machine).length ≤ 1 :=
  step_length_le spec 1 (Nat.le_refl 1) bounded machine

/-- Duplicate rule occurrences are not silently deduplicated. -/
theorem duplicate_rules_have_two_successors
    (spec : Spec Origin Local Resume Rule Value StableFault RetryableFault Effect)
    (machine : Machine Origin Local Resume Rule Value StableFault RetryableFault Effect)
    (cell : CellId) (stack : List (Frame Resume))
    (record : CellRecord Origin Value StableFault)
    (rule : Rule) (state : Local)
    (hControl : machine.control = .force cell stack)
    (hLookup : machine.world.heap.lookup cell = some record)
    (hSuspended : record.cache = .suspended)
    (hRules : spec.alternatives record.origin = [(rule, state), (rule, state)]) :
    (step spec machine).length = 2 := by
  rw [suspended_step_preserves_multiplicity spec machine cell stack record
    hControl hLookup hSuspended (by simp [hRules]), hRules]
  rfl

/-- Cached outcomes have one successor and do not branch through the rule
interface again. -/
theorem cached_value_has_one_successor
    (spec : Spec Origin Local Resume Rule Value StableFault RetryableFault Effect)
    (machine : Machine Origin Local Resume Rule Value StableFault RetryableFault Effect)
    (cell : CellId) (stack : List (Frame Resume))
    (record : CellRecord Origin Value StableFault) (value : Value)
    (hControl : machine.control = .force cell stack)
    (hLookup : machine.world.heap.lookup cell = some record)
    (hCached : record.cache = .value value) :
    (step spec machine).length = 1 := by
  simp [step, hControl, hLookup, hCached]

/-- Every successor accounts for exactly one abstract transition. -/
theorem step_increments_transition
    (spec : Spec Origin Local Resume Rule Value StableFault RetryableFault Effect)
    (machine next : Machine Origin Local Resume Rule Value StableFault RetryableFault Effect)
    (hNext : next ∈ step spec machine) :
    next.work.transitions = machine.work.transitions + 1 := by
  rcases machine with ⟨world, control, work⟩
  cases control with
  | halted _ => simp [step] at hNext
  | force cell stack =>
      simp only [step] at hNext
      repeat' first
        | split at hNext
        | (simp only [List.mem_singleton] at hNext; subst next; rfl)
        | exact branchAlternatives_transitions _ _ _ _ _ _ _ _ hNext
  | run state stack =>
      simp only [step] at hNext
      repeat' first
        | split at hNext
        | (simp only [List.mem_singleton] at hNext; subst next; rfl)
  | returned outcome stack =>
      simp only [step] at hNext
      repeat' first
        | split at hNext
        | (simp only [List.mem_singleton] at hNext; subst next; rfl)

/-- One occurrence of a successor in the list-valued transition. The index
is semantic: two equal successor values produced by duplicate rules remain
two distinct occurrences. -/
structure StepOccurrence
    (spec : Spec Origin Local Resume Rule Value StableFault RetryableFault Effect)
    (machine next : Machine Origin Local Resume Rule Value StableFault RetryableFault Effect)
    where
  index : Nat
  successorAt : (step spec machine)[index]? = some next

namespace StepOccurrence

theorem mem
    (spec : Spec Origin Local Resume Rule Value StableFault RetryableFault Effect)
    {machine next : Machine Origin Local Resume Rule Value StableFault RetryableFault Effect}
    (occurrence : StepOccurrence spec machine next) :
    next ∈ step spec machine := by
  rw [List.mem_iff_getElem]
  rcases List.getElem?_eq_some_iff.mp occurrence.successorAt with ⟨hIndex, hNext⟩
  exact ⟨occurrence.index, hIndex, hNext⟩

end StepOccurrence

/-- A finite execution path through the occurrence-sensitive transition
relation. -/
inductive Steps
    (spec : Spec Origin Local Resume Rule Value StableFault RetryableFault Effect) :
    Nat →
      Machine Origin Local Resume Rule Value StableFault RetryableFault Effect →
      Machine Origin Local Resume Rule Value StableFault RetryableFault Effect →
      Prop where
  | refl (machine) : Steps spec 0 machine machine
  | cons {length machine next final}
      (hNext : StepOccurrence spec machine next)
      (hRest : Steps spec length next final) :
      Steps spec (Nat.succ length) machine final

namespace Steps

theorem trans
    (spec : Spec Origin Local Resume Rule Value StableFault RetryableFault Effect)
    {left middle right : Machine Origin Local Resume Rule Value StableFault RetryableFault Effect}
    {leftLength rightLength : Nat}
    (hLeft : Steps spec leftLength left middle)
    (hRight : Steps spec rightLength middle right) :
    Steps spec (leftLength + rightLength) left right := by
  induction hLeft with
  | refl => simpa using hRight
  | cons hNext _ ih => simpa [Nat.succ_add] using Steps.cons hNext (ih hRight)

/-- The abstract transition counter is an exact clock for `Steps`, rather
than a separately asserted cost recurrence. -/
theorem transitions_eq
    (spec : Spec Origin Local Resume Rule Value StableFault RetryableFault Effect)
    {length : Nat}
    {initial final : Machine Origin Local Resume Rule Value StableFault RetryableFault Effect}
    (execution : Steps spec length initial final) :
    final.work.transitions = initial.work.transitions + length := by
  induction execution with
  | refl => rfl
  | cons hNext _ ih =>
      rw [ih, step_increments_transition spec _ _ (hNext.mem spec)]
      omega

end Steps

/-- A deterministic finite path. Unlike `Steps`, every transition is proved
to have exactly one successor occurrence. -/
inductive UniqueSteps
    (spec : Spec Origin Local Resume Rule Value StableFault RetryableFault Effect) :
    Nat →
      Machine Origin Local Resume Rule Value StableFault RetryableFault Effect →
      Machine Origin Local Resume Rule Value StableFault RetryableFault Effect →
      Prop where
  | refl (machine) : UniqueSteps spec 0 machine machine
  | cons {length machine next final}
      (hNext : step spec machine = [next])
      (hRest : UniqueSteps spec length next final) :
      UniqueSteps spec (Nat.succ length) machine final

namespace UniqueSteps

theorem toSteps
    (spec : Spec Origin Local Resume Rule Value StableFault RetryableFault Effect)
    {length : Nat}
    {initial final : Machine Origin Local Resume Rule Value StableFault RetryableFault Effect}
    (execution : UniqueSteps spec length initial final) :
    Steps spec length initial final := by
  induction execution with
  | refl => exact Steps.refl _
  | cons hNext _ ih => exact Steps.cons ⟨0, by simp [hNext]⟩ ih

theorem trans
    (spec : Spec Origin Local Resume Rule Value StableFault RetryableFault Effect)
    {left middle right : Machine Origin Local Resume Rule Value StableFault RetryableFault Effect}
    {leftLength rightLength : Nat}
    (hLeft : UniqueSteps spec leftLength left middle)
    (hRight : UniqueSteps spec rightLength middle right) :
    UniqueSteps spec (leftLength + rightLength) left right := by
  induction hLeft with
  | refl => simpa using hRight
  | cons hNext _ ih => simpa [Nat.succ_add] using UniqueSteps.cons hNext (ih hRight)

theorem runFrontier_eq
    (spec : Spec Origin Local Resume Rule Value StableFault RetryableFault Effect)
    {length : Nat}
    {initial final : Machine Origin Local Resume Rule Value StableFault RetryableFault Effect}
    (execution : UniqueSteps spec length initial final) :
    runFrontier spec length [initial] = [final] := by
  induction execution with
  | refl => rfl
  | @cons _ machine _ _ hNext _ ih =>
      have hRunning : isHalted machine = false := by
        cases hControl : machine.control <;> simp [isHalted, step, hControl] at hNext ⊢
      simp [runFrontier, hRunning, advance, hNext, ih]

end UniqueSteps

/-- Local contracts for the world operations used by the existing machine.
The transition theorem below checks their composition; it does not take
whole-step preservation as a field. Allocation receipts are issued only by
the checked allocation primitive, rather than by arbitrary recording. -/
structure WorldInstructionInvariant
    (holds : World Origin Rule Value StableFault RetryableFault Effect → Prop) : Prop where
  fork : ∀ world index, holds world → holds (world.fork index)
  nextEvaluator : ∀ world, holds world →
    holds { world with nextEvaluator := world.nextEvaluator + 1 }
  record : ∀ world payload, holds world → payload.allocationCell? = none →
    holds (recorded world payload)
  cache : ∀ world cell record state, holds world → world.heap.lookup cell = some record →
    holds (world.setKnownCache cell record state)
  allocate : ∀ world next origin generation cell, holds world →
    world.allocate? origin generation = some (next, cell) → holds next

theorem branchAlternatives_preserves_world
    {holds : World Origin Rule Value StableFault RetryableFault Effect → Prop}
    (invariant : WorldInstructionInvariant holds)
    (machine : Machine Origin Local Resume Rule Value StableFault RetryableFault Effect)
    (base : World Origin Rule Value StableFault RetryableFault Effect) (valid : holds base)
    (cell : CellId) (record : CellRecord Origin Value StableFault)
    (found : base.heap.lookup cell = some record) (owner : EvaluatorId)
    (stack : List (Frame Resume)) (index : Nat) (alternatives : List (Rule × Local))
    (candidate : Machine Origin Local Resume Rule Value StableFault RetryableFault Effect)
    (present : candidate ∈ branchAlternatives machine base cell record owner stack index alternatives) :
    holds candidate.world := by
  obtain ⟨branch, _, _, rfl⟩ := mem_branchAlternatives present
  exact invariant.record _ _
    (invariant.record _ _ (invariant.cache _ _ _ _ (invariant.fork base branch valid) found) rfl)
    rfl

/-- Every successor is checked against the same five world operations,
including branching, allocation, matched commits and failed instructions. -/
theorem step_preserves_world
    {holds : World Origin Rule Value StableFault RetryableFault Effect → Prop}
    (invariant : WorldInstructionInvariant holds)
    (spec : Spec Origin Local Resume Rule Value StableFault RetryableFault Effect)
    (machine next : Machine Origin Local Resume Rule Value StableFault RetryableFault Effect)
    (valid : holds machine.world) (present : next ∈ step spec machine) :
    holds next.world := by
  rcases machine with ⟨world, control, work⟩
  cases control with
  | halted _ => simp [step] at present
  | force cell stack =>
      simp only [step] at present
      repeat' first
        | split at present
        | (simp only [List.mem_singleton] at present; subst next
           dsimp only [finished, retryMachine]
           solve_by_elim (maxDepth := 8) [invariant.record, invariant.nextEvaluator])
        | exact branchAlternatives_preserves_world invariant _
            { world with nextEvaluator := world.nextEvaluator + 1 }
            (invariant.nextEvaluator world valid) _ _ ‹_› _ _ _ _ next present
  | run state stack =>
      simp only [step] at present
      repeat' first
        | split at present
        | (simp only [List.mem_singleton] at present; subst next
           dsimp only [finished, retryMachine]
           solve_by_elim (maxDepth := 8) [invariant.record, invariant.allocate])
  | returned outcome stack =>
      simp only [step] at present
      repeat' first
        | split at present
        | (simp only [List.mem_singleton] at present; subst next
           dsimp only [finished, retryMachine]
           solve_by_elim (maxDepth := 8) [invariant.record, invariant.cache])

/-- Any world instruction invariant lifts inductively along multi-step
executions `Steps`. -/
theorem Steps.preserves_world
    {holds : World Origin Rule Value StableFault RetryableFault Effect → Prop}
    (invariant : WorldInstructionInvariant holds)
    (spec : Spec Origin Local Resume Rule Value StableFault RetryableFault Effect)
    {initial final : Machine Origin Local Resume Rule Value StableFault RetryableFault Effect}
    {length : Nat} (execution : Steps spec length initial final)
    (valid : holds initial.world) : holds final.world := by
  induction execution with
  | refl => exact valid
  | cons occurrence _ ih =>
      exact ih (step_preserves_world invariant spec _ _ valid (occurrence.mem spec))

/-- Any world instruction invariant is preserved by `advance` (including
stuttering halted states). -/
theorem advance_preserves_world
    {holds : World Origin Rule Value StableFault RetryableFault Effect → Prop}
    (invariant : WorldInstructionInvariant holds)
    (spec : Spec Origin Local Resume Rule Value StableFault RetryableFault Effect)
    (machine next : Machine Origin Local Resume Rule Value StableFault RetryableFault Effect)
    (valid : holds machine.world) (present : next ∈ advance spec machine) :
    holds next.world := by
  unfold advance at present
  split at present
  · exact List.mem_singleton.mp present ▸ valid
  · exact step_preserves_world invariant spec machine next valid present

/-- Any world instruction invariant is preserved across bounded frontier
exploration `runFrontier`. -/
theorem runFrontier_preserves_world
    {holds : World Origin Rule Value StableFault RetryableFault Effect → Prop}
    (invariant : WorldInstructionInvariant holds)
    (spec : Spec Origin Local Resume Rule Value StableFault RetryableFault Effect)
    (fuel : Nat)
    (states : List (Machine Origin Local Resume Rule Value StableFault RetryableFault Effect))
    (valid : ∀ state ∈ states, holds state.world)
    (next : Machine Origin Local Resume Rule Value StableFault RetryableFault Effect)
    (present : next ∈ runFrontier spec fuel states) : holds next.world := by
  induction fuel generalizing states with
  | zero => exact valid next present
  | succ fuel ih =>
      simp only [runFrontier] at present
      split at present
      · exact valid next present
      · apply ih _ _ present
        intro state member
        obtain ⟨before, beforePresent, successor⟩ := List.mem_flatMap.mp member
        exact advance_preserves_world invariant spec before state (valid before beforePresent) successor

theorem receiptWorldInvariant : WorldInstructionInvariant
    (fun world : World Origin Rule Value StableFault RetryableFault Effect => world.receipts.Valid) :=
  { fork _ _ valid := valid
    nextEvaluator _ valid := valid
    record _ _ valid _ := ReceiptGraph.append_valid _ valid _ _
    cache _ _ _ _ valid _ := valid
    allocate world next origin generation cell valid success :=
      World.allocate?_receipts_valid world next valid origin generation cell success }

theorem allocationReceiptWorldInvariant : WorldInstructionInvariant
    (fun world : World Origin Rule Value StableFault RetryableFault Effect =>
      world.AllocationReceiptsExact) :=
  { fork _ _ valid := valid
    nextEvaluator _ valid := valid
    record world payload valid nonallocation := by
      change world.heap.allocated = (world.receipts.append world.path payload).1.allocationCells
      rw [ReceiptGraph.allocationCells_append, nonallocation]
      exact valid
    cache world cell record state valid _ := by
      change (world.heap.setKnownCache cell record state).allocated = _
      rw [Heap.allocated_setKnownCache]
      exact valid
    allocate _ _ _ _ _ valid success := World.allocate?_allocationReceiptsExact valid success }

theorem step_allocationReceiptsExact
    (spec : Spec Origin Local Resume Rule Value StableFault RetryableFault Effect)
    (machine next : Machine Origin Local Resume Rule Value StableFault RetryableFault Effect)
    (valid : machine.world.AllocationReceiptsExact) (present : next ∈ step spec machine) :
    next.world.AllocationReceiptsExact :=
  step_preserves_world allocationReceiptWorldInvariant spec machine next valid present

theorem branchAlternatives_receipts_valid
    (machine : Machine Origin Local Resume Rule Value StableFault RetryableFault Effect)
    (base : World Origin Rule Value StableFault RetryableFault Effect)
    (valid : base.receipts.Valid)
    (cell : CellId) (record : CellRecord Origin Value StableFault) (owner : EvaluatorId)
    (stack : List (Frame Resume)) (index : Nat) (alternatives : List (Rule × Local))
    (candidate : Machine Origin Local Resume Rule Value StableFault RetryableFault Effect)
    (present : candidate ∈ branchAlternatives machine base cell record owner stack index alternatives) :
    candidate.world.receipts.Valid := by
  obtain ⟨_, _, _, rfl⟩ := mem_branchAlternatives present
  exact ReceiptGraph.append_valid _ (ReceiptGraph.append_valid _ valid _ _) _ _

/-- Every actual reference instruction preserves receipt identity, temporal
predecessors and allocator freshness, including alternatives and retries. -/
theorem step_receipts_valid
    (spec : Spec Origin Local Resume Rule Value StableFault RetryableFault Effect)
    (machine next : Machine Origin Local Resume Rule Value StableFault RetryableFault Effect)
    (valid : machine.world.receipts.Valid) (present : next ∈ step spec machine) :
    next.world.receipts.Valid :=
  step_preserves_world receiptWorldInvariant spec machine next valid present

theorem Steps.receipts_valid
    (spec : Spec Origin Local Resume Rule Value StableFault RetryableFault Effect)
    {initial final : Machine Origin Local Resume Rule Value StableFault RetryableFault Effect}
    {length : Nat} (execution : Steps spec length initial final)
    (valid : initial.world.receipts.Valid) : final.world.receipts.Valid :=
  Steps.preserves_world receiptWorldInvariant spec execution valid

theorem advance_receipts_valid
    (spec : Spec Origin Local Resume Rule Value StableFault RetryableFault Effect)
    (machine next : Machine Origin Local Resume Rule Value StableFault RetryableFault Effect)
    (valid : machine.world.receipts.Valid) (present : next ∈ advance spec machine) :
    next.world.receipts.Valid :=
  advance_preserves_world receiptWorldInvariant spec machine next valid present

theorem runFrontier_receipts_valid
    (spec : Spec Origin Local Resume Rule Value StableFault RetryableFault Effect)
    (fuel : Nat)
    (states : List (Machine Origin Local Resume Rule Value StableFault RetryableFault Effect))
    (valid : ∀ state ∈ states, state.world.receipts.Valid)
    (next : Machine Origin Local Resume Rule Value StableFault RetryableFault Effect)
    (present : next ∈ runFrontier spec fuel states) : next.world.receipts.Valid :=
  runFrontier_preserves_world receiptWorldInvariant spec fuel states valid next present

theorem World.allocate?_heap_recorded
    (world next : World Origin Rule Value StableFault RetryableFault Effect)
    (valid : world.heap.Recorded) (origin : Origin) (generation : Nat) (cell : CellId)
    (allocated : world.allocate? origin generation = some (next, cell)) :
    next.heap.Recorded := by
  obtain ⟨_, _, hHeap, rfl⟩ := World.allocate?_eq_some allocated
  exact Heap.allocate?_recorded _ _ valid _ _ hHeap

theorem heapRecordedWorldInvariant : WorldInstructionInvariant
    (fun world : World Origin Rule Value StableFault RetryableFault Effect =>
      world.heap.Recorded) :=
  { fork _ _ valid := valid
    nextEvaluator _ valid := valid
    record _ _ valid _ := valid
    cache _ _ _ _ valid found := Heap.setKnownCache_recorded _ valid _ _ found _
    allocate world next origin generation cell valid success :=
      World.allocate?_heap_recorded world next valid origin generation cell success }

theorem branchAlternatives_heap_recorded
    (machine : Machine Origin Local Resume Rule Value StableFault RetryableFault Effect)
    (base : World Origin Rule Value StableFault RetryableFault Effect)
    (valid : base.heap.Recorded)
    (cell : CellId) (record : CellRecord Origin Value StableFault)
    (found : base.heap.lookup cell = some record) (owner : EvaluatorId)
    (stack : List (Frame Resume)) (index : Nat) (alternatives : List (Rule × Local))
    (candidate : Machine Origin Local Resume Rule Value StableFault RetryableFault Effect)
    (present : candidate ∈ branchAlternatives machine base cell record owner stack index alternatives) :
    candidate.world.heap.Recorded :=
  branchAlternatives_preserves_world heapRecordedWorldInvariant machine base valid
    cell record found owner stack index alternatives candidate present

/-- The finite history determines the heap after every actual instruction.
In particular, cache replacement must use the record actually found in the
same world; an arbitrary record is not a valid ownership witness. -/
theorem step_heap_recorded
    (spec : Spec Origin Local Resume Rule Value StableFault RetryableFault Effect)
    (machine next : Machine Origin Local Resume Rule Value StableFault RetryableFault Effect)
    (valid : machine.world.heap.Recorded) (present : next ∈ step spec machine) :
    next.world.heap.Recorded :=
  step_preserves_world heapRecordedWorldInvariant spec machine next valid present

theorem Steps.heap_recorded
    (spec : Spec Origin Local Resume Rule Value StableFault RetryableFault Effect)
    {initial final : Machine Origin Local Resume Rule Value StableFault RetryableFault Effect}
    {length : Nat} (execution : Steps spec length initial final)
    (valid : initial.world.heap.Recorded) : final.world.heap.Recorded :=
  Steps.preserves_world heapRecordedWorldInvariant spec execution valid

end Dynamics

namespace ReceiptGraph.Controls

abbrev Graph := ReceiptGraph Unit Unit Nat Unit Unit Unit
def sharedStart : Graph := ((ReceiptGraph.empty : Graph).append [] (.effect ())).1
def left : Graph := (sharedStart.append [0] (.effect ())).1
def right : Graph := (sharedStart.append [1] (.effect ())).1

/-- Equal event payloads remain distinct after a fork, while the inherited
occurrence and its predecessor identity remain shared. -/
theorem sibling_projections_keep_inherited_occurrence :
    left.toCausalReceipt.flattenedSupport = [⟨[], 0⟩, ⟨[0], 1⟩] ∧
    right.toCausalReceipt.flattenedSupport = [⟨[], 0⟩, ⟨[1], 1⟩] ∧
    left.toCausalReceipt.causes? ⟨[0], 1⟩ = some [⟨[], 0⟩] ∧
    right.toCausalReceipt.causes? ⟨[1], 1⟩ = some [⟨[], 0⟩] := by
  decide

theorem sibling_projections_check :
    left.toCausalReceipt.check [] = true ∧ right.toCausalReceipt.check [] = true := by
  decide

/-- Resetting the serial allocator at the same branch reuses a physical
identity. The shared structural checker detects this actual append fault. -/
theorem reset_allocator_rejected :
    (({ sharedStart with nextSerial := 0 } : Graph).append [] (.effect ())).1.toCausalReceipt.check [] =
      false := by
  decide

theorem missing_native_parent_rejected :
    (({ sharedStart with roots := [⟨[], 9⟩] } : Graph).append [] (.effect ())).1.toCausalReceipt.check [] =
      false := by
  decide

end ReceiptGraph.Controls

/-! ## Positive and negative boundary examples -/

example :
    ({ lineage := 4, birth := [0], slot := 2, generation := 0 } : CellId) ≠
      { lineage := 4, birth := [1], slot := 2, generation := 0 } := by
  decide

/-- A resampled generation is not the cell it was sampled from. -/
example :
    ({ lineage := 4, birth := [], slot := 2, generation := 0 } : CellId) ≠
      { lineage := 4, birth := [], slot := 3, generation := 1 } := by
  decide

end Mettapedia.Machines.BranchLocalNeed.NeedReference
