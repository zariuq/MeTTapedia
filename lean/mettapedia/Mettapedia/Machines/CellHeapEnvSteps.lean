import Mettapedia.Machines.CellHeapEnvironment

/-!
# Local transition simulation: cells versus a finite environment

The two machines advance by different means: one writes a representative
and trails its old payload, while the other substitutes over a finite map.
A representation-preserving write such as path compression does not change
the reference environment. Refusing a non-representative write is a local
transition precondition, not MeTTa's failure or error policy.
-/

set_option autoImplicit false

namespace Mettapedia.Machines.CellHeapEnvSteps

open OrderedCellHeap CellHeapTrail CellHeapEnvironment

universe u
variable {Term : Type u}

theorem denotes_self_iff {heap : Heap Term} (slot : Nat) :
    Denotes heap slot (.openClass slot) ↔ heap.read slot = some .free := by
  constructor
  · rintro ⟨representative, _, observed⟩
    cases stored : heap.read representative with
    | none => simp [terminal, stored] at observed
    | some cell =>
      cases cell with
      | free =>
        have atSelf : representative = slot := by simpa [terminal, stored] using observed
        exact atSelf ▸ stored
      | «alias» target => simp [terminal, stored] at observed
      | value payload => simp [terminal, stored] at observed
  · intro stored
    exact ⟨slot, .free stored, by simp [terminal, stored]⟩

def heapFree (heap : Heap Term) (slot : Nat) : Bool :=
  match heap.read slot with
  | some .free => true
  | _ => false

def envFree (env : FiniteEnv Term) (slot : Nat) : Bool :=
  match env[slot]? with
  | some (.openClass root) => root == slot
  | _ => false

theorem heapFree_iff (heap : Heap Term) (slot : Nat) : heapFree heap slot = true ↔ heap.read slot = some .free := by
  cases stored : heap.read slot with
  | none => simp [heapFree, stored]
  | some cell => cases cell <;> simp [heapFree, stored]

theorem envFree_iff (env : FiniteEnv Term) (slot : Nat) : envFree env slot = true ↔ env[slot]? = some (.openClass slot) := by
  cases found : env[slot]? with
  | none => simp [envFree, found]
  | some value => cases value <;> simp [envFree, found]

theorem same_free_test {heap : Heap Term} {env : FiniteEnv Term} (related : Represents heap env) (slot : Nat) :
    heapFree heap slot = envFree env slot := by
  apply Bool.eq_iff_iff.mpr
  rw [heapFree_iff, envFree_iff, related.read, denotes_self_iff]

private theorem allocate_decreases {heap : Heap Term} (ordered : Backwards heap) : Backwards heap.allocate := by
  intro source target ref
  have inside := heap.allocate.read_bound ref
  change source < heap.top + 1 at inside
  by_cases prior : source < heap.top
  · exact ordered source target ((heap.allocate_preserves prior).symm.trans ref)
  · have newest : source = heap.top := by omega
    subst source
    rw [Edge, heap.allocate_at_end] at ref
    cases ref

private theorem write_value_decreases {heap : Heap Term} (ordered : Backwards heap) {slot : Nat}
    (within : slot < heap.top) (value : Term) : Backwards (heap.write slot (.value value)) := by
  intro source target ref
  by_cases modified : source = slot
  · subst source
    rw [Edge, heap.read_write_same within] at ref
    cases ref
  · exact ordered source target ((heap.read_write_other _ modified).symm.trans ref)

private theorem compress_decreases {machine : Machine Term} (ordered : Backwards machine.heap)
    (source : Nat) : Backwards (machine.compress source).heap := by
  unfold Machine.compress
  split
  · rename_i direct stored
    split
    · exact ordered
    · rename_i representative reached
      split
      · exact ordered
      · simp only [Machine.write, stored]
        have lower := Resolves.root_lt_of_alias ordered stored (derefFuel_sound reached)
        exact write_backward_alias ordered (machine.heap.read_bound stored) lower
  · exact ordered

def linkRepresentatives (machine : Machine Term) (left right : Nat) : Machine Term :=
  if left < right then machine.write right (.alias left)
  else if right < left then machine.write left (.alias right)
  else machine

private theorem linkRepresentatives_heap (machine : Machine Term) {left right : Nat}
    (first : machine.heap.read left = some .free) (second : machine.heap.read right = some .free) :
    (linkRepresentatives machine left right).heap = bindRepresentatives machine.heap left right := by
  unfold linkRepresentatives bindRepresentatives
  by_cases smaller : left < right
  · simp [smaller, Machine.write, second]
  · by_cases bigger : right < left <;> simp [smaller, bigger, Machine.write, first]

inductive Edit (Term : Type u) where
  | allocate
  | assign (representative : Nat) (value : Term)
  | identify (left right : Nat)
  | compress (slot : Nat)

def Edit.onHeap (machine : Machine Term) : Edit Term → Option (Machine Term)
  | .allocate => some machine.allocate
  | .assign representative value =>
    if heapFree machine.heap representative then some (machine.write representative (.value value)) else none
  | .identify left right =>
    if heapFree machine.heap left && heapFree machine.heap right then some (linkRepresentatives machine left right) else none
  | .compress slot => some (machine.compress slot)

def Edit.onEnv (env : FiniteEnv Term) : Edit Term → Option (FiniteEnv Term)
  | .allocate => some env.extend
  | .assign representative value =>
    if envFree env representative then some (env.replace representative (.bound value)) else none
  | .identify left right =>
    if envFree env left && envFree env right then some (env.union left right) else none
  | .compress _ => some env

def Related (machine : Machine Term) (env : FiniteEnv Term) : Prop :=
  Backwards machine.heap ∧ Represents machine.heap env

/-- An edit succeeds, or declines, on both sides. On success its physical
trail is maintained independently of the abstract substitution. -/
theorem edit_simulates {machine : Machine Term} {env : FiniteEnv Term} (before : Related machine env)
    (edit : Edit Term) : Option.Rel Related (edit.onHeap machine) (edit.onEnv env) := by
  cases edit with
  | allocate => exact .some ⟨allocate_decreases before.1, allocate_refines before.2⟩
  | assign representative value =>
    have sync := same_free_test before.2 representative
    simp only [Edit.onHeap, Edit.onEnv, ← sync]
    by_cases vacant : heapFree machine.heap representative = true
    · simp only [vacant, if_true]
      have free := (heapFree_iff _ _).mp vacant
      have both : Backwards (machine.heap.write representative (.value value)) ∧
          Represents (machine.heap.write representative (.value value))
            (env.replace representative (.bound value)) :=
        ⟨write_value_decreases before.1 (machine.heap.read_bound free) value, bind_value_refines before.2 free value⟩
      exact .some (by simpa only [Related, Machine.write, free] using both)
    · simp only [vacant]
      exact .none
  | identify left right =>
    have sync := same_free_test before.2 left
    have other := same_free_test before.2 right
    simp only [Edit.onHeap, Edit.onEnv, ← sync, ← other]
    by_cases free : (heapFree machine.heap left && heapFree machine.heap right) = true
    · simp only [free, if_true]
      obtain ⟨first, second⟩ := Bool.and_eq_true_iff.mp free
      have one := (heapFree_iff _ _).mp first
      have two := (heapFree_iff _ _).mp second
      have equation := linkRepresentatives_heap machine one two
      have linked : linkFree machine.heap left right = some (linkRepresentatives machine left right).heap := by
        simp [linkFree, one, two, equation]
      exact .some ⟨linked_free_remains_backward before.1 linked, link_free_refines before.2 one two linked⟩
    · simp only [free]
      exact .none
  | compress slot => exact .some ⟨compress_decreases before.1 slot, compress_refines before.2 slot⟩

def editHeap (machine : Machine Term) : List (Edit Term) → Option (Machine Term)
  | [] => some machine
  | edit :: rest => (edit.onHeap machine).bind fun next => editHeap next rest

def editEnv (env : FiniteEnv Term) : List (Edit Term) → Option (FiniteEnv Term)
  | [] => some env
  | edit :: rest => (edit.onEnv env).bind fun next => editEnv next rest

theorem edits_simulate {machine : Machine Term} {env : FiniteEnv Term} (before : Related machine env)
    (edits : List (Edit Term)) : Option.Rel Related (editHeap machine edits) (editEnv env edits) := by
  induction edits generalizing machine env with
  | nil => exact .some before
  | cons edit tail ih =>
    unfold editHeap editEnv
    have paired := edit_simulates before edit
    generalize edit.onHeap machine = reachedHeap at paired ⊢
    generalize edit.onEnv env = reachedEnv at paired ⊢
    cases paired with
    | none => exact .none
    | some paired => exact ih paired

theorem observe_eq_lookup {machine : Machine Term} {env : FiniteEnv Term} (related : Related machine env)
    (slot : Nat) : observe machine.heap slot = env[slot]? := by
  cases known : env[slot]? with
  | some value => exact observe_of_denotes related.1 ((related.2.read slot value).mp known)
  | none =>
    cases seen : observe machine.heap slot with
    | none => rfl
    | some value =>
      have looked := Option.bind_eq_some_iff.mp seen
      obtain ⟨root, ran, ends⟩ := looked
      have impossible := (related.2.read slot value).mpr ⟨root, derefFuel_sound ran, ends⟩
      rw [known] at impossible
      cases impossible

/-- Identical answers to the same ordered batch of reads, with repeated
queries and absent variables retained. The distinction between refusing an
edit and succeeding with no requested reads is also preserved. -/
theorem local_report_eq {machine : Machine Term} {env : FiniteEnv Term} (before : Related machine env)
    (edits : List (Edit Term)) (requests : List Nat) :
    (editHeap machine edits).map (fun after => requests.map (observe after.heap)) =
      (editEnv env edits).map (fun after => requests.map fun slot => after[slot]?) := by
  have paired := edits_simulate before edits
  generalize editHeap machine edits = reachedHeap at paired ⊢
  generalize editEnv env edits = reachedEnv at paired ⊢
  cases paired with
  | none => rfl
  | some paired =>
    apply congrArg some
    exact List.map_congr_left fun slot _ => observe_eq_lookup paired slot

namespace Examples

def emptyMachine : Machine Nat := ⟨Heap.empty, []⟩

theorem empty_related : Related emptyMachine [] := by
  have oriented : Backwards emptyMachine.heap := by intro source target edge; cases edge
  exact ⟨oriented, snapshot_represents oriented⟩

def sequence : List (Edit Nat) :=
  [.allocate, .allocate, .allocate, .identify 1 2, .identify 0 1, .compress 2, .assign 0 9]

theorem links_compression_and_assignment_keep_repeated_readouts :
    (editHeap emptyMachine sequence).map (fun after => [2, 1, 2, 3].map (observe after.heap)) =
      some [some (.bound 9), some (.bound 9), some (.bound 9), none] := by
  rw [local_report_eq empty_related]
  rfl

theorem assigning_a_nonrepresentative_does_not_overwrite_the_logical_map :
    editEnv ([] : FiniteEnv Nat) [.allocate, .allocate, .identify 0 1, .assign 1 7] = none := rfl

end Examples

#print axioms edit_simulates
#print axioms edits_simulate
#print axioms local_report_eq
#print axioms Examples.links_compression_and_assignment_keep_repeated_readouts

end Mettapedia.Machines.CellHeapEnvSteps
