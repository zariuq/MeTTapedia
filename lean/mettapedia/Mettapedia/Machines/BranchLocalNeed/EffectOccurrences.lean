module

public import Mettapedia.GSLT.Distinction.FrontierOccurrences
public import Mettapedia.Machines.BranchLocalNeed.LocalStepFrontier

/-!
# Physical effect occurrences in the branch-local need machine

Events emitted before a fork are visible in every surviving child.
A branch-local receipt keeps its original identifier. Compare the union
of the visible identifiers with a separate observation of the machine's
perform actions, including emissions before faults and pauses.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Machines.BranchLocalNeed.EffectOccurrences

open NeedReference NeedLocalSteps Mettapedia.GSLT.Distinction.FrontierOccurrences

variable {O L K R V F U E : Type*}

local notation "M" => Machine O L K R V F U E
local notation "W" => World O R V F U E
local notation "G" => ReceiptGraph O R V F U E

variable (watch : E → Bool)

def ids (graph : G) : List ReceiptId :=
  graph.nodes.reverse.filterMap fun node =>
    match node.payload with
    | .effect e => if watch e then some node.id else none
    | _ => none

def stamp (w : W) : ReceiptId := ⟨w.path,w.receipts.nextSerial⟩

def book : Ledger M ReceiptId where
  past s := ids watch s.world.receipts
  future s := {i | s.world.path <+: i.world ∧ s.world.receipts.nextSerial ≤ i.serial}

variable (ext : Extension O L K R V F U E)

/-- This reads control and the applicable rule, not the successor
receipts. A local step intercepts a running state before the action. -/
def issuedAt (s : M) : List ReceiptId :=
  match s.control with
  | .run state _ =>
    match ext.localStep state with
    | some _ => []
    | none =>
      match ext.reference.action state with
      | .perform e _ => if watch e then [stamp s.world] else []
      | _ => []
  | _ => []

theorem initial_valid {s : M} (valid : s.world.receipts.SerialBound) : (book watch).Valid [s] := by
  constructor
  · exact List.pairwise_singleton ..
  · rintro t ht i h old
    have eq := List.mem_singleton.mp ht
    subst t
    simp only [Ledger.archive, List.flatMap_singleton, book, ids, List.mem_filterMap,
      List.mem_reverse] at h
    obtain ⟨node, mem, a⟩ := h
    have bound := valid node mem
    split at a <;> try contradiction
    split at a <;> try contradiction
    cases Option.some.inj a
    exact Nat.not_lt_of_ge old.2 bound

private theorem quiet {a b : M}
    (path : a.world.path = b.world.path)
    (bound : a.world.receipts.nextSerial ≤ b.world.receipts.nextSerial)
    (record : ids watch b.world.receipts = ids watch a.world.receipts) :
    (book watch).Split a [] [b] := by
  refine ⟨List.cons_ne_nil _ _, List.pairwise_singleton .., by simp, List.nodup_nil, ?_, ?_, by simp⟩
  · intro t h
    have eq := List.mem_singleton.mp h
    subst t
    exact record.trans (List.append_nil _).symm
  · intro t h i hi
    have eq := List.mem_singleton.mp h
    subst t
    exact ⟨path.symm ▸ hi.1, le_trans bound hi.2⟩

private theorem quiet_world {a b : M} (eq : b.world = a.world) :
    (book watch).Split a [] [b] := by
  apply quiet <;> rw [eq]

theorem ids_append (g : G) (path : WorldPath) (p : ReceiptPayload O R V F U E) :
    ids watch (g.append path p).1 = ids watch g ++
      match p with
      | .effect e => if watch e then [⟨path,g.nextSerial⟩] else []
      | _ => [] := by
  cases p <;> simp [ids, ReceiptGraph.append, List.reverse_cons]
  split <;> simp_all

private theorem performing {a b : M} (e : E)
    (eq : b.world = recorded a.world (.effect e)) :
    (book watch).Split a (if watch e then [stamp a.world] else []) [b] := by
  cases h : watch e with
  | false =>
    apply quiet
    · rw [eq]; rfl
    · rw [eq]; exact Nat.le_succ _
    · rw [eq]; simp [recorded, World.record, ids_append, h]
  | true =>
    refine ⟨List.cons_ne_nil _ _, List.pairwise_singleton .., ?_, List.nodup_singleton _, ?_, ?_, ?_⟩
    · intro i hi
      rw [List.mem_singleton.mp hi]
      exact ⟨List.prefix_refl _, le_rfl⟩
    · intro t ht
      change ids watch t.world.receipts = _
      rw [List.mem_singleton.mp ht, eq]
      simp only [recorded, World.record, ids_append, h, ite_true]
      rfl
    · intro t ht
      rw [List.mem_singleton.mp ht]
      intro i hi
      change _ ∧ b.world.receipts.nextSerial ≤ _ at hi
      rw [eq] at hi
      exact ⟨hi.1, le_trans (Nat.le_succ _) hi.2⟩
    · intro t ht i hi
      rw [List.mem_singleton.mp ht, List.mem_singleton.mp hi]
      intro into
      change _ ∧ b.world.receipts.nextSerial ≤ _ at into
      rw [eq] at into
      exact Nat.not_succ_le_self _ into.2

section Fork

private theorem branch_index (s : M) (w : W) (cell : CellId) (entry : CellRecord O V F)
    (owner : EvaluatorId) (stack : List (Frame K))
    (i : ℕ) (xs : List (R × L)) {t : M}
    (ht : t ∈ branchAlternatives s w cell entry owner stack i xs) :
    ∃ j, i ≤ j ∧ t.world.path = w.path ++ [j] ∧
      t.world.receipts.nextSerial = w.receipts.nextSerial + 2 ∧
      ids watch t.world.receipts = ids watch w.receipts := by
  induction xs generalizing i with
  | nil => cases ht
  | cons x xs ih =>
    obtain ⟨rule,state⟩ := x
    rw [branchAlternatives, List.mem_cons] at ht
    rcases ht with rfl | next
    · exact ⟨i, le_rfl, rfl, rfl, by
        simp only [finished, recorded, World.record, World.setKnownCache, World.fork,
          ids_append, List.append_nil]⟩
    obtain ⟨j, hj, eq⟩ := ih _ next
    exact ⟨j, le_trans (Nat.le_succ _) hj, eq⟩

private theorem divergence (path a : WorldPath) (i j : ℕ) (left : path ++ [i] <+: a)
    (right : path ++ [j] <+: a) : i = j := by
  obtain ⟨xs, eq⟩ := left
  obtain ⟨ys, eq'⟩ := right
  have same := eq.trans eq'.symm
  simp only [List.append_assoc, List.singleton_append, List.append_cancel_left_eq, List.cons.injEq] at same
  exact same.1

private theorem branches_disjoint (s : M) (w : W) (cell : CellId) (entry : CellRecord O V F)
    (owner : EvaluatorId) (stack : List (Frame K))
    (i : ℕ) (xs : List (R × L)) :
    (branchAlternatives s w cell entry owner stack i xs).Pairwise (book watch).Apart := by
  induction xs generalizing i with
  | nil => exact List.Pairwise.nil
  | cons x xs ih =>
    obtain ⟨rule,state⟩ := x
    rw [branchAlternatives, List.pairwise_cons]
    refine ⟨?_, ih _⟩
    intro t ht
    obtain ⟨j, hj, eq, _⟩ := branch_index watch s w cell entry owner stack (i+1) xs ht
    apply Set.disjoint_left.mpr
    intro e left right
    have right' : t.world.path <+: e.world := right.1
    rw [eq] at right'
    exact Nat.ne_of_lt hj (divergence w.path e.world i j left.1 right')

private theorem fork_split (s : M) (w : W) (cell : CellId) (entry : CellRecord O V F)
    (owner : EvaluatorId) (stack : List (Frame K))
    (xs : List (R × L)) (live : xs ≠ [])
    (path : w.path = s.world.path) (past : w.receipts = s.world.receipts) :
    (book watch).Split s [] (branchAlternatives s w cell entry owner stack 0 xs) := by
  refine ⟨?_, branches_disjoint .., by simp, List.nodup_nil, ?_, ?_, by simp⟩
  · intro eq
    have h := congrArg List.length eq
    rw [branchAlternatives_length, List.length_nil] at h
    exact live (List.length_eq_zero_iff.mp h)
  · intro t h
    obtain ⟨_,_,_,_,hist⟩ := branch_index watch s w cell entry owner stack 0 xs h
    simpa only [book, List.append_nil, past] using hist
  · intro t h
    obtain ⟨j,_,ep,es,_⟩ := branch_index watch s w cell entry owner stack 0 xs h
    intro i hi
    have ext : t.world.path <+: i.world := hi.1
    have bound : t.world.receipts.nextSerial ≤ i.serial := hi.2
    rw [ep, path] at ext
    rw [es, past] at bound
    exact ⟨(List.prefix_append _ [j]).trans ext, le_trans (Nat.le_add_right _ _) bound⟩

end Fork

private theorem force_case (s : M) (cell : CellId) (stack : List (Frame K))
    (control : s.control = .force cell stack) :
    (book watch).Split s (issuedAt watch ext s) (NeedLocalSteps.advance ext s) := by
  simp only [issuedAt, NeedLocalSteps.advance, NeedLocalSteps.step, NeedReference.step, control]
  cases s.world.heap.lookup cell
  case' some entry =>
    simp only
    cases entry.cache
    case' suspended =>
      simp only
      cases ext.reference.alternatives entry.origin
      case cons x xs =>
        obtain ⟨rule,state⟩ := x
        exact fork_split watch s {s.world with nextEvaluator := s.world.nextEvaluator + 1}
          cell entry s.world.nextEvaluator stack ((rule,state) :: xs) (by simp) rfl rfl
  all_goals
    apply quiet
    · rfl
    · simp [finished, retryMachine, recorded, World.record, ReceiptGraph.append, Nat.add_assoc]
    · simp [finished, retryMachine, recorded, World.record, ids_append]

private theorem returned_case (s : M) (outcome : Produced V F U) (stack : List (Frame K))
    (control : s.control = .returned outcome stack) :
    (book watch).Split s (issuedAt watch ext s) (NeedLocalSteps.advance ext s) := by
  simp only [issuedAt, NeedLocalSteps.advance, NeedLocalSteps.step, NeedReference.step, control]
  cases stack
  case' cons f rest =>
    cases f
    case' commit cell owner =>
      simp only
      cases s.world.heap.lookup cell
      case' some entry =>
        simp only
        cases entry.cache
        case' evaluating actual =>
          simp only
          by_cases own : actual = owner
          case' pos =>
            simp only [own, dite_true]
            cases outcome
          case' neg => simp only [own, dite_false]
  all_goals
    apply quiet
    · rfl
    · first | exact Nat.le_refl _ | exact Nat.le_succ _
    · first | rfl | simp [finished, retryMachine, recorded, World.record, World.setKnownCache, ids_append]

private theorem run_case (s : M) (state : L) (stack : List (Frame K))
    (control : s.control = .run state stack) :
    (book watch).Split s (issuedAt watch ext s) (NeedLocalSteps.advance ext s) := by
  simp only [issuedAt, NeedLocalSteps.advance, NeedLocalSteps.step, NeedReference.step, control]
  cases ext.localStep state
  case some => exact quiet_world watch rfl
  case' none =>
    simp only
    cases ext.reference.action state
    case perform e next => exact performing watch e rfl
    case' allocate origin token =>
      simp only
      cases h : s.world.allocate? origin with
      | none =>
        apply quiet
        · rfl
        · exact Nat.le_succ _
        · simp [finished, retryMachine, recorded, World.record, ids_append]
      | some pair =>
        obtain ⟨w, cell⟩ := pair
        obtain ⟨hp, _, hg⟩ := World.allocate?_metadata h
        apply quiet
        · exact hp.symm
        · change _ ≤ w.receipts.nextSerial
          rw [hg]
          exact Nat.le_succ _
        · change ids watch w.receipts = _
          rw [hg]
          simp [ids_append]
    case' resample source token =>
      simp only
      cases s.world.heap.lookup source
      case' some entry =>
        simp only
        cases h : s.world.allocate? entry.origin (source.generation + 1)
        case some pair =>
          obtain ⟨w, cell⟩ := pair
          obtain ⟨hp, _, hg⟩ := World.allocate?_metadata h
          apply quiet
          · exact hp.symm
          · change _ ≤ w.receipts.nextSerial + 1
            rw [hg]
            exact Nat.le_add_right _ 2
          · simp [finished, recorded, World.record, ids_append, hg]
  all_goals
    apply quiet
    · rfl
    · first | exact Nat.le_refl _ | exact Nat.le_succ _
    · first | rfl | simp [finished, retryMachine, recorded, World.record, ids_append]

theorem split_step (s : M) :
    (book watch).Split s (issuedAt watch ext s) (NeedLocalSteps.advance ext s) := by
  cases h : s.control with
  | run state stack => exact run_case watch ext s state stack h
  | force cell stack => exact force_case watch ext s cell stack h
  | returned outcome stack => exact returned_case watch ext s outcome stack h
  | halted outcome =>
    simp only [issuedAt, NeedLocalSteps.advance, NeedLocalSteps.step, NeedReference.step, h]
    exact quiet_world watch rfl

def stage : Ledger.Stage (book (O := O) (R := R) (V := V) (L := L)
    (K := K) (U := U) (F := F) watch) where
  system := ordered ext
  emit := issuedAt watch ext
  inert := ordered_inert ext
  localLaw s := by rw [ordered_advance]; exact split_step watch ext s

abbrev trace (fuel : ℕ) (xs : List M) :=
  Ledger.trace (List.replicate fuel (stage watch ext)) xs

def visible (xs : List M) : Finset ReceiptId :=
  ((book watch).archive xs).toFinset

theorem resume_eq (fuel : ℕ) (xs : List M) :
    Ledger.resume (List.replicate fuel (stage watch ext)) xs = runFrontier ext fuel xs :=
  (Ledger.resume_replicate (stage watch ext) ..).trans (ordered_run ext fuel xs)

theorem count (fuel : ℕ) {xs : List M} (ok : (book watch).Valid xs) :
    (visible watch (runFrontier ext fuel xs)).card =
      (visible watch xs).card + (trace watch ext fuel xs).length := by
  rw [← resume_eq watch]
  exact Ledger.count _ ok

theorem archive_same {xs ys : List M} (h : xs.map Machine.world = ys.map Machine.world) :
    (book watch).archive xs = (book watch).archive ys := by
  have eq := congrArg (List.flatMap fun w : W => ids watch w.receipts) h
  simpa only [List.flatMap_map,book,Ledger.archive,Function.comp_def] using eq

theorem valid_same {xs ys : List M} (h : xs.map Machine.world = ys.map Machine.world)
    (ok : (book watch).Valid xs) : (book watch).Valid ys := by
  let R (w z : W) := Disjoint
    {i : ReceiptId | w.path <+: i.world ∧ w.receipts.nextSerial ≤ i.serial}
    {i : ReceiptId | z.path <+: i.world ∧ z.receipts.nextSerial ≤ i.serial}
  constructor
  · have pair : (xs.map Machine.world).Pairwise R := List.pairwise_map.mpr ok.separate
    rw [h,List.pairwise_map] at pair
    exact pair
  intro y mem e old
  rw [← archive_same watch h] at old
  have entry := List.mem_map_of_mem (f := Machine.world) mem
  rw [← h] at entry
  obtain ⟨x,hit,eq⟩ := List.mem_map.mp entry
  simpa only [book, eq] using ok.old x hit e old

/-- Replacing unfinished code need not invalidate charges. Keep
the ordered list of worlds, even when both the control state and
the implementation of primitives change. This says nothing about
the equality of old and new programs' results. -/
theorem reconfigured (next : Extension O L K R V F U E) (m n : ℕ)
    {xs ys : List M} (ok : (book watch).Valid xs)
    (same : (runFrontier ext m xs).map Machine.world = ys.map Machine.world) :
    (trace watch ext m xs ++ trace watch next n ys).Nodup ∧
      (visible watch (runFrontier next n ys)).card =
        (visible watch xs).card + (trace watch ext m xs).length +
          (trace watch next n ys).length := by
  let l := List.replicate m (stage watch ext)
  let r := List.replicate n (stage watch next)
  have old := Ledger.resume_valid l ok
  have reached : Ledger.resume l xs = runFrontier ext m xs := resume_eq watch ext m xs
  rw [reached] at old
  have new := valid_same watch same old
  constructor
  · rw [List.nodup_append]
    refine ⟨Ledger.trace_nodup l ok,Ledger.trace_nodup r new,?_⟩
    rintro e he _ hf rfl
    apply Ledger.trace_fresh r new _ hf
    rw [← archive_same watch same,← reached,Ledger.mem_resume]
    exact .inr he
  rw [count watch next n new,← count watch ext m ok]
  exact congrArg (fun l : List ReceiptId => l.toFinset.card + _) (archive_same watch same).symm

/-- Pre-existing shared prefixes do not get charged again, even if
the later local-control policy or service is changed. -/
theorem resumed (next : Extension O L K R V F U E) (m n : ℕ)
    {xs : List M} (ok : (book watch).Valid xs) :
    let cut := runFrontier ext m xs
    (trace watch ext m xs ++ trace watch next n cut).Nodup ∧
      (visible watch (runFrontier next n cut)).card =
        (visible watch xs).card + (trace watch ext m xs).length +
          (trace watch next n cut).length :=
  reconfigured watch ext next m n ok rfl

namespace Controls

open NeedLocalSteps.Examples

def takeAll (_ : Unit) := true

/-- Perform once, force an allocation with two identical alternatives,
then perform once inside each. -/
def branches : ExampleExtension where
  localStep _ := none
  reference := { reference with
    alternatives := fun _ => [((), 2), ((), 2)]
    action := fun n => match n with
      | 0 => .perform () 1
      | 1 => .allocate () ()
      | 2 => .perform () 3
      | 4 => .demand (world.freshCell 0) ()
      | _ => .done (.value n)
    afterDemand := fun _ _ => 5
    afterAllocation := fun _ _ => 4 }

theorem pause : (trace takeAll branches 1 [initial]).length = 1 ∧
    answers branches 1 initial = [] := by decide +kernel

theorem fork_counts :
    (trace takeAll branches 10 [initial]).length = 3 ∧
    (visible takeAll (runFrontier branches 10 [initial])).card = 3 ∧
    ((book takeAll).archive (runFrontier branches 10 [initial])).length = 4 ∧
    answers branches 10 initial = [.value 5,.value 5] := by decide +kernel

theorem copied :
    (trace takeAll branches 1 [initial,initial]).length = 2 ∧
    (visible takeAll (runFrontier branches 1 [initial,initial])).card = 1 ∧
    ¬ (book takeAll).Valid [initial,initial] := by
  refine ⟨by decide +kernel, by decide +kernel, ?_⟩
  exact (Ledger.illicit_copy (stage takeAll branches) initial (stamp initial.world)
    (List.mem_singleton_self _)).1

end Controls

end Mettapedia.Machines.BranchLocalNeed.EffectOccurrences
