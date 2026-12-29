module

public import Mettapedia.Machines.BranchLocalNeed.DemandCompactness

/-!
# A cell that retries once before providing a stable reply

The producer has two alternatives. The first is a transient fault;
the second emits an event and returns a value. The client retries on
a transient fault and reads the successful cell a second time.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Machines.BranchLocalNeed.DemandOfferControls

open NeedReference DemandOffers

inductive State where
  | start | read (cell : CellId) | transient | emit | ready
  | confirm (cell : CellId) | finish (out : Produced Nat Unit Unit)

inductive Continuation where
  | allocated | first (cell : CellId) | second

abbrev M := Machine Unit State Continuation Bool Nat Unit Unit Unit

def job : Spec Unit State Continuation Bool Nat Unit Unit Unit where
  alternatives _ := [(false, .transient), (true, .emit)]
  action
    | .start => .allocate () .allocated
    | .read c => .demand c (.first c)
    | .transient => .done (.retryableFault (.domain ()))
    | .emit => .perform () .ready
    | .ready => .done (.value 23)
    | .confirm c => .demand c .second
    | .finish out => .done out
  afterAllocation _ c := .read c
  afterDemand
    | .first c, .retryableFault _ => .read c
    | .first c, .value _ => .confirm c
    | _, out => .finish out

def ext := NeedLocalSteps.ofReference job

def start : M :=
  ⟨⟨1, [], Heap.empty, ReceiptGraph.empty, 0, 0⟩, .run .start [], {}⟩

def cell : CellId := ⟨1, [], 0, 0⟩

def later : Policy := fun q =>
  if q.prefixPath.isEmpty then ⟨0, by omega⟩ else ⟨1, by omega⟩

def retry : Policy := fun _ => ⟨0, by omega⟩

def after := walk ext later start

theorem two_attempts :
    Read ext after 2 ⟨cell,[],0⟩ ⟨0, by decide⟩ ∧
    Read ext after 7 ⟨cell,[0],0⟩ ⟨1, by decide⟩ := by
  constructor
  · exact ⟨_, rfl, rfl⟩
  · exact ⟨_, rfl, rfl⟩

/-- No key consisting solely of the cell can prescribe both attempts. -/
theorem one_choice_per_cell_fails :
    ¬ ∃ choose : CellId → Nat, ∀ n q r, Read ext after n q r → choose q.cell = r.val := by
  rintro ⟨choose, implements⟩
  have zero : choose cell = 0 := implements _ _ _ two_attempts.1
  have one : choose cell = 1 := implements _ _ _ two_attempts.2
  exact Nat.zero_ne_one (zero.symm.trans one)

theorem one_value_per_cell :
    settled (after 5) cell = none ∧
    settled (after 11) cell = some ⟨(), .value 23⟩ ∧
    (∀ n, 11 ≤ n → settled (after n) cell = some ⟨(), .value 23⟩) ∧
    haltedOutcome (after 17) = some (.value 23) ∧
    (after 17).world.path = [0,1] := by
  have stored : settled (after 11) cell = some ⟨(), .value 23⟩ := rfl
  exact ⟨rfl, stored, fun n hn => settled_grows ext (walk_path ext later start) hn stored,
    rfl, rfl⟩

def attempt (m : M) (i : Reply ⟨cell,m.world.path,0⟩) : M :=
  enter m cell [.resume (.first cell)] ⟨(), .suspended⟩ i.val
    ([(false, State.transient), (true, State.emit)].get i)

theorem attempt_at (m : M) (control : m.control = .force cell [.resume (.first cell)])
    (found : m.world.heap.lookup cell = some ⟨(), .suspended⟩) :
    offer ext m = .request ⟨cell,m.world.path,0⟩ (attempt m) := by
  rw [offer, control]
  simp only [found]
  rfl

/-- Repeatedly choosing the first occurrence is a legal infinite path.
A retry does not allocate another cell. Each new attempt has a longer
choice address. -/
theorem retry_prefix (w : Policy) (n : ℕ)
    (picks : ∀ q : Site, q.prefixPath.length < n → (w q).val = 0) :
    let m := walk ext w start (2 + 5 * n)
    m.control = .force cell [.resume (.first cell)] ∧
    m.world.heap.lookup cell = some ⟨(), .suspended⟩ ∧
    m.world.path.length = n := by
  induction n with
  | zero => exact ⟨rfl,rfl,rfl⟩
  | succ n ih =>
    rw [Nat.mul_succ, ← Nat.add_assoc]
    obtain ⟨control,found,size⟩ := ih (fun q lt => picks q (Nat.lt_succ_of_lt lt))
    have first :
        walk ext w start (2 + 5 * n + 1) =
          enter (walk ext w start (2 + 5 * n)) cell [.resume (.first cell)]
            ⟨(), .suspended⟩ 0 (false, .transient) := by
      let a : Site := ⟨cell,(walk ext w start (2 + 5*n)).world.path,0⟩
      have atSite : w a = ⟨0, by omega⟩ :=
        Fin.ext (picks a (Nat.lt_succ_of_le size.le))
      rw [walk, attempt_at _ control found, Turn.follow, atSite]
      rfl
    dsimp only
    rw [walk, walk, walk, walk, first]
    generalize walk ext w start (2 + 5 * n) = m at size ⊢
    simp [offer, enter, Turn.follow, ext, job, silent, NeedLocalSteps.advance,
      NeedLocalSteps.step, NeedLocalSteps.ofReference, step, finished, recorded,
      World.setKnownCache, World.record, World.fork, retryMachine, size]

def succeedAfter (n : ℕ) : Policy := fun q =>
  if q.prefixPath.length < n then ⟨0, by omega⟩ else ⟨1, by omega⟩

theorem at_deadline (n : ℕ) :
    let m := walk ext (succeedAfter n) start (2 + 5*n)
    m.control = .force cell [.resume (.first cell)] ∧
    m.world.heap.lookup cell = some ⟨(), .suspended⟩ ∧
    m.world.path.length = n :=
  retry_prefix _ n (by intro q lt; simp [succeedAfter, lt])

theorem finite_wait (n : ℕ) :
    haltedOutcome (walk ext (succeedAfter n) start (2 + 5*n + 10)) = some (.value 23) := by
  obtain ⟨control,found,size⟩ := at_deadline n
  have picked : succeedAfter n ⟨cell,(walk ext (succeedAfter n) start (2+5*n)).world.path,0⟩ =
      ⟨1,by omega⟩ := by
    rw [succeedAfter, ite_eq_right (by simp [size])]
  rw [walk, walk, walk, walk, walk, walk, walk, walk, walk, walk, attempt_at _ control found,
    Turn.follow, picked]
  generalize walk ext (succeedAfter n) start (2 + 5 * n) = m
  simp [attempt, offer, enter, Turn.follow, ext, job, silent, NeedLocalSteps.advance,
    NeedLocalSteps.step, NeedLocalSteps.ofReference, step, finished, recorded,
    World.setKnownCache, World.record, World.fork, haltedOutcome]

open DemandCompactness Filter Topology

theorem limit_policy : Tendsto succeedAfter atTop (𝓝 retry) := by
  apply tendsto_pi_nhds.mpr
  intro q
  apply tendsto_const_nhds.congr'
  filter_upwards [eventually_gt_atTop q.prefixPath.length] with n late
  simp [succeedAfter,late,retry]

theorem infinite_wait (n : ℕ) : isHalted (walk ext retry start n) ≠ true := by
  intro halted
  have late := (retry_prefix retry n (fun _ _ => rfl)).1
  rw [halted_stays ext (show n ≤ 2 + 5*n by omega) halted] at late
  simp [isHalted,late] at halted

/-- Every admitted responder finishes, with the same successful value.
The excluded limit is indistinguishable by any finite observation. -/
theorem no_common_deadline :
    (∀ w ∈ Set.range succeedAfter, ∃ t, haltedOutcome (walk ext w start t) = some (.value 23)) ∧
    ¬ ∃ t, ∀ w ∈ Set.range succeedAfter, isHalted (walk ext w start t) = true := by
  constructor
  · rintro _ ⟨n,rfl⟩
    exact ⟨_, finite_wait n⟩
  · intro bound
    have approaching := mem_closure_of_tendsto limit_policy
      (Eventually.of_forall (fun n => Set.mem_range_self n))
    obtain ⟨n,done⟩ := (uniform_halt_iff ext start _).mp bound retry approaching
    exact infinite_wait n done

end Mettapedia.Machines.BranchLocalNeed.DemandOfferControls
