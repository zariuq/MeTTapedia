module

public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.Step.Interface
public import Mettapedia.Machines.BranchLocalNeed.LocalSteps

/-!
# The local resource of a branch-local need cell

A force acquires a suspended cell; only its evaluator may give it back.
A value or stable fault is read without consuming it. The rule concerns
one chosen cell, not a purported encoding of an entire machine as a token.
The frame and its equations are parameters; an update cannot discharge a
guard on the surrounding computation. Origins and answers may be closures.
-/

@[expose] public section
set_option autoImplicit false

namespace Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.NeedCell

open Mettapedia.Machines.BranchLocalNeed NeedReference NeedCacheLaws
open MeTTaCalculus.OccurrenceCommits (Enabled fire)
open Interface

variable {Origin Value Fault : Type}
abbrev Slot (O V F : Type) := Option (CellRecord O V F)

inductive Phase where
  | sleeping
  | running (owner : EvaluatorId)
  | done
  deriving DecidableEq

def phase : Cache Value Fault → Phase
  | .suspended => .sleeping
  | .evaluating owner => .running owner
  | .value _ | .stableFault _ => .done

def present : Slot Origin Value Fault → Finset Phase
  | none => ∅
  | some r => {phase r.cache}

/-- A return proposes an evaluator identity; the *resource*, not
the constructor of the proposal, checks that identity. -/
inductive Action : Slot Origin Value Fault → Type where
  | idle (s) : Action s
  | allocate (origin : Origin) : Action none
  | claim (origin : Origin) (owner : EvaluatorId) : Action (some ⟨origin, .suspended⟩)
  | settle (origin : Origin) (actual owner : EvaluatorId)
      (answer : Produced Value Fault Unit) : Action (some ⟨origin, .evaluating actual⟩)
  | read (r : CellRecord Origin Value Fault) (finished : Cache.Completed r.cache) : Action (some r)

variable {s : Slot Origin Value Fault}

def returned : Produced Value Fault Unit → Cache Value Fault
  | .value v => .value v
  | .stableFault f => .stableFault f
  | .retryableFault _ => .suspended

def Action.next : Action s → Slot Origin Value Fault
  | .idle old => old
  | .allocate o => some ⟨o, .suspended⟩
  | .claim o n => some ⟨o, .evaluating n⟩
  | .settle o _ _ a => some ⟨o, returned a⟩
  | .read r _ => some r

def Action.select : Action s → Selection Phase
  | .idle _ => ⟨[], [], []⟩
  | .allocate _ => ⟨[], [], [.sleeping]⟩
  | .claim _ n => ⟨[.sleeping], [], [.running n]⟩
  | .settle _ _ n a => ⟨[.running n], [], [phase (returned a)]⟩
  | .read r _ => ⟨[], [phase r.cache], []⟩

def Active (a : Action s) : Prop :=
  Enabled (fun _ => ()) (present s) (a.select.commit (T := Unit))

theorem owner_exact (o : Origin) (n k : Nat) (a : Produced Value Fault Unit) :
    Active (.settle o n k a) ↔ k = n := by
  constructor
  · intro h
    have mem := h.taken_subset (show Phase.running k ∈
        ((Action.select (.settle o n k a)).commit (T := Unit)).taken from by
          simp [Action.select, Selection.commit])
    simpa [present, phase] using mem
  · rintro rfl
    cases a <;> constructor <;> simp [present, phase, Action.select, Selection.commit, returned]

theorem balance (a : Action s) (h : Active a) :
    present a.next = fire (present s) (a.select.commit (T := Unit)) := by
  cases a with
  | settle o n k out =>
    obtain rfl := (owner_exact o n k out).mp h
    cases out <;> simp [Action.next, present, fire, Action.select, Selection.commit, phase, returned]
  | _ => simp [Action.next, present, fire, Action.select, Selection.commit, phase]

/-- At the cell projection the independent reference classification is
both necessary and sufficient. No converse to global schedulability is implied. -/
theorem local_iff {t : Slot Origin Value Fault} :
    (∃ a : Action s, Active a ∧ a.next = t) ↔ HeapCellStep s t := by
  constructor
  · rintro ⟨a, _, rfl⟩
    cases a with
    | idle | read => exact .untouched _
    | allocate o => exact .allocate o
    | claim o n => exact .beginEval o n
    | settle o n k out =>
      cases out with
      | value v => exact .commit o n v
      | stableFault f => exact .commitFault o n f
      | retryableFault _ => exact .reset o n
  · intro movement
    cases movement with
    | untouched =>
      exact ⟨.idle s, by constructor <;> simp [Action.select, Selection.commit], rfl⟩
    | allocate o =>
      exact ⟨.allocate o, by constructor <;> simp [Action.select, Selection.commit, present], rfl⟩
    | beginEval o n =>
      exact ⟨.claim o n, by constructor <;> simp [Action.select, Selection.commit, present, phase], rfl⟩
    | commit o n v =>
      exact ⟨.settle o n n (.value v), (owner_exact ..).mpr rfl, rfl⟩
    | commitFault o n f =>
      exact ⟨.settle o n n (.stableFault f), (owner_exact ..).mpr rfl, rfl⟩
    | reset o n =>
      exact ⟨.settle o n n (.retryableFault (.domain ())), (owner_exact ..).mpr rfl, rfl⟩

universe u v w
variable {Obj : Type u} {Tm : Obj → Type v} {Hom : Obj → Obj → Type w}
  (X : Frames Tm Hom) {Γ : Obj} (K : EquationStore (Tm Γ))

/-- The extension and settlement are stationary at this frame. Only
the selected resource changes, and inconsistent worlds cannot fire. -/
def rules : Step.Standard X Phase (Slot Origin Value Fault) Action where
  frame _ := Γ
  knowledge _ := K
  present := present
  selection := Action.select
  target _ := Γ
  extension _ := X.id Γ
  information _ := K
  transported _ e mem := by simpa only [X.act_id] using mem
  Shapes a := a.select.made.Nodup
  Holds _ _ σ := X.Models σ K
  Admits a := Active a ∧ X.Solvable K
  admits_iff a := by
    have fresh : a.select.made.Nodup := by cases a <;> simp [Action.select]
    exact ⟨fun h => ⟨fresh, h.1, h.2, fun _ _ m => m⟩, fun h => ⟨h.2.1, h.2.2.1⟩⟩
  preparedResult a _ := a.next
  present_preparedResult a p := balance a p.2.1
  preparedSettle _ _ := X.id Γ
  knowledge_preparedResult _ _ := (Frames.applyStore_id (X := X) K).symm

theorem firing_iff {t : Slot Origin Value Fault} :
    (∃ a : Action s, ∃ ok : (rules X K).Admits a, (rules X K).result a ok = t) ↔
      HeapCellStep s t ∧ X.Solvable K := by
  constructor
  · rintro ⟨a, ok, rfl⟩
    exact ⟨local_iff.mp ⟨a, ok.1, rfl⟩, ok.2⟩
  · rintro ⟨move, solved⟩
    obtain ⟨a, h, rfl⟩ := local_iff.mpr move
    exact ⟨a, ⟨h, solved⟩, rfl⟩

/-- No sequence of legal edits, however long, can turn a completed
record back into a producer. -/
theorem immutable {r : CellRecord Origin Value Fault} (done : Cache.Completed r.cache)
    (path : (rules X K).toStep.Run (some r)) : path.last = some r := by
  generalize h : some r = initial at path ⊢
  induction path with
  | nil => rfl
  | cons a ok _ ih =>
    have move := ((firing_iff X K).mp ⟨a, ok, rfl⟩).1
    have result := move.completed_untouched h.symm done
    exact (ih result.symm).trans (result.trans h)

theorem read_completed (r : CellRecord Origin Value Fault) (done : Cache.Completed r.cache)
    (solved : X.Solvable K) : (rules X K).Admits (.read r done) := by
  refine ⟨?_, solved⟩
  constructor <;> simp [Action.select, Selection.commit, present]

theorem stale_owner (o : Origin) (n k : Nat) (different : k ≠ n)
    (result : Produced Value Fault Unit) :
    ¬ (rules X K).Admits (.settle o n k result) :=
  fun allowed => different ((owner_exact ..).mp allowed.1)

theorem retry (o : Origin) (owner : Nat) (reason : RetryReason Unit)
    (solved : X.Solvable K) :
    ∃ h : (rules X K (Value := Value) (Fault := Fault)).Admits
        (.settle o owner owner (.retryableFault reason)),
      (rules X K).result (.settle o owner owner (.retryableFault reason)) h =
        some ⟨o, .suspended⟩ :=
  ⟨⟨(owner_exact ..).mpr rfl, solved⟩, rfl⟩

/-- Publishing at one address, with the other cells as a frame.
This describes current contents, not the administrative update log. -/
def Publishes (before after : CellId → Slot Origin Value Fault) : Prop :=
  ∃ (i : CellId) (a : Action (before i)) (ok : (rules X K).Admits a),
    after = Function.update before i ((rules X K).result a ok)

/-- Joint criterion. For the zero-write case an idle firing can be
placed at any address, even one that has not been allocated. -/
theorem publishes_iff {before after : CellId → Slot Origin Value Fault} :
    Publishes X K before after ↔ X.Solvable K ∧
      (∀ i, HeapCellStep (before i) (after i)) ∧
      (∀ i j, after i ≠ before i → after j ≠ before j → i = j) := by
  constructor
  · rintro ⟨i, a, ok, rfl⟩
    refine ⟨ok.2, ?_, ?_⟩
    · intro j
      by_cases eq : j = i
      · subst j
        rw [Function.update_self]
        exact ((firing_iff X K).mp ⟨a, ok, rfl⟩).1
      · rw [Function.update_of_ne eq]
        exact .untouched _
    · intro j k left right
      have l : j = i := Decidable.byContradiction fun ne => left (Function.update_of_ne ne ..)
      have r : k = i := Decidable.byContradiction fun ne => right (Function.update_of_ne ne ..)
      exact l.trans r.symm
  · rintro ⟨solved, moves, one⟩
    have place (i : CellId) (other : ∀ j, j ≠ i → after j = before j) :
        Publishes X K before after := by
      obtain ⟨a, ok, eq⟩ := (firing_iff X K).mpr ⟨moves i, solved⟩
      refine ⟨i, a, ok, ?_⟩
      rw [eq]
      funext j
      by_cases same : j = i
      · subst j; rw [Function.update_self]
      · rw [Function.update_of_ne same, other j same]
    classical
    by_cases changed : ∃ i, after i ≠ before i
    · obtain ⟨i, diff⟩ := changed
      exact place i fun j ne => Classical.byContradiction fun h => ne (one j i h diff)
    · exact place ⟨0, [], 0, 0⟩ fun j _ => Classical.byContradiction fun h => changed ⟨j, h⟩

theorem two_allocations_are_not_one (o : Origin) (i j : CellId) (diff : i ≠ j) :
    let before : CellId → Slot Origin Value Fault := fun _ => none
    let after := fun k => if k = i ∨ k = j then some ⟨o, Cache.suspended⟩ else before k
    (∀ k, HeapCellStep (before k) (after k)) ∧ ¬ Publishes X K before after := by
  intro before after
  constructor
  · intro k
    unfold after
    split
    · exact .allocate o
    · exact .untouched _
  · intro published
    exact diff ((publishes_iff X K).mp published |>.2.2 i j
      (by simp [after, before]) (by simp [after, before]))

section Paths

variable {Local Resume Rule Retry Effect : Type}
local notation "Config" => Machine Origin Local Resume Rule Value Fault Retry Effect
variable (ext : NeedLocalSteps.Extension Origin Local Resume Rule Value Fault Retry Effect)

/-- A finite frontier contributes exactly its ordered occurrences. Rather
than rebuilding a frontier by taking an independent product of cell moves,
project *each* source alternative at each address. -/
def Tracked (start final : Config) (cell : CellId) : Prop :=
  (∃ path : (rules X K).toStep.Run (start.world.heap.lookup cell),
    path.last = final.world.heap.lookup cell) ∧
  PathExtends start.world.path final.world.path ∧
  (start.world.heap.lookup cell = none → (final.world.heap.lookup cell).isSome →
    PathExtends start.world.path cell.birth)

theorem tracked_self (start : Config) (cell : CellId) : Tracked X K start start cell :=
  ⟨⟨.nil _, rfl⟩, .refl _, fun absent hit => by simp [absent] at hit⟩

theorem tracked_cons {start middle final : Config} (cell : CellId) (solved : X.Solvable K)
    (one : middle ∈ NeedLocalSteps.step ext start)
    (rest : Tracked X K middle final cell) : Tracked X K start final cell := by
  rcases NeedLocalSteps.successor_world_eq_or_reference ext start one with same | step
  · unfold Tracked at rest ⊢
    rw [same] at rest
    exact rest
  · obtain ⟨⟨path, last⟩, later, born⟩ := rest
    have prefixPath := step_path_extends ext.reference _ _ step
    obtain ⟨a, allowed, effect⟩ := (firing_iff X K).mpr
      ⟨step_cellMove ext.reference _ _ step cell, solved⟩
    refine ⟨?_, prefixPath.trans later, ?_⟩
    · revert path
      rw [← effect]
      exact fun path last => ⟨.cons a allowed path, last⟩
    · intro absent hit
      cases h : middle.world.heap.lookup cell with
      | none => exact prefixPath.trans (born h hit)
      | some r =>
        exact ⟨[], by rw [List.append_nil, step_new_cell_birth ext.reference _ _ step absent
          (by simp [h])]⟩

theorem one_publication (solved : X.Solvable K) {m n : Config}
    (next : n ∈ NeedLocalSteps.step ext m) :
    Publishes X K m.world.heap.lookup n.world.heap.lookup := by
  apply (publishes_iff X K).mpr
  rcases NeedLocalSteps.successor_world_eq_or_reference ext m next with same | edge
  · rw [same]
    exact ⟨solved, fun _ => .untouched _, fun _ _ h => (h rfl).elim⟩
  · exact ⟨solved, step_cellMove ext.reference _ _ edge,
      fun _ _ => step_write_unique ext.reference edge⟩

/-- One source branch and one ordered chain of heap updates for all
addresses simultaneously. The same source witnesses the birth and
lineage conditions at every slot. -/
theorem frontier_joint (solved : X.Solvable K)
    (fuel : Nat) (starts : List Config) (final : Config)
    (reached : final ∈ NeedLocalSteps.runFrontier ext fuel starts) :
    ∃ start ∈ starts, Relation.ReflTransGen (Publishes X K)
      start.world.heap.lookup final.world.heap.lookup ∧ ∀ cell, Tracked X K start final cell := by
  induction fuel generalizing starts with
  | zero => exact ⟨final, reached, .refl, tracked_self X K _⟩
  | succ fuel ih =>
    rw [NeedLocalSteps.runFrontier] at reached
    split at reached
    · exact ⟨final, reached, .refl, tracked_self X K _⟩
    · obtain ⟨middle, mem, rest⟩ := ih _ reached
      obtain ⟨start, inside, next⟩ := List.mem_flatMap.mp mem
      refine ⟨start, inside, ?_⟩
      unfold NeedLocalSteps.advance at next
      cases edge : NeedLocalSteps.step ext start with
      | nil =>
        simp [edge] at next
        exact next ▸ rest
      | cons a as =>
        have one : middle ∈ NeedLocalSteps.step ext start := by simpa only [edge] using next
        exact ⟨rest.1.head (one_publication X K ext solved one),
          fun cell => tracked_cons X K ext cell solved one (rest.2 cell)⟩

theorem frontier_tracks (solved : X.Solvable K) (cell : CellId)
    (fuel : Nat) (starts : List Config) (final : Config)
    (reached : final ∈ NeedLocalSteps.runFrontier ext fuel starts) :
    ∃ start ∈ starts, Tracked X K start final cell := by
  obtain ⟨start, mem, _, all⟩ := frontier_joint X K ext solved fuel starts final reached
  exact ⟨start, mem, all cell⟩

theorem no_sibling_leak (solved : X.Solvable K) {cell : CellId} {start final : Config}
    {p : WorldPath} {left right : Nat} (apart : left ≠ right)
    (here : start.world.path = p ++ [right]) (other : PathExtends (p ++ [left]) cell.birth)
    (fresh : start.world.heap.lookup cell = none) (fuel : Nat)
    (reached : final ∈ NeedLocalSteps.runFrontier ext fuel [start]) :
    final.world.heap.lookup cell = none := by
  obtain ⟨first, mem, _, _, birth⟩ := frontier_tracks X K ext solved cell fuel [start] final reached
  obtain rfl := List.mem_singleton.mp mem
  cases h : final.world.heap.lookup cell with
  | none => rfl
  | some _ =>
    obtain ⟨u, hu⟩ := other
    obtain ⟨v, hv⟩ := birth fresh (by simp [h])
    rw [here] at hv
    have equal : p ++ [left] ++ u = p ++ [right] ++ v := hu.symm.trans hv
    simp [List.append_assoc, apart] at equal

/-- Claim the suspended cell at a consistent frame. This fires the
ordinary take and make independently of the provider's branch count. -/
def claimed (o : Origin) (owner : EvaluatorId) (solved : X.Solvable K) :
    Slot Origin Value Fault :=
  (rules X K).result (.claim o owner)
    ⟨by constructor <;> simp [Action.select, Selection.commit, present, phase], solved⟩

/-- An observation which can see work, sibling order, the selected
control, and the complete dependency history as well as the focal slot. -/
def branchView (cell : CellId) (m : Config) :=
  (m.world.path, m.control, m.world.heap.lookup cell, m.work, m.world.receipts)

/-- Select once per occurrence of a rule, retaining the zero-based
choice position even when two alternatives are identical. -/
def choice (solved : X.Solvable K) (m : Config) (cell : CellId)
    (stack : List (Frame Resume)) (o : Origin) (entry : (Rule × Local) × Nat) :=
  let owner := m.world.nextEvaluator
  let path := m.world.path ++ [entry.2]
  let log := (m.world.receipts.append path (.evaluate cell owner)).1
  (path, Control.run (Value := Value) (StableFault := Fault) (RetryableFault := Retry)
    entry.1.2 (.commit cell owner :: stack),
    claimed (Value := Value) (Fault := Fault) X K o owner solved, m.work.bump 1 1 2 0,
    (log.append path (.chooseRule cell entry.1.1)).1)

theorem force_word (solved : X.Solvable K) (m : Config) (cell : CellId)
    (stack : List (Frame Resume)) (o : Origin)
    (control : m.control = .force cell stack)
    (found : m.world.heap.lookup cell = some ⟨o, .suspended⟩)
    (hasRule : ext.reference.alternatives o ≠ []) :
    (NeedLocalSteps.step ext m).map (branchView cell) =
      (ext.reference.alternatives o).zipIdx.map (choice X K solved m cell stack o) := by
  let owner := m.world.nextEvaluator
  let base := {m.world with nextEvaluator := owner + 1}
  have word (choices : List (Rule × Local)) (start : Nat) :
      (branchAlternatives m base cell ⟨o, .suspended⟩ owner stack start choices).map
        (branchView cell) =
      (choices.zipIdx start).map (choice X K solved m cell stack o) := by
    induction choices generalizing start with
    | nil => rfl
    | cons hd tl ih =>
      rcases hd with ⟨rule, state⟩
      rw [branchAlternatives, List.map_cons, List.zipIdx_cons, List.map_cons, ih]
      congr 1
      simp only [branchView, finished, recorded, World.record, World.setKnownCache,
        World.fork, Heap.setKnownCache_lookup_same]
      rfl
  rw [NeedLocalSteps.step_force ext m control]
  simp only [NeedReference.step, control, found]
  cases h : ext.reference.alternatives o with
  | nil => exact (hasRule h).elim
  | cons a rest => exact word (a :: rest) 0

end Paths

end Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.NeedCell
