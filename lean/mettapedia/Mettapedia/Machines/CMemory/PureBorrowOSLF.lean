module

public import Mettapedia.GSLT.Core.ScheduledProgress
public import Mettapedia.Machines.CMemory.PureBorrow

/-!
# Scheduled completion of Pure Borrow programs

One terminating history gives an exact logical step count for every
nonblocking selection of mutative steps. It also bounds the number
of rounds of any policy that groups positive finite paths. The two
semantics can have different sets of successors, since a mutative
step can allocate an arbitrary unused address.

The observation is a terminal pure value and an empty heap. It makes
no claim about the order of writes, the chosen addresses, the shape
of a derivation or the wall time of an execution.
-/

@[expose] public section
set_option autoImplicit false

namespace Mettapedia.Machines.CMemory.PureBorrow.Scheduling

open Mettapedia.GSLT.InevitableObservation
open Mettapedia.Logic.Relation.IndependentNormalization (Normalizes OneStepDiamond)
open _root_.Relation

theorem diamonds : OneStepDiamond HistStep := by
  intro _ a b first second
  by_cases same : a = b
  · exact Or.inl same
  · exact Or.inr (hist_strong_confluence first second same)

theorem historySchedule (T : Ty) : Schedule HistStep MutStep (fun h m => Assoc T m h) where
  enabled := by
    rintro h m linked ⟨t,move⟩
    obtain ⟨u,step,_⟩ := (assoc_bisimulation linked).2 t move
    exact ⟨u,step⟩
  explain := fun _ _ _ linked step => (assoc_bisimulation linked).1 _ step

variable {T : Ty} {e v : Expr} {n : ℕ}

theorem history_path {start : HistConfig} (path : HistStepN n start v) (value : IsVal v) :
    Normalizes HistStep start n v := by
  induction path with
  | zero => exact .stop fun _ => val_no_histStep value
  | succ step _ ih => exact .move step (ih value)

/-- The value is independent of the representation of intermediate
borrowed references. All owned locations have been released. -/
theorem read_value (data : PureDataTy T) (value : IsVal v)
    {m : MutConfig} (linked : Assoc T m v) : m = ⟨Heap.empty, v⟩ := by
  have terminal : IsVal m.expr := by
    obtain ⟨_,_,_,_,_,_,_,hw⟩ := linked
    exact hw.isVal_iff.mpr value
  have result := (assoc_pureData_val_eq data linked terminal).1
  have empty := assoc_terminal_leak_free data.toOwnFree linked terminal
  cases m with
  | mk heap term =>
    change term = v at result
    change heap = Heap.empty at empty
    subst term heap
    rfl

/-- Count a mutative step as one logical move. An implementation may
carry scheduling data in addition to the concrete configuration. -/
theorem exact_steps (typed : HasType [] e T) (data : PureDataTy T)
    (path : HistStepN n (HistConfig.init e) v) (value : IsVal v)
    {Y : Type*} {run : Y → Y → Prop} {rep : MutConfig → Y → Prop}
    (policy : Schedule MutStep run rep) {y : Y} (initial : rep (MutConfig.init e) y) :
    FinishesIn run (rep ⟨Heap.empty, v⟩) n y := by
  apply ((historySchedule T).compose policy).exact
    ⟨_,typed_implies_assoc typed,initial⟩ (finishesIn_of_normalizes diamonds (history_path path value))
  rintro _ _ ⟨m,linked,represents⟩ rfl
  exact read_value data value linked ▸ represents

/-- A scheduled move can stand for any positive number of mutative
steps. Grouping and representation can both depend on the input. -/
theorem bounded_rounds (typed : HasType [] e T) (data : PureDataTy T)
    (path : HistStepN n (HistConfig.init e) v) (value : IsVal v)
    {Y : Type*} {run : Y → Y → Prop} {rep : MutConfig → Y → Prop}
    (policy : Schedule (TransGen MutStep) run rep) {y : Y} (initial : rep (MutConfig.init e) y) :
    Within run (finished run (rep ⟨Heap.empty, v⟩)) n y := by
  have blocks : Schedule (TransGen HistStep) (TransGen MutStep) (fun h m => Assoc T m h) :=
    (historySchedule T).group (by rintro _ ⟨t,step⟩; exact ⟨t,.single step⟩) (fun _ _ block => block)
  apply (blocks.compose policy).bound ⟨_,typed_implies_assoc typed,initial⟩
    (finishesIn_of_normalizes diamonds (history_path path value)).within
  rintro _ _ ⟨m,linked,represents⟩ rfl
  exact read_value data value linked ▸ represents

/-- One history supplies a common budget for the full execution tree
and for all its nonblocking groupings. -/
theorem all_orders (typed : HasType [] e T) (data : PureDataTy T)
    (history : HistSteps (HistConfig.init e) v) (value : IsVal v) :
    ∃ n, FinishesIn MutStep (· = (⟨Heap.empty, v⟩ : MutConfig)) n (MutConfig.init e) ∧
      ∀ (policy : MutConfig → MutConfig → Prop),
        (∀ ⦃m⦄, (∃ t, MutStep m t) → ∃ t, policy m t) →
        (∀ ⦃m t⦄, policy m t → TransGen MutStep m t) →
        Within policy (finished policy (· = (⟨Heap.empty, v⟩ : MutConfig))) n (MutConfig.init e) := by
  obtain ⟨n,path⟩ := history.toStepN
  have run := finishesIn_of_normalizes diamonds (history_path path value)
  have read : ∀ a b, Assoc T b a → a = v → b = ⟨Heap.empty, v⟩ := by
    rintro _ _ h rfl
    exact read_value data value h
  refine ⟨n,(historySchedule T).exact (typed_implies_assoc typed) run read,?_⟩
  intro policy live expands
  exact ((historySchedule T).group live expands).bound (typed_implies_assoc typed) run.within read

/-- A terminating mutative run suffices. Its associated history
provides a witness for the common logical length. -/
theorem of_mutative_run (typed : HasType [] e T) (data : PureDataTy T)
    {m : MutConfig} (run : MutSteps (MutConfig.init e) m) (value : IsVal m.expr) :
    ∃ n, FinishesIn MutStep (· = (⟨Heap.empty, m.expr⟩ : MutConfig)) n (MutConfig.init e) := by
  obtain ⟨h,history,linked⟩ := assoc_preservation_mut (typed_implies_assoc typed) run
  obtain ⟨equal,terminal⟩ := assoc_pureData_val_eq data linked value
  rw [equal]
  obtain ⟨n,exactTime,_⟩ := all_orders typed data history terminal
  exact ⟨n,exactTime⟩

open Mettapedia.Machines.CMemory.PureBorrow.Controls

theorem parallel_writes :
    ∃ n, FinishesIn MutStep (· = (⟨Heap.empty, .pair (.nat 11) (.nat 22)⟩ : MutConfig))
      n (MutConfig.init parSplitProg) := by
  obtain ⟨k,exactTime,_⟩ :=
    all_orders parSplit_wellTyped (.pair .nat .nat) parSplit_hist_steps (.pair (.nat 11) (.nat 22))
  exact ⟨k,exactTime⟩

theorem shared_reads :
    ∃ n, FinishesIn MutStep (· = (⟨Heap.empty, .nat 13⟩ : MutConfig)) n (MutConfig.init shareParProg) := by
  obtain ⟨k,exactTime,_⟩ := all_orders sharePar_wellTyped .nat sharePar_hist_steps (.nat 13)
  exact ⟨k,exactTime⟩

end Mettapedia.Machines.CMemory.PureBorrow.Scheduling
