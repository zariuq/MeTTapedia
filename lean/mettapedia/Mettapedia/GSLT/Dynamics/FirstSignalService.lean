module

public import Mettapedia.GSLT.Dynamics.ObserverPolicies

/-!
# An executable first-signal service

The client sees the archive and a masked specimen as an ordinary pair
of persistent streams. The instrument has only one specimen read. Ask
for that read on the first *relevant* request, then specialize the
remaining client with its answer. In particular no default choice of
address is evaluated on a silent archive.
-/

@[expose] public section
set_option autoImplicit false

namespace Mettapedia.GSLT.Dynamics.FirstSignalService

open Mettapedia.Logic.Metaphysics.Ultrainfinite DecisionTree InteractiveReports
open ObserverAccess ObserverAccess.Archive ObserverPolicies

variable {W : Type}

def mask (s : State) (i : ℕ) : Bool :=
  if (listen (i+1)).run s.1 = some i then s.2 i else false

def view (s : State) := full (s.1, mask s)

theorem present_iff (s : State) (i : ℕ) :
    mask s i = true ↔ First s.1 i ∧ s.2 i = true := by
  simp [mask, listen_iff]

/-- At the first signal, one bit determines every accessible specimen
answer, even for later client requests for unrelated indices. -/
theorem one_cell {s : State} {i : ℕ} (h : First s.1 i) :
    mask s = Function.update emptyTape i (s.2 i) := by
  funext j
  by_cases e : j = i
  · subst j
    simp [mask, listen_iff, h]
  · have no : ¬ First s.1 j :=
      fun hj => e ((hj.value 0).symm.trans (h.value 0))
    rw [Function.update_of_ne e]
    simp [mask, listen_iff, no, emptyTape]

def cached (stored : Stream) (d : DecisionTree W) : DecisionTree W :=
  liftArchive (relay (fun a =>
    match Equiv.natSumNatEquivNat.symm a with
    | .inl i => query i (answer false) (answer true)
    | .inr j => answer (stored j)) d)

theorem run_cached (stored : Stream) (d : DecisionTree W) (s : State) :
    interact consume (cached stored d) s = (s, d.run (full (s.1, stored))) := by
  rw [cached, archive_run, run_relay]
  apply congrArg (fun z => (s, d.run z))
  funext i
  simp only [reports, full, Reports.pool]
  cases Equiv.natSumNatEquivNat.symm i with
  | inl j => cases h : s.1 j <;> simp [h, run]
  | inr j => rfl

def drive : DecisionTree W → DecisionTree W
  | answer w => .answer w
  | query a l r =>
    match Equiv.natSumNatEquivNat.symm a with
    | .inl i => .query (2*i) (drive l) (drive r)
    | .inr j => (liftArchive (listen (j+1))).bind fun seen =>
      if seen = some j then
        .query (2*j+1)
          (cached (Function.update emptyTape j false) l)
          (cached (Function.update emptyTape j true) r)
      else drive l

def relevant (s : State) (a : ℕ) :=
  match Equiv.natSumNatEquivNat.symm a with
  | .inl _ => false
  | .inr j => decide ((listen (j+1)).run s.1 = some j)

def requested (s : State) (d : DecisionTree W) :=
  (d.trace (view s)).any fun e => relevant s e.1

theorem drive_correct (d : DecisionTree W) (s : State) :
    interact consume (drive d) s =
      (if requested s d then (s.1, emptyTape) else s, d.run (view s)) := by
  induction d with
  | answer => simp [drive, requested, trace, interact, run]
  | query a l r hl hr =>
    obtain ⟨index, rfl⟩ := Equiv.natSumNatEquivNat.surjective a
    rw [drive, Equiv.symm_apply_apply]
    cases index with
    | inl i =>
      have read : view s (Equiv.natSumNatEquivNat (.inl i)) = s.1 i := by
        simp only [view, full, Reports.pool, Equiv.symm_apply_apply, Sum.elim_inl]
      cases h : s.1 i <;>
        simp only [interact, read_archive, h, ↓reduceIte, Bool.false_eq_true, hl, hr,
          requested, trace, read, Bool.cond_false, Bool.cond_true, List.any_cons,
          relevant, Equiv.symm_apply_apply, Bool.false_or, run] <;> rfl
    | inr j =>
      have read : view s (Equiv.natSumNatEquivNat (.inr j)) = mask s j := by
        simp only [view, full, Reports.pool, Equiv.symm_apply_apply, Sum.elim_inr]
      rw [interact_bind, archive_run]
      by_cases hit : (listen (j+1)).run s.1 = some j
      · have known := one_cell ((listen_sound _ hit).1)
        cases b : s.2 j <;>
          simp [hit, interact, read_specimen, b, run_cached, requested,
            trace, relevant, run, view, full, Reports.pool, known]
      · have eq : mask s j = false := by simp [mask, hit]
        simp only [hit, ↓reduceIte, hl, requested, trace, read, eq,
          relevant, Equiv.symm_apply_apply, Bool.cond_false, List.any_cons,
          run]
        rfl

def spent (tape : Tape) := tape.filter (fun p => decide (p.1 % 2 = 1))

theorem archive_free (d : DecisionTree W) (s : State) :
    spent (transcript consume (liftArchive d) s) = [] := by
  induction d with
  | answer => rfl
  | query i l r hl hr =>
    unfold spent at *
    cases h : s.1 i <;> simp [liftArchive, transcript, read_archive, h, hl, hr]

theorem cache_free (stored : Stream) (d : DecisionTree W) (s : State) :
    spent (transcript consume (cached stored d) s) = [] := archive_free _ _

theorem spent_append (u v : Tape) : spent (u ++ v) = spent u ++ spent v :=
  List.filter_append u v

theorem spent_even (i : ℕ) (b : Bool) (t : Tape) :
    spent ((2*i,b)::t) = spent t := by simp [spent]

theorem spent_odd (i : ℕ) (b : Bool) (t : Tape) :
    spent ((2*i+1,b)::t) = (2*i+1,b) :: spent t := by simp [spent]

/-- The actual specimen trace is precisely the first relevant read of
the persistent client. This preserves address and reply and bounds the
charge, even when clearing an already empty tape has no visible effect. -/
theorem one_read (d : DecisionTree W) (s : State) :
    spent (transcript consume (drive d) s) =
      ((d.trace (view s)).filter (fun e => relevant s e.1)).take 1 := by
  induction d with
  | answer => rfl
  | query a l r hl hr =>
    obtain ⟨index, rfl⟩ := Equiv.natSumNatEquivNat.surjective a
    rw [drive, Equiv.symm_apply_apply]
    cases index with
    | inl i =>
      have read : view s (Equiv.natSumNatEquivNat (.inl i)) = s.1 i := by
        simp only [view, full, Reports.pool, Equiv.symm_apply_apply, Sum.elim_inl]
      have no : relevant s (Equiv.natSumNatEquivNat (.inl i)) = false := by
        rw [relevant, Equiv.symm_apply_apply]
      rw [trace, read, List.filter_cons, no, transcript, read_archive]
      cases s.1 i <;> simp only [spent_even, hl, hr, Bool.false_eq_true,
        ↓reduceIte, Bool.cond_false, Bool.cond_true]
    | inr j =>
      have read : view s (Equiv.natSumNatEquivNat (.inr j)) = mask s j := by
        simp only [view, full, Reports.pool, Equiv.symm_apply_apply, Sum.elim_inr]
      have rel : relevant s (Equiv.natSumNatEquivNat (.inr j)) =
          decide ((listen (j+1)).run s.1 = some j) := by
        rw [relevant, Equiv.symm_apply_apply]
      rw [transcript_bind, spent_append, archive_free, archive_run,
        trace, read, List.filter_cons, rel]
      by_cases hit : (listen (j+1)).run s.1 = some j
      · have val : mask s j = s.2 j := by simp [mask, hit]
        have addr : Equiv.natSumNatEquivNat (.inr j) = 2*j+1 := by
          rw [Equiv.natSumNatEquivNat_apply]
          rfl
        rw [val]
        cases b : s.2 j <;>
          simp [hit, transcript, read_specimen, b, spent_odd, cache_free, addr]
      · have val : mask s j = false := by simp [mask, hit]
        simp [hit, val, hl]

theorem at_most_one (d : DecisionTree W) (s : State) :
    (spent (transcript consume (drive d) s)).length ≤ 1 := by
  rw [one_read, List.length_take]
  exact min_le_left _ _

/-- Two occurrences of the same request are neither two independent
samples nor permission to consume the specimen twice. -/
def again : DecisionTree Bool :=
  .query 1 (.query 1 (.answer false) (.answer true))
    (.query 1 (.answer false) (.answer true))

theorem shared_once :
    let s : State := (fun _ => true, fun _ => true)
    (interact consume again s).2 = false ∧
    (interact consume (drive again) s).2 = true ∧
    spent (transcript consume (drive again) s) = [(1,true)] ∧
    spent (transcript consume again s) = [(1,true), (1,false)] :=
  ⟨rfl,rfl,rfl,rfl⟩

theorem silent_no_spend (d : DecisionTree W) (y : Stream) :
    spent (transcript consume (drive d) (emptyTape,y)) = [] := by
  rw [one_read]
  have no (i : ℕ) : relevant (emptyTape,y) i = false := by
    rw [relevant]
    cases Equiv.natSumNatEquivNat.symm i
    · rfl
    · simp [listen_iff, First, emptyTape]
  simp [no]

theorem continuous_view : Continuous view := by
  have c (i : ℕ) : Continuous (fun s : State => mask s i) := by
    let d := (listen (i+1)).bind (fun r => answer (decide (r = some i)))
    have eq : (fun s : State => mask s i) =
        (fun p : Bool × Bool => p.1 && p.2) ∘ (fun s : State => (d.run s.1, s.2 i)) := by
      funext s
      by_cases h : (listen (i+1)).run s.1 = some i <;> simp [d, mask, run, h]
    rw [eq]
    exact continuous_of_discreteTopology.comp
      ((d.continuous_run.comp continuous_fst).prodMk ((continuous_apply i).comp continuous_snd))
  exact full_continuous.comp (continuous_fst.prodMk (continuous_pi c))

theorem same_view {x y z : Stream} :
    view (x,y) = view (x,z) ↔ ∀ i, First x i → y i = z i := by
  constructor
  · intro eq i h
    have same := congrArg Prod.snd (full_injective eq)
    change mask (x,y) = mask (x,z) at same
    have he := congrFun same i
    simpa [mask, listen_iff, h] using he
  · intro same
    apply congrArg full
    refine Prod.ext rfl ?_
    funext i
    by_cases h : First x i
    · simp [mask, listen_iff, h, same i h]
    · simp [mask, listen_iff, h]

/-- Not just soundness of one implementation: the offered interface
expresses the entire maximal policy and nothing outside it. -/
theorem exact_language (b : ℕ) : Reports.events view = language (firstOr b) := by
  apply le_antisymm
  · intro A h
    have sub := (Reports.events_le_iff full_continuous continuous_view).mpr
      (fun _ _ he => congrArg _ (full_injective he))
    refine ⟨sub h, fun x y z agree =>
      ((Reports.observable_iff continuous_view).mp h).2 (x,y) (x,z) ?_⟩
    exact same_view.mpr (fun i first => by rwa [first.value b] at agree)
  · intro A h
    refine (Reports.observable_iff continuous_view).mpr
      ⟨((Reports.observable_iff full_continuous).mp h.1).1, ?_⟩
    rintro ⟨x,y⟩ ⟨u,v⟩ eq
    have same : x = u := congrArg Prod.fst (full_injective eq)
    subst u
    by_cases varies : Varies A x
    · have first := (signal_iff b).mp (licensed_of_varies h varies)
      exact h.2 x y v (same_view.mp eq _ first)
    · exact ⟨fun hy => by_contra fun hv => varies ⟨y,v,hy,hv⟩,
        fun hv => by_contra fun hy => varies ⟨v,y,hv,hy⟩⟩

end Mettapedia.GSLT.Dynamics.FirstSignalService
