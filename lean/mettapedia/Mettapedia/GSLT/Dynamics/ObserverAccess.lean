module

public import Mettapedia.GSLT.Dynamics.InteractiveReports
public import Mettapedia.Logic.Metaphysics.ObserverEvents
public import Mathlib.Logic.Encodable.Basic

/-!
# Single use, reusable observation and reproducible experiments

Identical power to distinguish *pairs* of states need not give identical
power to implement *predicates*. A deterministic experiment may consume
its subject. We compare reading it once, leaving an observationally
equivalent successor, and starting again from the same state for each test.
-/

@[expose] public section
set_option autoImplicit false

namespace Mettapedia.GSLT.Dynamics.ObserverAccess

open Mettapedia.Logic.Metaphysics.Ultrainfinite DecisionTree InteractiveReports

variable {S W : Type} (M : Instrument S)

/-- The state after an open-loop preparatory word. -/
def after : List ℕ → S → S
  | [], s => s
  | i::w, s => after w (M i s).1

theorem after_append (u v : List ℕ) (s : S) :
    after M (u ++ v) s = after M v (after M u s) := by
  induction u generalizing s with
  | nil => rfl
  | cons i u ih => exact ih _

/-- A coordinate is the reply to a probe after a finite history.
The enumeration only presents the countable set of experiments. -/
def prediction (s : S) (index : ℕ) : Bool :=
  let q := (Encodable.decode (α := List ℕ × ℕ) index).getD ([], 0)
  snapshot M (after M q.1 s) q.2

@[simp] theorem coordinate (s : S) (w : List ℕ) (i : ℕ) :
    prediction M s (Encodable.encode (w, i)) = snapshot M (after M w s) i := by
  simp [prediction]

/-- Compile an adaptive dialogue to questions about future replies. -/
def plan (pre : List ℕ) : DecisionTree W → DecisionTree W
  | answer w => .answer w
  | query i l r => .query (Encodable.encode (pre, i))
      (plan (pre ++ [i]) l) (plan (pre ++ [i]) r)

theorem execute (d : DecisionTree W) (s : S) (pre : List ℕ) :
    (plan pre d).run (prediction M s) = (interact M d (after M pre s)).2 := by
  induction d generalizing pre with
  | answer => rfl
  | query i l r hl hr =>
    rw [plan, run, coordinate, hl, hr, after_append, after, after, snapshot, interact]
    cases (M i (after M pre s)).2 <;> rfl

def testAt : List ℕ → ℕ → DecisionTree Bool
  | [], i => .query i (.answer false) (.answer true)
  | j::w, i => .query j (testAt w i) (testAt w i)

theorem run_testAt (pre : List ℕ) (i : ℕ) (s : S) :
    (interact M (testAt pre i) s).2 = snapshot M (after M pre s) i := by
  induction pre generalizing s with
  | nil => cases h : (M i s).2 <;> simp [testAt, snapshot, after, interact, h]
  | cons j w ih => simp only [testAt, interact, ite_self, ih, after]

theorem prediction_iff (s t : S) :
    prediction M s = prediction M t ↔
      ∀ d : DecisionTree Bool, (interact M d s).2 = (interact M d t).2 := by
  constructor
  · intro eq d
    exact (execute M d s []).symm.trans
      ((congrArg (plan [] d).run eq).trans (execute M d t []))
  · intro h
    funext j
    let q := (Encodable.decode (α := List ℕ × ℕ) j).getD ([], 0)
    exact (run_testAt M q.1 q.2 s).symm.trans
      ((h (testAt q.1 q.2)).trans (run_testAt M q.1 q.2 t))

theorem step_prediction {s t : S} (same : prediction M s = prediction M t) (i : ℕ) :
    (M i s).2 = (M i t).2 ∧ prediction M (M i s).1 = prediction M (M i t).1 := by
  have eq (w : List ℕ) (j : ℕ) :
      snapshot M (after M w s) j = snapshot M (after M w t) j := by
    rw [← coordinate, ← coordinate, same]
  refine ⟨eq [] i, ?_⟩
  funext k
  let q := (Encodable.decode (α := List ℕ × ℕ) k).getD ([], 0)
  exact eq (i::q.1) q.2

def Once (A : Set S) : Prop :=
  ∃ d : DecisionTree Bool, ∀ s, s ∈ A ↔ (interact M d s).2 = true

def Returns (d : DecisionTree W) : Prop :=
  ∀ s, prediction M (interact M d s).1 = prediction M s

theorem returns_bind {V : Type} {d : DecisionTree V} {k : V → DecisionTree W}
    (hd : Returns M d) (hk : ∀ v, Returns M (k v)) : Returns M (d.bind k) := by
  intro s
  rw [interact_bind]
  exact (hk _ _).trans (hd s)

theorem second_reply {d : DecisionTree Bool} (hd : Returns M d) (k : DecisionTree Bool) (s : S) :
    (interact M k (interact M d s).1).2 = (interact M k s).2 :=
  (prediction_iff M _ _).mp (hd s) k

/-- Single-run events are always contained in the algebra obtained by
starting fresh for each history. There need not be equality. -/
theorem Once.event {A : Set S} (one : Once M A) : A ∈ Reports.events (prediction M) := by
  obtain ⟨d,hd⟩ := one
  exact Reports.mem_events_iff.mpr ⟨plan [] d, fun s => by rw [execute, after, hd]⟩

def Reusable (A : Set S) : Prop :=
  ∃ d : DecisionTree Bool, Returns M d ∧ ∀ s, s ∈ A ↔ (interact M d s).2 = true

theorem reusable_combine {A B C : Set S} (ha : Reusable M A) (hb : Reusable M B)
    (f : Bool → Bool → Bool) (hc : ∀ s a b, (s ∈ A ↔ a = true) → (s ∈ B ↔ b = true) →
      (s ∈ C ↔ f a b = true)) : Reusable M C := by
  obtain ⟨l, hl, left⟩ := ha
  obtain ⟨r, hr, right⟩ := hb
  refine ⟨l.bind (fun a => r.bind fun b => .answer (f a b)),
    returns_bind M hl (fun _ => returns_bind M hr (fun _ _ => rfl)), fun s => ?_⟩
  rw [interact_bind, interact_bind, interact, second_reply M hl r s]
  exact hc s _ _ (left s) (right s)

/-- Exactly the predicates with one implementation that returns its
subject up to all future experiments. No raw state equality required. -/
def reusable : BooleanSubalgebra (Set S) where
  carrier := {A | Reusable M A}
  bot_mem' := ⟨.answer false, fun _ => rfl, by simp [interact]⟩
  compl_mem' := fun {A} ha => by
    obtain ⟨d,hd,h⟩ := ha
    refine ⟨d.bind (fun b => .answer (!b)), returns_bind M hd (fun _ _ => rfl), ?_⟩
    intro s
    simp [interact_bind, h, interact]
  supClosed' := fun _ ha _ hb => reusable_combine M ha hb (· || ·) (by
    intro s a b h k
    simp [h, k])
  infClosed' := fun _ ha _ hb => reusable_combine M ha hb (· && ·) (by
    intro s a b h k
    simp [h, k])

theorem reusable_once {A : Set S} (h : A ∈ reusable M) : Once M A := by
  obtain ⟨d, _, hd⟩ := h
  exact ⟨d, hd⟩

theorem reusable_le : reusable M ≤ Reports.events (prediction M) :=
  fun _ h => Once.event M (reusable_once M h)

/-- The fresh-start algebra is the *least* Boolean algebra containing
the single-run tests. It adds conjunctions of possibly incompatible runs. -/
theorem fresh_closure :
    Reports.events (prediction M) = BooleanSubalgebra.closure {A : Set S | Once M A} := by
  apply le_antisymm
  · apply Reports.events_le.mpr
    intro i
    let q := (Encodable.decode (α := List ℕ × ℕ) i).getD ([], 0)
    apply BooleanSubalgebra.subset_closure
    refine ⟨testAt q.1 q.2, fun s => ?_⟩
    rw [run_testAt]
    rfl
  · exact BooleanSubalgebra.closure_le.mpr fun _ h => Once.event M h

/-- A Boolean collection is available without consuming the initial
subject just when its generators can be implemented with restoration. -/
theorem service_iff (m : S → ℕ → Bool) :
    Reports.events m ≤ reusable M ↔
      ∀ i, ∃ d : DecisionTree Bool, Returns M d ∧ ∀ s, (interact M d s).2 = m s i := by
  rw [Reports.events_le]
  apply forall_congr'
  intro i
  constructor
  · rintro ⟨d,h,eq⟩
    exact ⟨d,h,fun s => Bool.eq_iff_iff.mpr (eq s).symm⟩
  · rintro ⟨d,h,eq⟩
    exact ⟨d,h,fun s => by rw [eq]; rfl⟩

theorem service {m : S → ℕ → Bool} (can : Reports.events m ≤ reusable M) :
    ∃ r : ℕ → DecisionTree Bool, ∀ {V : Type} (d : DecisionTree V) s,
      (interact M (relay r d) s).2 = d.run (m s) ∧
      prediction M (interact M (relay r d) s).1 = prediction M s := by
  choose r returned answers using (service_iff M m).mp can
  refine ⟨r, fun {V} d => ?_⟩
  have inv (s : S) (i : ℕ) : m (interact M (r i) s).1 = m s := by
    funext j
    rw [← answers, ← answers]
    exact second_reply M (returned i) _ _
  induction d with
  | answer => exact fun _ => ⟨rfl,rfl⟩
  | query i l r' left right =>
    intro s
    let next := (interact M (r i) s).1
    have eq : m next = m s := inv s i
    have later : prediction M next = prediction M s := returned i s
    rw [relay, interact_bind, answers, run]
    cases m s i
    · exact ⟨(left next).1.trans (congrArg l.run eq), (left next).2.trans later⟩
    · exact ⟨(right next).1.trans (congrArg r'.run eq), (right next).2.trans later⟩

/-- No hypothesis about the whole space is needed when the read-only
service is a proper subalgebra. An implementation family need not be
given by one program uniform in its address. -/
theorem implementation_iff (m : S → ℕ → Bool) :
    (∃ r : ℕ → DecisionTree Bool, ∀ {V : Type} (d : DecisionTree V) s,
      (interact M (relay r d) s).2 = d.run (m s) ∧
      prediction M (interact M (relay r d) s).1 = prediction M s) ↔
      Reports.events m ≤ reusable M := by
  refine ⟨?_, service M⟩
  rintro ⟨r,h⟩
  apply (service_iff M m).mpr
  intro i
  let d : DecisionTree Bool := .query i (.answer false) (.answer true)
  exact ⟨relay r d, fun s => (h d s).2, fun s => by
    rw [(h d s).1]
    cases he : m s i <;> simp [d, run, he]⟩

namespace Archive

/-! Even addresses are the reusable archive. A first read of any odd
address returns its original bit, then clears the entire specimen.
Both tapes are unbounded. -/

abbrev Stream := ℕ → Bool
abbrev State := Stream × Stream

def frozen (i : ℕ) (s : State) : State × Bool :=
  (s, Reports.pool Prod.fst Prod.snd s i)

def emptyTape : Stream := fun _ => false

def consume (i : ℕ) (s : State) : State × Bool :=
  match Equiv.natSumNatEquivNat.symm i with
  | .inl j => (s, s.1 j)
  | .inr j => ((s.1, emptyTape), s.2 j)

theorem snapshot_eq (s : State) : snapshot consume s = snapshot frozen s := by
  funext i
  simp only [snapshot, consume, frozen, Reports.pool]
  cases Equiv.natSumNatEquivNat.symm i <;> rfl

theorem snapshot_injective : Function.Injective (snapshot consume) := by
  intro s t eq
  rw [snapshot_eq, snapshot_eq] at eq
  exact Prod.ext ((Reports.pool_eq_iff ..).mp eq).1 ((Reports.pool_eq_iff ..).mp eq).2

theorem predicts_all : Function.Injective (prediction consume) := by
  intro s t eq
  exact snapshot_injective (funext fun i => (step_prediction consume eq i).1)

private theorem cleared (d : DecisionTree W) (x : Stream) :
    (interact consume d (x, emptyTape)).1 = (x, emptyTape) := by
  induction d with
  | answer => rfl
  | query i l r hl hr =>
    rw [interact, consume]
    cases Equiv.natSumNatEquivNat.symm i <;> simp only <;> split <;> assumption

theorem read_archive (j : ℕ) (s : State) : consume (2*j) s = (s, s.1 j) := by
  have eq : 2*j = Equiv.natSumNatEquivNat (.inl j) := by
    rw [Equiv.natSumNatEquivNat_apply]
    rfl
  rw [eq, consume, Equiv.symm_apply_apply]

theorem read_specimen (j : ℕ) (s : State) : consume (2*j+1) s = ((s.1,emptyTape), s.2 j) := by
  have eq : 2*j+1 = Equiv.natSumNatEquivNat (.inr j) := by
    rw [Equiv.natSumNatEquivNat_apply]
    rfl
  rw [eq, consume, Equiv.symm_apply_apply]

/-- Eliminate specimen queries by specializing them to a cleared tape. -/
def dry : DecisionTree W → DecisionTree W
  | answer w => .answer w
  | query i l r =>
    match Equiv.natSumNatEquivNat.symm i with
    | .inl j => .query j (dry l) (dry r)
    | .inr _ => dry l

/-- If the all-true specimen survives, that path never touched a
specimen address. Until that first read the path depends only on the
archive, so every other specimen gives the same answer too. -/
theorem dry_run (d : DecisionTree W) (x y : Stream)
    (saved : (interact consume d (x, fun _ => true)).1 = (x, fun _ => true)) :
    (interact consume d (x,y)).2 = (dry d).run x := by
  induction d with
  | answer => rfl
  | query i l r hl hr =>
    rw [interact, consume] at saved
    rw [interact, consume, dry]
    cases he : Equiv.natSumNatEquivNat.symm i with
    | inl j =>
      cases h : x j <;> simp [he, h, run] at saved ⊢
      · exact hl saved
      · exact hr saved
    | inr j =>
      simp only [he, ↓reduceIte, cleared] at saved
      exact Bool.false_ne_true (congrFun (congrArg Prod.snd saved) 0) |>.elim

theorem reusable_exact :
    reusable consume = Reports.events (Prod.fst : State → Stream) := by
  apply le_antisymm
  · intro A h
    obtain ⟨d, kept, asks⟩ := h
    refine Reports.mem_events_iff.mpr ⟨dry d, fun s => ?_⟩
    rw [asks]
    exact Iff.of_eq (congrArg (· = true)
      (dry_run d s.1 s.2 (predicts_all (kept _))))
  · apply (service_iff ..).mpr
    intro i
    refine ⟨.query (2*i) (.answer false) (.answer true), ?_, ?_⟩
    · intro s
      cases h : s.1 i <;> simp [interact, read_archive, h]
    · intro s
      cases h : s.1 i <;> simp [interact, read_archive, h]

abbrev Question (V : Type) := V ⊕ ℕ × V × V

def respond (x y : Stream) : Question W → State × W
  | .inl v => ((x,y), v)
  | .inr (i,l,r) => ((x,emptyTape), cond (y i) r l)

theorem on_empty (d : DecisionTree W) (x : Stream) :
    (interact consume d (x, emptyTape)).2 = (dry d).run x := by
  induction d with
  | answer => rfl
  | query i l r hl hr =>
    rw [interact, consume, dry]
    cases Equiv.natSumNatEquivNat.symm i with
    | inl j => cases h : x j <;> simp [h, run, hl, hr]
    | inr j => exact hl

/-- Precompute the two possible continuations on the archive. The
resulting adaptive choice of one specimen coordinate suffices. -/
def prepare : DecisionTree W → DecisionTree (Question W)
  | answer w => .answer (.inl w)
  | query i l r =>
    match Equiv.natSumNatEquivNat.symm i with
    | .inl j => .query j (prepare l) (prepare r)
    | .inr j => (dry l).bind fun a => (dry r).bind fun b => .answer (.inr (j,a,b))

theorem one_question (d : DecisionTree W) (x y : Stream) :
    interact consume d (x,y) = respond x y ((prepare d).run x) := by
  induction d with
  | answer w => simp [prepare, interact, run, respond]
  | query i l r hl hr =>
    rw [interact, consume, prepare]
    cases Equiv.natSumNatEquivNat.symm i with
    | inl j => cases h : x j <;> simp [h, run, hl, hr]
    | inr j =>
      have he (t : DecisionTree W) : interact consume t (x, emptyTape) =
          ((x,emptyTape), (dry t).run x) := Prod.ext (cleared t x) (on_empty t x)
      cases h : y j <;> simp [h, run, respond, he]

def liftArchive : DecisionTree W → DecisionTree W
  | answer w => .answer w
  | query i l r => .query (2*i) (liftArchive l) (liftArchive r)

theorem archive_run (d : DecisionTree W) (s : State) :
    interact consume (liftArchive d) s = (s, d.run s.1) := by
  induction d with
  | answer => rfl
  | query i l r hl hr => cases h : s.1 i <;> simp [liftArchive, interact, read_archive, run, h, hl, hr]

/-- Keep the option to abstain. A forced dummy probe can destroy a
specimen even if both branches return exactly the same value. -/
def enact (d : DecisionTree (Question W)) : DecisionTree W :=
  (liftArchive d).bind fun q => match q with
    | .inl v => .answer v
    | .inr (i,l,r) => .query (2*i + 1) (.answer l) (.answer r)

theorem enact_reply (d : DecisionTree (Question W)) (x y : Stream) :
    interact consume (enact d) (x,y) = respond x y (d.run x) := by
  rw [enact, interact_bind, archive_run]
  simp only
  rcases d.run x with v | ⟨i,l,r⟩
  · rfl
  · cases h : y i <;> simp [interact, read_specimen, respond, h]

theorem normal_form (d : DecisionTree W) (s : State) :
    interact consume (enact (prepare d)) s = interact consume d s :=
  (enact_reply _ s.1 s.2).trans (one_question d s.1 s.2).symm

def specimen (i : ℕ) : Set State := {s | s.2 i = true}

theorem individual (i : ℕ) : Once consume (specimen i) := by
  refine ⟨.query (2*i+1) (.answer false) (.answer true), fun s => ?_⟩
  cases h : s.2 i <;> simp [specimen, interact, read_specimen, h]

theorem not_reusable (i : ℕ) : specimen i ∉ reusable consume := by
  rw [reusable_exact, Reports.finite_event]
  rintro ⟨k, h⟩
  exact Bool.false_ne_true
    ((h (emptyTape, fun _ => true) (emptyTape, emptyTape) rfl).mp rfl)

theorem no_pair {i j : ℕ} (diff : i ≠ j) :
    ¬ Once consume (specimen i ∩ specimen j) := by
  rintro ⟨d,hd⟩
  let full : Stream := fun _ => true
  have yes := (hd (emptyTape,full)).mp ⟨rfl,rfl⟩
  have impossible (y : Stream) (fails : y i = false ∨ y j = false)
      (same : (respond emptyTape y ((prepare d).run emptyTape)).2 =
        (respond emptyTape full ((prepare d).run emptyTape)).2) : False := by
    rw [one_question] at yes
    have both := (hd (emptyTape,y)).mpr (by rw [one_question, same, yes])
    rcases fails with h | h
    · exact Bool.false_ne_true (h.symm.trans both.1)
    · exact Bool.false_ne_true (h.symm.trans both.2)
  rcases hq : (prepare d).run emptyTape with v | ⟨k,l,r⟩
  · exact impossible emptyTape (Or.inl rfl) (by rw [hq]; rfl)
  · by_cases eq : k = i
    · refine impossible (fun n => decide (n ≠ j)) (Or.inr (by simp)) ?_
      simp [hq, respond, eq, diff, full]
    · refine impossible (fun n => decide (n ≠ i)) (Or.inl (by simp)) ?_
      simp [hq, respond, eq, full]

theorem fresh_pair (i j : ℕ) : specimen i ∩ specimen j ∈ Reports.events (prediction consume) :=
  BooleanSubalgebra.inf_mem (Once.event _ (individual i)) (Once.event _ (individual j))

/-- A reusable, atomless fragment remains even with a consumable part. -/
theorem archive_universe :
    Mettapedia.Logic.Metaphysics.SatTheory (M := reusable consume) Set.univ
      Mettapedia.Logic.Metaphysics.T_UI := by
  rw [reusable_exact]
  exact (Reports.models_iff _ _).mpr
    (Reports.refinable_of_onto (fun x => ⟨(x,emptyTape), rfl⟩))

def full : State → Stream := Reports.pool Prod.fst Prod.snd

theorem finite_full {A : Set State} :
    A ∈ Reports.events full ↔ ∃ k, ∀ x y u v,
      depth k x = depth k u → depth k y = depth k v →
        ((x,y) ∈ A ↔ (u,v) ∈ A) := by
  rw [Reports.finite_event]
  constructor
  · rintro ⟨k,h⟩
    refine ⟨k, fun x y u v hx hy => h _ _ ?_⟩
    exact congrArg (truncate (show k ≤ 2*k by omega))
      ((Reports.pool_prefix_iff Prod.fst Prod.snd (x,y) (u,v) k).mpr ⟨hx,hy⟩)
  · rintro ⟨k,h⟩
    refine ⟨2*k, fun s t eq => ?_⟩
    have e := (Reports.pool_prefix_iff Prod.fst Prod.snd s t k).mp eq
    exact h _ _ _ _ e.1 e.2

theorem full_continuous : Continuous full := by
  apply continuous_pi
  intro i
  simp only [full, Reports.pool]
  cases Equiv.natSumNatEquivNat.symm i with
  | inl j => exact (continuous_apply j).comp continuous_fst
  | inr j => exact (continuous_apply j).comp continuous_snd

theorem full_injective : Function.Injective full := fun s t h =>
  snapshot_injective (by rw [snapshot_eq, snapshot_eq]; exact h)

theorem prediction_continuous : Continuous (prediction consume) := by
  have act (i : ℕ) : Continuous fun s => (consume i s).1 := by
    obtain ⟨j, rfl⟩ := Equiv.natSumNatEquivNat.surjective i
    rw [Equiv.natSumNatEquivNat_apply]
    cases j with
    | inl k =>
      simp only [Sum.elim_inl, read_archive]
      exact continuous_id
    | inr k =>
      simp only [Sum.elim_inr, read_specimen]
      exact continuous_fst.prodMk continuous_const
  have prep (w : List ℕ) : Continuous (after consume w) := by
    induction w with
    | nil => exact continuous_id
    | cons i w ih => exact ih.comp (act i)
  apply continuous_pi
  intro i
  let q := (Encodable.decode (α := List ℕ × ℕ) i).getD ([], 0)
  have he (s : State) : prediction consume s i = full (after consume q.1 s) q.2 :=
    congrFun (snapshot_eq _) _
  simp only [he]
  exact (continuous_apply _).comp (full_continuous.comp (prep _))

theorem fresh_exact : Reports.events (prediction consume) = Reports.events full := by
  apply le_antisymm
  · exact (Reports.events_le_iff full_continuous prediction_continuous).mpr
      (fun _ _ h => congrArg _ (full_injective h))
  · exact (Reports.events_le_iff prediction_continuous full_continuous).mpr
      (fun _ _ h => congrArg _ (predicts_all h))

theorem frozen_exact : reusable frozen = Reports.events full := by
  have stay (d : DecisionTree Bool) (s : State) : (interact frozen d s).1 = s := by
    induction d with
    | answer => rfl
    | query i l r hl hr =>
      rw [interact]
      split
      · exact hr
      · exact hl
  have passive : Passive frozen := fun _ _ => rfl
  apply SetLike.ext
  intro A
  rw [Reports.mem_events_iff]
  constructor
  · rintro ⟨d, _, test⟩
    exact ⟨d, fun s => (test s).trans (by rw [passive.frozen]; rfl)⟩
  · rintro ⟨d, test⟩
    exact ⟨d, fun s => congrArg (prediction frozen) (stay d s),
      fun s => by rw [passive.frozen]; exact test s⟩

/-- All pairs are distinguished in both systems. Nevertheless the
conjunction is reusable in only one of them. -/
theorem equal_separation_different_access {i j : ℕ} (diff : i ≠ j) :
    (∀ x y, snapshot consume x = snapshot consume y ↔ x = y) ∧
    (∀ x y, snapshot frozen x = snapshot frozen y ↔ x = y) ∧
    specimen i ∩ specimen j ∈ reusable frozen ∧ ¬ Once consume (specimen i ∩ specimen j) := by
  refine ⟨fun _ _ => snapshot_injective.eq_iff, fun _ _ => full_injective.eq_iff,
    ?_, no_pair diff⟩
  rw [frozen_exact, ← fresh_exact]
  exact fresh_pair i j

end Archive

end Mettapedia.GSLT.Dynamics.ObserverAccess
