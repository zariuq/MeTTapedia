module

public import Mettapedia.Logic.Metaphysics.UltrainfiniteShadowsCantor
public import Mathlib.Topology.Separation.Hausdorff

/-!
# Computing a distinction through other observers

The alphabet is binary; neither the world nor the list of available questions
is required to be finite. A report stream may have correlations or even omit
most of Cantor space. Programs need only be right on realizable transcripts.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Logic.Metaphysics.Ultrainfinite

namespace DecisionTree

variable {V W : Type*}

/-- Hand the answer to another interrogation of the *same* world. -/
def bind (t : DecisionTree V) (k : V → DecisionTree W) : DecisionTree W :=
  match t with
  | answer x => k x
  | query i l r => query i (l.bind k) (r.bind k)

@[simp] theorem run_bind (t : DecisionTree V) (k : V → DecisionTree W) (x : ℕ → Bool) :
    (t.bind k).run x = (k (t.run x)).run x := by
  induction t with
  | answer => rfl
  | query i l r hl hr => cases h : x i <;> simp [bind, run, h, hl, hr]

/-- Inline a family of reporting programs at the questions of a client. -/
def relay (m : ℕ → DecisionTree Bool) : DecisionTree W → DecisionTree W
  | answer a => answer a
  | query i l r => (m i).bind fun b => cond b (relay m r) (relay m l)

def reports (m : ℕ → DecisionTree Bool) (x : ℕ → Bool) (i : ℕ) : Bool :=
  (m i).run x

theorem continuous_reports (m : ℕ → DecisionTree Bool) : Continuous (reports m) :=
  continuous_pi fun i => (m i).continuous_run

theorem run_relay (m : ℕ → DecisionTree Bool) (t : DecisionTree W) (x : ℕ → Bool) :
    (relay m t).run x = t.run (reports m x) := by
  induction t with
  | answer => rfl
  | query i l r hl hr =>
    rw [relay, run_bind, run]
    change _ = cond ((m i).run x) _ _
    cases (m i).run x <;> simp [hl, hr]

theorem open_test {X : Type*} [TopologicalSpace X] {m : X → ℕ → Bool}
    (hm : Continuous m) (t : DecisionTree W) (p : W → Prop) :
    IsOpen {x | p (t.run (m x))} := by
  let _ : TopologicalSpace W := ⊥
  let _ : DiscreteTopology W := ⟨rfl⟩
  exact (isOpen_discrete {a | p a}).preimage (t.continuous_run.comp hm)

theorem bind_bind {Z : Type*} (d : DecisionTree V)
    (k : V → DecisionTree W) (h : W → DecisionTree Z) :
    (d.bind k).bind h = d.bind (fun a => (k a).bind h) := by
  induction d with
  | answer => rfl
  | query _ _ _ l r => simp only [bind, l, r]

theorem relay_bind (m : ℕ → DecisionTree Bool) (d : DecisionTree V)
    (k : V → DecisionTree W) :
    relay m (d.bind k) = (relay m d).bind (fun a => relay m (k a)) := by
  induction d with
  | answer => rfl
  | query i l r hl hr =>
    simp only [bind, relay, hl, hr, bind_bind]
    exact congrArg (m i).bind (funext fun b => by cases b <;> rfl)

theorem relay_relay (m n : ℕ → DecisionTree Bool) (d : DecisionTree W) :
    relay m (relay n d) = relay (fun i => relay m (n i)) d := by
  induction d with
  | answer => rfl
  | query i l r hl hr =>
    simp only [relay, relay_bind]
    apply congrArg (relay m (n i)).bind
    funext b
    cases b <;> simp only [Bool.cond_false, Bool.cond_true, hl, hr]

abbrev Tape := List (ℕ × Bool)

/-- A possible derivation. It need not describe a single immutable world:
a repeated address could have received a different reply. -/
inductive Derives : DecisionTree W → Tape → W → Prop
  | answer (a) : Derives (.answer a) [] a
  | left {l r log a} (i) : Derives l log a → Derives (.query i l r) ((i, false)::log) a
  | right {l r log a} (i) : Derives r log a → Derives (.query i l r) ((i, true)::log) a

def Agrees (x : ℕ → Bool) (log : Tape) : Prop :=
  ∀ pair ∈ log, x pair.1 = pair.2

def trace : DecisionTree W → (ℕ → Bool) → Tape
  | answer _, _ => []
  | query i l r, x => (i, x i) :: cond (x i) (trace r x) (trace l x)

theorem agrees_cons (i : ℕ) (b : Bool) (x : ℕ → Bool) (log : Tape) :
    Agrees x ((i, b)::log) ↔ x i = b ∧ Agrees x log := by simp [Agrees]

theorem trace_sound (d : DecisionTree W) (x : ℕ → Bool) :
    d.Derives (d.trace x) (d.run x) ∧ Agrees x (d.trace x) := by
  induction d with
  | answer a => exact ⟨.answer a, by simp [trace, Agrees]⟩
  | query i l r hl hr =>
    cases h : x i
    · simp only [trace, run, h, Bool.cond_false, agrees_cons, true_and]
      exact ⟨.left _ hl.1, hl.2⟩
    · simp only [trace, run, h, Bool.cond_true, agrees_cons, true_and]
      exact ⟨.right _ hr.1, hr.2⟩

theorem Derives.replay {d : DecisionTree W} {log : Tape} {a : W} {x : ℕ → Bool}
    (proof : d.Derives log a) (ok : Agrees x log) :
    d.trace x = log ∧ d.run x = a := by
  induction proof with
  | answer => exact ⟨rfl, rfl⟩
  | left i _ ih =>
    obtain ⟨atBit, tail⟩ := (agrees_cons ..).mp ok
    simp [trace, run, atBit, (ih tail).1, (ih tail).2]
  | right i _ ih =>
    obtain ⟨atBit, tail⟩ := (agrees_cons ..).mp ok
    simp [trace, run, atBit, (ih tail).1, (ih tail).2]

theorem same_trace_iff (d : DecisionTree W) (x y : ℕ → Bool) :
    d.trace y = d.trace x ↔ Agrees y (d.trace x) := by
  constructor
  · intro h
    rw [← h]
    exact (trace_sound d y).2
  · exact fun ok => ((trace_sound d x).1.replay ok).1

end DecisionTree

namespace Reports

variable {X W : Type*} [TopologicalSpace X] [TopologicalSpace W] [DiscreteTopology W]

/-- Uniform finite communication. Cover *pairs* of worlds: equal answers
need no message; each unequal pair has some separating report. Compactness
makes one finite menu work at once, without an inverse to the report map. -/
theorem finite_menu [CompactSpace X] {m : X → ℕ → Bool} (hm : Continuous m)
    {f : X → W} (hf : Continuous f) (respects : ∀ x y, m x = m y → f x = f y) :
    ∃ n, ∀ x y, depth n (m x) = depth n (m y) → f x = f y := by
  let U (i : ℕ) := {p : X × X | f p.1 = f p.2 ∨ m p.1 i ≠ m p.2 i}
  have op (i : ℕ) : IsOpen (U i) := by
    have c := (continuous_apply i).comp hm
    exact ((isOpen_discrete {p : W × W | p.1 = p.2}).preimage
      ((hf.comp continuous_fst).prodMk (hf.comp continuous_snd))).union
        ((isOpen_discrete {p : Bool × Bool | p.1 ≠ p.2}).preimage
          ((c.comp continuous_fst).prodMk (c.comp continuous_snd)))
  obtain ⟨s, hs⟩ := isCompact_univ.elim_finite_subcover U op (by
    rintro ⟨x, y⟩ -
    refine Set.mem_iUnion.2 ?_
    by_cases h : m x = m y
    · exact ⟨0, Or.inl (respects x y h)⟩
    · obtain ⟨i, hi⟩ := Function.ne_iff.mp h
      exact ⟨i, Or.inr hi⟩)
  refine ⟨s.sup Nat.succ, fun x y h => ?_⟩
  obtain ⟨i, hi, he⟩ : ∃ i ∈ s, (x, y) ∈ U i := by
    simpa only [Set.mem_iUnion, exists_prop] using hs (Set.mem_univ (x, y))
  have lt : Nat.succ i ≤ s.sup Nat.succ := Finset.le_sup hi
  exact he.resolve_right (not_not_intro (depth_eq_depth_iff.mp h i lt))

omit [TopologicalSpace X] [TopologicalSpace W] [DiscreteTopology W] in
/-- On each realizable transcript choose one acceptable witness. No
particular behaviour is required off the image. -/
theorem select_of_menu [Nonempty W] {m : X → ℕ → Bool} {R : X → W → Prop} {n : ℕ}
    (menu : ∀ x, ∃ w, ∀ y, depth n (m y) = depth n (m x) → R y w) :
    ∃ t : DecisionTree W, ∀ x, R x (t.run (m x)) := by
  classical
  have total (p : Fin n → Bool) : ∃ w, ∀ x, depth n (m x) = p → R x w := by
    by_cases h : ∃ x, depth n (m x) = p
    · obtain ⟨y, hy⟩ := h
      exact hy ▸ menu y
    · exact ⟨Classical.arbitrary W, fun x hx => (h ⟨x, hx⟩).elim⟩
  choose table htable using total
  refine ⟨DecisionTree.build n (table ∘ depth n), fun x => ?_⟩
  rw [DecisionTree.run_build n (table ∘ depth n)
    (fun _ _ h => congrArg table (depth_eq_depth_iff.2 h))]
  exact htable _ x rfl

omit [TopologicalSpace X] [TopologicalSpace W] [DiscreteTopology W] in
theorem of_menu [Nonempty W] {m : X → ℕ → Bool} {f : X → W} {n : ℕ}
    (menu : ∀ x y, depth n (m x) = depth n (m y) → f x = f y) :
    ∃ t : DecisionTree W, ∀ x, t.run (m x) = f x :=
  select_of_menu (R := fun x w => w = f x) (m := m) (n := n)
    fun x => ⟨f x, fun y h => (menu y x h).symm⟩

/-- Exactly the continuously decidable questions invariant under all shared
reports can be asked through the reporting interface. -/
theorem realizable_iff [CompactSpace X] [Nonempty W] {m : X → ℕ → Bool}
    (hm : Continuous m) (f : X → W) :
    (∃ t : DecisionTree W, ∀ x, t.run (m x) = f x) ↔
      Continuous f ∧ (∀ x y, m x = m y → f x = f y) := by
  constructor
  · rintro ⟨t, ht⟩
    exact ⟨(show t.run ∘ m = f from funext ht) ▸ t.continuous_run.comp hm,
      fun x y h => (ht x).symm.trans ((congrArg t.run h).trans (ht y))⟩
  · rintro ⟨hf, respects⟩
    obtain ⟨_, menu⟩ := finite_menu hm hf respects
    exact of_menu menu

/-- Another reporting interface can be implemented by a *family* of clients
exactly when it introduces no new distinctions. No uniformity of code in
the output index is asserted. -/
theorem translates_iff [CompactSpace X] {m n : X → ℕ → Bool}
    (hm : Continuous m) (hn : Continuous n) :
    (∃ d : ℕ → DecisionTree Bool, ∀ x, DecisionTree.reports d (m x) = n x) ↔
      ∀ x y, m x = m y → n x = n y := by
  constructor
  · rintro ⟨d, hd⟩ x y h
    exact (hd x).symm.trans ((congrArg (DecisionTree.reports d) h).trans (hd y))
  · intro refines
    have each (i : ℕ) := (realizable_iff hm (fun x => n x i)).2
      ⟨(continuous_apply i).comp hn, fun x y h => congrFun (refines x y h) i⟩
    choose d hd using each
    exact ⟨d, fun x => funext fun i => hd i x⟩

/-- A noncompact world: exactly one light comes on, at an arbitrary time.
Together the reports identify the time and both maps are continuous, but
there is no finite decision tree for the inverse. -/
theorem one_light :
    let m : ℕ → ℕ → Bool := fun x i => decide (i = x)
    Continuous m ∧ Continuous (id : ℕ → ℕ) ∧ Function.Injective m ∧
      ¬ ∃ d : DecisionTree ℕ, ∀ x, d.run (m x) = x := by
  intro m
  refine ⟨continuous_of_discreteTopology, continuous_id, ?_, ?_⟩
  · intro x y h
    simpa [m, eq_comm] using congrFun h x
  · rintro ⟨d, hd⟩
    have e : d.run (m d.reach) = d.run (m (d.reach + 1)) := by
      apply d.run_eq_of_agree
      intro i hi
      simp [m, hi.ne, show i ≠ d.reach + 1 by omega]
    rw [hd, hd] at e
    exact Nat.succ_ne_self _ e.symm

open Classical in
/-- Even complete information cannot decide a discontinuous question. -/
theorem no_total_eventual_light (m : ℕ → DecisionTree Bool) :
    ¬ ∃ d : DecisionTree Bool, ∀ x,
      d.run (DecisionTree.reports m x) = decide (∃ i, x i = true) :=
  fun h => not_continuous_exists_true
    ((realizable_iff (DecisionTree.continuous_reports m) _).1 h).1

section Partial

variable {Y : Type*} {m : X → ℕ → Bool} {f : X → Option Y}

/-- `none` is silence so far. Information persists on actual worlds; a
completed answer must be obtained at some finite stage. -/
def Approximates (m : X → ℕ → Bool) (d : ℕ → DecisionTree (Option Y))
    (f : X → Option Y) : Prop :=
  (∀ x i j a, i ≤ j → (d i).run (m x) = some a → (d j).run (m x) = some a) ∧
  ∀ x a, f x = some a ↔ ∃ i, (d i).run (m x) = some a

/-- At stage `n` the message certifies an answer only if it holds in
*every* compatible world. This is a specification, not an effective test. -/
def Certifies (m : X → ℕ → Bool) (f : X → Option Y)
    (n : ℕ) (p : Fin n → Bool) (a : Y) : Prop :=
  ∀ y, depth n (m y) = p → f y = some a

omit [TopologicalSpace X] in
theorem certifier (m : X → ℕ → Bool) (f : X → Option Y) (n : ℕ) :
    ∃ t : DecisionTree (Option Y), ∀ x a,
      t.run (m x) = some a ↔ Certifies m f n (depth n (m x)) a := by
  classical
  let table : (Fin n → Bool) → Option Y := fun p =>
    if h : ∃ a, Certifies m f n p a then some h.choose else none
  refine ⟨DecisionTree.build n (table ∘ depth n), fun x a => ?_⟩
  rw [DecisionTree.run_build n (table ∘ depth n)
    (fun _ _ h => congrArg table (depth_eq_depth_iff.2 h))]
  simp only [Function.comp_apply, table]
  split
  next h =>
    have valid := h.choose_spec
    constructor
    · intro he
      rw [← Option.some.inj he]
      exact valid
    · intro ha
      exact (valid x rfl).symm.trans (ha x rfl)
  next h => exact ⟨by simp, fun ha => (h ⟨a, ha⟩).elim⟩

/-- If the entire fibre lies in an open, a finite message suffices:
the other reports form a compact, hence closed, set. -/
theorem finite_evidence [CompactSpace X] (hm : Continuous m)
    {U : Set X} (ho : IsOpen U) {x : X} (inside : ∀ y, m y = m x → y ∈ U) :
    ∃ n, ∀ y, depth n (m y) = depth n (m x) → y ∈ U := by
  have hc : IsClosed (m '' Uᶜ) := (ho.isClosed_compl.isCompact.image hm).isClosed
  have good : m x ∈ (m '' Uᶜ)ᶜ := by
    rintro ⟨y, hy, eq⟩
    exact hy (inside y eq)
  obtain ⟨n, hn⟩ := exists_depth_subset hc.isOpen_compl good
  refine ⟨n, fun y hy => ?_⟩
  by_contra fail
  exact hn (m y) hy ⟨y, fail, rfl⟩

theorem eventual_certification [CompactSpace X] (hm : Continuous m)
    (ho : ∀ a, IsOpen {x | f x = some a})
    (hr : ∀ x y, m x = m y → f x = f y) {x : X} {a : Y} (hx : f x = some a) :
    ∃ n, Certifies m f n (depth n (m x)) a :=
  finite_evidence hm (ho a) fun y eq => (hr y x eq).trans hx

/-- Exact, non-effective characterization of persistent finite-stage
realization. Only the fibres of *completed* answers have to be open. -/
theorem approximates_iff [CompactSpace X] (hm : Continuous m) (f : X → Option Y) :
    (∃ d, Approximates m d f) ↔
      (∀ a, IsOpen {x | f x = some a}) ∧ (∀ x y, m x = m y → f x = f y) := by
  constructor
  · rintro ⟨d, _, hd⟩
    constructor
    · intro a
      have e : {x | f x = some a} = ⋃ n, {x | (d n).run (m x) = some a} := by
        ext x
        simpa only [Set.mem_iUnion, Set.mem_ofPred] using hd x a
      rw [e]
      exact isOpen_iUnion fun n => (d n).open_test hm (· = some a)
    · intro x y he
      have eq (a : Y) : f x = some a ↔ f y = some a := by rw [hd, hd, he]
      cases hx : f x with
      | some a => exact ((eq a).mp hx).symm
      | none =>
        cases hy : f y with
        | none => rfl
        | some a => exact hx.symm.trans ((eq a).mpr hy)
  · rintro ⟨ho, hr⟩
    choose d hd using certifier m f
    refine ⟨d, ?_, ?_⟩
    · intro x i j a hij hi
      apply (hd j x a).mpr
      intro y hy
      exact (hd i x a).mp hi y (congrArg (truncate hij) hy)
    · intro x a
      constructor
      · intro hx
        obtain ⟨n, hn⟩ := eventual_certification hm ho hr hx
        exact ⟨n, (hd n x a).mpr hn⟩
      · rintro ⟨n, hn⟩
        exact (hd n x a).mp hn x rfl

/-- A progressive interpreter that eventually answers on *every* world
already has a single stage at which all answers are available. -/
theorem Approximates.uniform [CompactSpace X] {d : ℕ → DecisionTree (Option Y)}
    (hd : Approximates m d f) (hm : Continuous m) (total : ∀ x, ∃ a, f x = some a) :
    ∃ n, ∀ x, (d n).run (m x) = f x := by
  let U (n : ℕ) := {x | ∃ a, (d n).run (m x) = some a}
  obtain ⟨s, hs⟩ := isCompact_univ.elim_finite_subcover U
    (fun n => (d n).open_test hm (fun o => ∃ a, o = some a)) (by
      intro x _
      obtain ⟨a, ha⟩ := total x
      obtain ⟨i, hi⟩ := (hd.2 x a).mp ha
      exact Set.mem_iUnion.2 ⟨i, a, hi⟩)
  refine ⟨s.sup id, fun x => ?_⟩
  obtain ⟨i, hi, a, ha⟩ : ∃ i ∈ s, x ∈ U i := by
    simpa only [Set.mem_iUnion, exists_prop] using hs (Set.mem_univ x)
  exact (hd.1 x i _ a (Finset.le_sup (f := id) hi) ha).trans
    ((hd.2 x a).mpr ⟨i, ha⟩).symm

/-- A witness program exists exactly if every report fibre admits a
*common locally valid* witness. This criterion does not require the sets
of accepted witnesses to coincide. No computable choice rule from a
presentation of an arbitrary relation is asserted. -/
theorem selection_iff [CompactSpace X] [Nonempty Y]
    (hm : Continuous m) (R : X → Y → Prop) :
    (∃ t : DecisionTree Y, ∀ x, R x (t.run (m x))) ↔
      ∀ x, ∃ a, ∀ y, m y = m x → y ∈ interior {z | R z a} := by
  constructor
  · rintro ⟨t, ht⟩ x
    refine ⟨t.run (m x), fun y he => ?_⟩
    have sub : {z | t.run (m z) = t.run (m x)} ⊆ {z | R z (t.run (m x))} := by
      intro z hz
      exact (show t.run (m z) = t.run (m x) from hz) ▸ ht z
    exact interior_maximal sub (t.open_test hm (· = t.run (m x))) (congrArg t.run he)
  · intro possible
    choose answer works using possible
    choose N enough using fun x => finite_evidence hm isOpen_interior (works x)
    let U (x : X) := {y | depth (N x) (m y) = depth (N x) (m x)}
    have op (x : X) : IsOpen (U x) :=
      (isOpen_discrete {depth (N x) (m x)}).preimage ((continuous_depth (N x)).comp hm)
    obtain ⟨s, hs⟩ := isCompact_univ.elim_finite_subcover U op
      (fun x _ => Set.mem_iUnion.2 ⟨x, rfl⟩)
    apply select_of_menu (n := s.sup N)
    intro x
    obtain ⟨z, hz, hx⟩ : ∃ z ∈ s, x ∈ U z := by
      simpa only [Set.mem_iUnion, exists_prop] using hs (Set.mem_univ x)
    refine ⟨answer z, fun y hy => interior_subset (enough z y ?_)⟩
    have lt : N z ≤ s.sup N := Finset.le_sup hz
    exact (show depth (N z) (m y) = depth (N z) (m x) from
      congrArg (truncate lt) hy).trans hx

theorem selection_open_iff [CompactSpace X] [Nonempty Y] (hm : Continuous m)
    {R : X → Y → Prop} (localCheck : ∀ a, IsOpen {z | R z a}) :
    (∃ t : DecisionTree Y, ∀ x, R x (t.run (m x))) ↔
      ∀ x, ∃ a, ∀ y, m y = m x → R y a := by
  simp only [selection_iff hm, fun a => (localCheck a).interior_eq, Set.mem_ofPred]

end Partial

end Reports
end Mettapedia.Logic.Metaphysics.Ultrainfinite
