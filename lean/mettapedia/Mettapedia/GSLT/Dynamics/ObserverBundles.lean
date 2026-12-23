module

public import Mettapedia.GSLT.Dynamics.ObserverPolicies
public import Mathlib.Data.Set.Card
public import Mathlib.Data.Fintype.BigOperators

/-!
# What can be returned together?

A Boolean algebra is enough to describe reusable answers. It need not
describe which answers can be returned together in a single run. Finite
bundles of binary questions suffice exactly for result-only comparison
of deterministic instruments with finite dialogues.
-/

@[expose] public section
set_option autoImplicit false

namespace Mettapedia.GSLT.Dynamics.ObserverBundles

open Mettapedia.Logic.Metaphysics.Ultrainfinite DecisionTree InteractiveReports

variable {X S T V W : Type}

def Returns (M : Instrument S) (start : X → S) (f : X → W) :=
  ∃ d : DecisionTree W, ∀ x, (interact M d (start x)).2 = f x

variable {M : Instrument S} {start : X → S} {f : X → W}

theorem Returns.map (h : Returns M start f) (g : W → V) : Returns M start (g ∘ f) := by
  obtain ⟨d,hd⟩ := h
  exact ⟨d.bind (fun w => answer (g w)), fun x => by
    rw [interact_bind, interact, hd]; rfl⟩

theorem finite_outputs (M : Instrument S) (d : DecisionTree W) :
    (Set.range fun s => (interact M d s).2).Finite := by
  induction d with
  | answer w => exact (Set.finite_singleton w).subset (by rintro _ ⟨s,rfl⟩; rfl)
  | query i l r hl hr =>
    apply (hl.union hr).subset
    rintro _ ⟨s,rfl⟩
    change (interact M (.query i l r) s).2 ∈ _
    rw [interact]
    split
    · exact Or.inr ⟨_,rfl⟩
    · exact Or.inl ⟨_,rfl⟩

theorem Returns.finite (h : Returns M start f) : (Set.range f).Finite := by
  obtain ⟨d,hd⟩ := h
  exact (finite_outputs M d).subset (by rintro _ ⟨x,rfl⟩; exact ⟨_,hd x⟩)

open Classical in
noncomputable def indicators (f : X → W) (x : X) (w : Set.range f) := decide (f x = w.val)

theorem packet_iff [Nonempty W] : Returns M start f ↔ Returns M start (indicators f) := by
  classical
  constructor
  · intro h
    exact h.map (fun v (i : Set.range f) => decide (v = i.val))
  · intro h
    let choose (p : Set.range f → Bool) : W :=
      if known : ∃ w, p w = true then known.choose.val else Classical.arbitrary W
    have roundtrip (x : X) : choose (indicators f x) = f x := by
      unfold choose
      split
      next known => exact (of_decide_eq_true known.choose_spec).symm
      next none => exact (none ⟨⟨f x, x, rfl⟩, decide_eq_true rfl⟩).elim
    have recovered := h.map choose
    rwa [show choose ∘ indicators f = f from funext roundtrip] at recovered

/-- Finite simultaneous Boolean tests completely characterize
result-only simulation, with no bound on the number of hidden states. -/
theorem finite_bundle_iff (M : Instrument S) (N : Instrument T) (s : X → S) (t : X → T) :
    (∀ (W : Type) (q : X → W), Returns M s q → Returns N t q) ↔
    (∀ (I : Type) [Finite I] (questions : X → I → Bool),
      Returns M s questions → Returns N t questions) := by
  refine ⟨fun all I _ => all (I → Bool), ?_⟩
  intro packets W q h
  have inhabited : Nonempty W := h.elim fun d _ => ⟨d.run (fun _ => false)⟩
  let _ := h.finite.to_subtype
  exact packet_iff.mpr (packets _ _ (packet_iff.mp h))

namespace Budget

/-- A quota of real binary observations. After the quota, the
instrument always returns false. Addresses themselves carry no answer
and there is no timing or stop channel. -/
def instrument (bank : ℕ → X → Bool) : Instrument (ℕ × X)
  | _, (0, x) => ((0,x),false)
  | i, (n+1,x) => ((n,x),bank i x)

def Available (bank : ℕ → X → Bool) (n : ℕ) (f : X → W) :=
  Returns (instrument bank) (fun x => (n,x)) f

def result (bank : ℕ → X → Bool) (n : ℕ) (d : DecisionTree W) (x : X) :=
  (interact (instrument bank) d (n,x)).2

theorem finite_result (bank : ℕ → X → Bool) (n : ℕ) (d : DecisionTree W) :
    (Set.range (result bank n d)).Finite :=
  (finite_outputs (instrument bank) d).subset (by rintro _ ⟨x,rfl⟩; exact ⟨(n,x),rfl⟩)

variable {bank : ℕ → X → Bool} {n : ℕ}

theorem capacity (bank : ℕ → X → Bool) (n : ℕ) (d : DecisionTree W) :
    (Set.range (result bank n d)).ncard ≤ 2^n := by
  induction d generalizing n with
  | answer w =>
    have sub : Set.range (result bank n (answer w)) ⊆ {w} := by
      rintro _ ⟨x,rfl⟩
      rfl
    exact (Set.ncard_le_ncard sub).trans (by rw [Set.ncard_singleton]; exact Nat.one_le_pow _ _ (by decide))
  | query i l r hl hr =>
    cases n with
    | zero => exact hl 0
    | succ n =>
      have sub : Set.range (result bank (n+1) (query i l r)) ⊆
          Set.range (result bank n l) ∪ Set.range (result bank n r) := by
        rintro _ ⟨x,rfl⟩
        cases e : bank i x
        · exact Or.inl ⟨x, by simp [result, interact, instrument, e]⟩
        · exact Or.inr ⟨x, by simp [result, interact, instrument, e]⟩
      refine (Set.ncard_le_ncard sub
        ((finite_result ..).union (finite_result ..))).trans ((Set.ncard_union_le ..).trans ?_)
      rw [pow_succ, Nat.mul_two]
      exact Nat.add_le_add (hl n) (hr n)

theorem bundle (complete : Function.Surjective bank) (n : ℕ)
    (q : X → Fin n → Bool) : Available bank n q := by
  induction n with
  | zero =>
    exact ⟨.answer Fin.elim0, fun _ => funext fun i => Fin.elim0 i⟩
  | succ n ih =>
    obtain ⟨i,ask⟩ := complete (fun x => q x 0)
    obtain ⟨d,hd⟩ := ih (fun x j => q x j.succ)
    let add (b : Bool) := d.bind fun bits => answer (Fin.cons b bits : Fin (n+1) → Bool)
    refine ⟨query i (add false) (add true), fun x => ?_⟩
    have returnBit (b : Bool) :
        (interact (instrument bank) (add b) (n,x)).2 =
          (Fin.cons b (fun j => q x j.succ) : Fin (n+1) → Bool) := by
      simp only [add, interact_bind, interact, hd]
    have eq : (interact (instrument bank) (query i (add false) (add true)) (n+1,x)).2 =
        (interact (instrument bank) (add (q x 0)) (n,x)).2 := by
      cases h : q x 0 <;> simp [interact, instrument, ask, h]
    rw [eq, returnBit]
    funext j
    cases j using Fin.cases <;> rfl

theorem exact [Nonempty X] (complete : Function.Surjective bank) :
    Available bank n f ↔ (Set.range f).Finite ∧ (Set.range f).ncard ≤ 2^n := by
  classical
  constructor
  · intro h
    obtain ⟨d,hd⟩ := h
    have e : result bank n d = f := funext hd
    rw [← e]
    exact ⟨finite_result .., capacity ..⟩
  · rintro ⟨finite, bound⟩
    let _ := finite.fintype
    obtain ⟨code⟩ := Function.Embedding.nonempty_of_card_le
      (show Fintype.card (Set.range f) ≤ Fintype.card (Fin n → Bool) by
        simpa [Fintype.card_fun, Set.ncard, Nat.card_eq_fintype_card] using bound)
    let enc (x : X) := code (Set.rangeFactorization f x)
    let get (bits : Fin n → Bool) := (Function.invFun code bits).val
    have he : get ∘ enc = f := by
      funext x
      exact congrArg Subtype.val
        (Function.leftInverse_invFun code.injective (Set.rangeFactorization f x))
    have h := Returns.map (bundle complete n enc) get
    rwa [he] at h

/-- No fixed arity of tests captures all single-run capabilities. Both
budgets can produce every n-bit packet, but only the larger can return
the whole (n+1)-bit hidden input. -/
theorem hierarchy (n : ℕ) :
    let Input := Fin (n+1) → Bool
    ∃ bank : ℕ → Input → Bool,
      (∀ q : Input → Fin n → Bool, Available bank n q ∧ Available bank (n+1) q) ∧
      ¬ Available bank n (id : Input → Input) ∧ Available bank (n+1) id := by
  intro Input
  obtain ⟨oracle, full⟩ := exists_surjective_nat (Input → Bool)
  refine ⟨oracle, fun q => ⟨bundle full n q, ?_⟩, ?_, bundle full (n+1) id⟩
  · obtain ⟨fin,h⟩ := (exact full).mp (bundle full n q)
    exact (exact full).mpr ⟨fin, h.trans (by rw [pow_succ]; omega)⟩
  · intro legacy
    have le := ((exact full).mp legacy).2
    simp only [Set.range_id, Set.ncard_univ, Input, Nat.card_eq_fintype_card,
      Fintype.card_fun, Fintype.card_bool, Fintype.card_fin] at le
    have pos : 0 < 2^n := by positivity
    rw [pow_succ] at le
    omega

/-- A minimal obstruction: every single predicate on three states is
available but identifying the state itself requires a second reply. -/
theorem three_states :
    ∃ bank : ℕ → Fin 3 → Bool,
      (∀ q : Fin 3 → Bool, Available bank 1 q) ∧
        ¬ Available bank 1 (id : Fin 3 → Fin 3) ∧ Available bank 2 id := by
  obtain ⟨oracle, full⟩ := exists_surjective_nat (Fin 3 → Bool)
  refine ⟨oracle, fun q => ?_, ?_, ?_⟩
  · obtain ⟨i,rfl⟩ := full q
    refine ⟨.query i (.answer false) (.answer true), fun x => ?_⟩
    cases h : oracle i x <;> simp [interact, instrument, h]
  · rw [exact full, Set.range_id, Set.ncard_univ]
    simp
  · rw [exact full, Set.range_id, Set.ncard_univ]
    simp

end Budget

namespace Archive

open ObserverAccess.Archive ObserverPolicies
open ObserverAccess (Once)

/-- A question is available by postprocessing a returned value if its
truth cannot change while the value stays the same. -/
def derived (f : State → W) : Theory where
  carrier := {A | ∀ s t, f s = f t → (s ∈ A ↔ t ∈ A)}
  bot_mem' := fun _ _ _ => Iff.rfl
  compl_mem' := fun h _ _ e => not_congr (h _ _ e)
  supClosed' := fun _ h _ g _ _ e => or_congr (h _ _ e) (g _ _ e)
  infClosed' := fun _ h _ g _ _ e => and_congr (h _ _ e) (g _ _ e)

theorem derived_feasible {f : State → W} (h : Returns consume id f) :
    Feasible (derived f) := by
  classical
  intro A same
  let test (w : W) := decide (∃ x, x ∈ A ∧ f x = w)
  obtain ⟨d,hd⟩ := h.map test
  refine ⟨d, fun s => ?_⟩
  have eq : (interact consume d s).2 = test (f s) := hd s
  rw [eq]
  unfold test
  rw [decide_eq_true_eq]
  exact ⟨fun hs => ⟨s,hs,rfl⟩, fun ⟨x,hx,e⟩ => (same x s e).mp hx⟩

private theorem full_cut {f : State → W} (finite : (Set.range f).Finite)
    (good : Feasible (derived f)) :
    ∃ k, ∀ x u, depth k x = depth k u → ∀ y, f (x,y) = f (u,y) := by
  let _ := finite.fintype
  let fibre (w : Set.range f) := {s | f s = w.val}
  have allowed (w) : fibre w ∈ Reports.events full := by
    refine (once_iff.mp (good (fibre w) ?_)).1
    intro s t e
    exact iff_of_eq (congrArg (· = w.val) e)
  choose depthOf matchesAt using fun w => finite_full.mp (allowed w)
  refine ⟨Finset.univ.sup depthOf, fun x u eq y => ?_⟩
  let w := Set.rangeFactorization f (u,y)
  have le : depthOf w ≤ Finset.univ.sup depthOf := Finset.le_sup (Finset.mem_univ _)
  exact (matchesAt w x y u y (congrArg (truncate le) eq) rfl).mpr rfl

/-- Here, and not for arbitrary instruments, feasibility of all Boolean
postprocessings is enough to implement a finite-valued answer jointly. -/
theorem realizable_iff {f : State → W} :
    Returns consume id f ↔ (Set.range f).Finite ∧ Feasible (derived f) := by
  refine ⟨fun h => ⟨h.finite, derived_feasible h⟩, ?_⟩
  rintro ⟨finite,good⟩
  obtain ⟨k,same⟩ := full_cut finite good
  choose select localAt using good.common
  let table (x : Stream) : Question W :=
    .inr (select x, f (x, fun _ => false), f (x, fun _ => true))
  let rep (x : Stream) := splice (depth k x) emptyTape
  let d := build k (table ∘ rep)
  have compute : d.run = table ∘ rep :=
    run_build k _ fun p q h => congrArg table (congrArg (fun u => splice u emptyTape)
      (depth_eq_depth_iff.mpr h))
  have use (x y z : Stream) (eq : y (select x) = z (select x)) :
      f (x,y) = f (x,z) := by
    let A : Set State := {s | f s = f (x,z)}
    have mem : A ∈ derived f := fun _ _ e => iff_of_eq (congrArg (· = f (x,z)) e)
    exact (localAt x A mem y z eq).mpr rfl
  refine ⟨enact d, ?_⟩
  rintro ⟨x,y⟩
  rw [id_eq, enact_reply, compute, Function.comp_apply,
    same x (rep x) (depth_splice _ _).symm y]
  unfold table
  rw [respond]
  cases h : y (select (rep x))
  · exact (use _ y (fun _ => false) h).symm
  · exact (use _ y (fun _ => true) h).symm

theorem joint_iff {I : Type} [Finite I] (q : State → I → Bool) :
    Returns consume id q ↔ ∃ σ, ∀ i, {s | q s i = true} ∈ language σ := by
  constructor
  · intro h
    obtain ⟨σ, all⟩ := classification.mp (derived_feasible h)
    exact ⟨σ, fun i => all (show {s | q s i = true} ∈ derived q from
      fun _ _ e => iff_of_eq (congrArg (fun w : I → Bool => w i = true) e))⟩
  · rintro ⟨σ, h⟩
    let _ := Fintype.ofFinite I
    choose N determined using fun i => finite_full.mp (h i).1
    apply realizable_iff.mpr
    refine ⟨Set.toFinite _, fun A ha => feasible σ A ⟨finite_full.mpr ?_, ?_⟩⟩
    · refine ⟨Finset.univ.sup N, fun a b c d left right => ha _ _ ?_⟩
      funext i
      have le : N i ≤ Finset.univ.sup N := Finset.le_sup (Finset.mem_univ _)
      exact Bool.eq_iff_iff.mpr (determined i a b c d (congrArg (truncate le) left)
        (congrArg (truncate le) right))
    · intro x y z he
      exact ha _ _ (funext fun i => Bool.eq_iff_iff.mpr ((h i).2 x y z he))

theorem pairs_iff_joint {I : Type} [Finite I] (q : State → I → Bool) :
    (∀ i j, Once consume {s | q s i = true ∧ q s j = true}) ↔ Returns consume id q := by
  let events := Set.range (fun i => {s | q s i = true})
  rw [joint_iff]
  constructor
  · intro pairs
    have common : ∃ σ, ∀ A ∈ events, A ∈ language σ := by
      apply pair_policy.mp
      rintro _ ⟨i,rfl⟩ _ ⟨j,rfl⟩
      exact pairs i j
    obtain ⟨σ, all⟩ := common
    exact ⟨σ, fun i => all _ ⟨i,rfl⟩⟩
  · rintro ⟨σ, h⟩ i j
    exact feasible σ _ (BooleanSubalgebra.inf_mem (h i) (h j))

end Archive

namespace Memory

open ObserverAccess (prediction prediction_iff step_prediction)

variable {C : Type} (M : Instrument S)

/-- Preserve every finite result *and* transport the stored state of
the residual computation, so the client can continue. -/
def Exact (code : S → C) (next : Instrument C) : Prop :=
  ∀ (V : Type) (d : DecisionTree V) s,
    interact next d (code s) = Prod.map code id (interact M d s)

theorem exact_iff {code : S → C} {next : Instrument C} :
    Exact M code next ↔ ∀ i s, next i (code s) = Prod.map code id (M i s) := by
  constructor
  · intro h i s
    let d : DecisionTree Bool := .query i (.answer false) (.answer true)
    have one {T : Type} (N : Instrument T) (y : T) : interact N d y = N i y := by
      cases he : N i y with
      | mk t b => cases b <;> simp [d, interact, he]
    simpa only [one] using h Bool d s
  · intro h V d
    induction d with
    | answer => exact fun _ => rfl
    | query i l r hl hr =>
      intro s
      simp only [interact, h, Prod.map_fst, Prod.map_snd, id_eq]
      split
      · exact hr _
      · exact hl _

variable {M}

theorem Exact.separates {code : S → C} {next : Instrument C}
    (exact : Exact M code next) {s t : S} (e : code s = code t) :
    prediction M s = prediction M t := by
  apply (prediction_iff ..).mpr
  intro d
  have eq := exact Bool d s
  rw [e, exact Bool d t] at eq
  have answerEq := congrArg Prod.snd eq.symm
  exact answerEq

/-- Count distinguishable futures, not histories. Each distinct prediction
must have its own code. Conversely code each prediction once and transport
its successor. This is a set-theoretic minimum; the selection of representatives
is not an effective minimization algorithm for arbitrary instruments. -/
theorem exact_memory [Nonempty S] (M : Instrument S) (C : Type) :
    (∃ (code : S → C) (next : Instrument C), Exact M code next) ↔
      Nonempty (Set.range (prediction M) ↪ C) := by
  classical
  constructor
  · rintro ⟨code,next,ok⟩
    refine ⟨⟨fun p => code p.property.choose, ?_⟩⟩
    intro p q eq
    exact Subtype.ext (p.property.choose_spec.symm.trans
      ((ok.separates eq).trans q.property.choose_spec))
  · rintro ⟨embed⟩
    let code (s : S) := embed (Set.rangeFactorization (prediction M) s)
    let restore := Function.invFun code
    let next : Instrument C := fun i c => Prod.map code id (M i (restore c))
    refine ⟨code, next, (exact_iff _).mpr ?_⟩
    intro i s
    have e : code (restore (code s)) = code s := Function.invFun_eq ⟨s,rfl⟩
    have prior : prediction M (restore (code s)) = prediction M s :=
      congrArg Subtype.val (embed.injective e)
    have step := step_prediction M prior i
    exact Prod.ext (congrArg embed (Subtype.ext step.2)) step.1

theorem bits [Nonempty S] (M : Instrument S) (n : ℕ) :
    (∃ (code : S → Fin n → Bool) (next : Instrument (Fin n → Bool)), Exact M code next) ↔
      (Set.range (prediction M)).Finite ∧ (Set.range (prediction M)).ncard ≤ 2^n := by
  classical
  rw [exact_memory]
  constructor
  · rintro ⟨e⟩
    let finite := Finite.of_injective _ e.injective
    let _ := Fintype.ofFinite (Set.range (prediction M))
    exact ⟨finite, by simpa [Set.ncard, Nat.card_eq_fintype_card, Fintype.card_fun]
      using Fintype.card_le_of_embedding e⟩
  · rintro ⟨finite, le⟩
    let _ := finite.fintype
    apply Function.Embedding.nonempty_of_card_le
    simpa [Set.ncard, Nat.card_eq_fintype_card, Fintype.card_fun] using le

/-- A nonempty observer with an inexhaustible prediction algebra
cannot be reconstructed from finitely many bits alone. Reconsulting
an external store is a different operation. -/
theorem inexhaustible [Nonempty S] (M : Instrument S)
    (openEnded : Reports.Refinable (prediction M)) (n : ℕ) :
    ¬ ∃ (code : S → Fin n → Bool) (next : Instrument (Fin n → Bool)), Exact M code next := by
  intro small
  have finite := ((bits M n).mp small).1
  let _ := finite.fintype
  let s := Classical.arbitrary S
  have detect (u : Set.range (prediction M)) :
      ∃ k, depth k (prediction M s) = depth k u.val → prediction M s = u.val := by
    by_cases same : prediction M s = u.val
    · exact ⟨0,fun _ => same⟩
    obtain ⟨i,ne⟩ := Function.ne_iff.mp same
    exact ⟨i+1, fun eq => (ne (depth_eq_depth_iff.mp eq i (Nat.lt_succ_self _))).elim⟩
  choose horizon test using detect
  obtain ⟨t, same, ne⟩ := openEnded s (Finset.univ.sup horizon)
  let u := Set.rangeFactorization (prediction M) t
  have le : horizon u ≤ Finset.univ.sup horizon := Finset.le_sup (Finset.mem_univ _)
  exact ne (test u (congrArg (truncate le) same))

/-- The state is the entire history, newest first. The next signal is
encoded by the action. The answer reports whether a signal was seen. -/
def latch : Instrument (List Bool) := fun i h => ((i == 1) :: h, h.any id)
def compact : Instrument Bool := fun i b => ((i == 1) || b, b)

theorem one_bit : Exact latch (fun h => h.any id) compact := by
  rw [exact_iff]
  exact fun _ _ => rfl

theorem one_necessary [Subsingleton C] (code : List Bool → C) (next : Instrument C) :
    ¬ Exact latch code next := by
  intro h
  have same := h.separates (Subsingleton.elim (code []) (code [true]))
  exact Bool.false_ne_true (ObserverAccess.step_prediction latch same 0).1

/-- Add one family of observations: is the length exactly i? The
underlying history update is identical. -/
def timed : Instrument (List Bool) := fun i h =>
  ((i == 1) :: h, if i = 0 then h.any id else decide (h.length + 1 = i))

theorem time_forces_unbounded [Finite C] (code : List Bool → C) (next : Instrument C) :
    ¬ Exact timed code next := by
  intro h
  have embeds : Function.Injective (fun n => code (List.replicate n false)) := by
    intro i j e
    have same := h.separates e
    have atTime := (ObserverAccess.step_prediction timed same (j+1)).1
    simpa [timed] using atTime
  let _ := Finite.of_injective _ embeds
  exact not_finite ℕ

end Memory

end Mettapedia.GSLT.Dynamics.ObserverBundles
