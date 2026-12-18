module

public import Mettapedia.GSLT.Dynamics.ObserverAccess

/-!
# Which sets of single-run questions can form one Boolean language?

In the archive and specimen instrument, a single run may use the archive
to select a specimen bit. Boolean closure forces this choice to agree
between questions wherever both depend on the specimen. The criterion
is extensional: it does not license evaluating the two programs in sequence.
-/

@[expose] public section
set_option autoImplicit false

namespace Mettapedia.GSLT.Dynamics.ObserverPolicies

open Mettapedia.Logic.Metaphysics.Ultrainfinite DecisionTree
open ObserverAccess ObserverAccess.Archive

abbrev Event := Set State
abbrev Theory := BooleanSubalgebra Event

/-- At this archive, only the indicated specimen coordinate matters.
A question independent of the specimen satisfies this at every index. -/
def Local (A : Event) (x : Stream) (i : ℕ) : Prop :=
  ∀ y z : Stream, y i = z i → ((x,y) ∈ A ↔ (x,z) ∈ A)

def Varies (A : Event) (x : Stream) : Prop :=
  ∃ y z, (x,y) ∈ A ∧ (x,z) ∉ A

variable {A B : Event} {i j : ℕ} {x : Stream}

theorem Local.unique (varies : Varies A x) (hi : Local A x i) (hj : Local A x j) :
    i = j := by
  obtain ⟨y,z,yes,no⟩ := varies
  by_contra ne
  exact no ((hj (Function.update y j (z j)) z (Function.update_self ..)).mp
    ((hi y _ (Function.update_of_ne ne _ _).symm).mp yes))

theorem local_of_constant (fixed : ¬ Varies A x) (i : ℕ) : Local A x i := by
  intro y z _
  exact ⟨fun h => by_contra fun k => fixed ⟨y,z,h,k⟩,
    fun h => by_contra fun k => fixed ⟨z,y,h,k⟩⟩

theorem once_local (h : Once consume A) (x : Stream) : ∃ i, Local A x i := by
  obtain ⟨d,h⟩ := h
  have eq (y : Stream) : (x,y) ∈ A ↔
      (respond x y ((prepare d).run x)).2 = true := by rw [h, one_question]
  rcases pick : (prepare d).run x with a | ⟨i,l,r⟩
  · exact ⟨0, fun y z _ => by rw [eq, eq, pick]; rfl⟩
  · exact ⟨i, fun y z same => by rw [eq, eq, pick, respond, respond, same]⟩

/-- The selected indices need not be uniformly computable in the
archive. A *single* finite event only needs a finite table of them. -/
theorem once_iff :
    Once consume A ↔ A ∈ Reports.events full ∧ ∀ x, ∃ i, Local A x i := by
  classical
  constructor
  · intro h
    exact ⟨fresh_exact ▸ Once.event consume h, once_local h⟩
  · rintro ⟨mem, localAt⟩
    obtain ⟨k, hk⟩ := finite_full.mp mem
    choose sel use using localAt
    let table (x : Stream) : Question Bool :=
      .inr (sel x, decide ((x, fun _ => false) ∈ A), decide ((x, fun _ => true) ∈ A))
    let rep (x : Stream) := splice (depth k x) emptyTape
    let d := build k (table ∘ rep)
    have runTable : d.run = table ∘ rep :=
      run_build k _ fun p q h => congrArg table (congrArg (fun u => splice u emptyTape)
        (depth_eq_depth_iff.mpr h))
    refine ⟨enact d, ?_⟩
    rintro ⟨x, y⟩
    rw [enact_reply, runTable, Function.comp_apply,
      hk x y (rep x) y (depth_splice _ _).symm rfl]
    let z := rep x
    cases b : y (sel z)
    · simpa [table, respond, b, z] using use z y (fun _ => false) b
    · simpa [table, respond, b, z] using use z y (fun _ => true) b

/-- A conjunction cannot hide two genuinely different consumable
coordinates. Change each one while fixing the proposed single answer. -/
theorem synchronized (ha : Varies A x) (hb : Varies B x)
    (hi : Local A x i) (hj : Local B x j) (one : Once consume (A ∩ B)) : i = j := by
  by_contra diff
  obtain ⟨k, hk⟩ := once_local one x
  obtain ⟨y, u, ay, nu⟩ := ha
  obtain ⟨z, v, bz, nv⟩ := hb
  let w := Function.update y j (z j)
  have both : (x,w) ∈ A ∩ B :=
    ⟨(hi _ w (Function.update_of_ne diff _ _).symm).mp ay,
      (hj w _ (Function.update_self ..)).mpr bz⟩
  have ki : k = i := by
    by_contra ne
    have e := (hk (Function.update w i (u i)) w (Function.update_of_ne ne _ _)).mpr both
    exact nu ((hi _ u (Function.update_self ..)).mp e.1)
  have e := (hk (Function.update w j (v j)) w
    (Function.update_of_ne (show k ≠ j by rwa [ki]) _ _)).mpr both
  exact nv ((hj _ v (Function.update_self ..)).mp e.2)

/-- A policy is a mathematical assignment; continuity is not assumed. -/
def language (σ : Stream → ℕ) : Theory where
  carrier := {A | A ∈ Reports.events full ∧ ∀ x, Local A x (σ x)}
  bot_mem' := ⟨BooleanSubalgebra.bot_mem, fun _ _ _ _ => Iff.rfl⟩
  compl_mem' := fun h =>
    ⟨BooleanSubalgebra.compl_mem h.1, fun x y z e => not_congr (h.2 x y z e)⟩
  supClosed' := fun _ h _ k =>
    ⟨BooleanSubalgebra.sup_mem h.1 k.1,
      fun x y z e => or_congr (h.2 x y z e) (k.2 x y z e)⟩
  infClosed' := fun _ h _ k =>
    ⟨BooleanSubalgebra.inf_mem h.1 k.1,
      fun x y z e => and_congr (h.2 x y z e) (k.2 x y z e)⟩

def Feasible (L : Theory) := ∀ A ∈ L, Once consume A

theorem feasible (σ : Stream → ℕ) : Feasible (language σ) :=
  fun _ h => once_iff.mpr ⟨h.1, fun x => ⟨σ x, h.2 x⟩⟩

variable {L K : Theory}

theorem common_of_pairs {L : Set Event}
    (pairs : ∀ A ∈ L, ∀ B ∈ L, Once consume (A ∩ B)) (x : Stream) :
    ∃ i, ∀ A ∈ L, Local A x i := by
  have h (A) (ha : A ∈ L) : Once consume A := by simpa using pairs A ha A ha
  by_cases use : ∃ A ∈ L, Varies A x
  · obtain ⟨A, ha, varies⟩ := use
    obtain ⟨i, hi⟩ := once_local (h _ ha) x
    refine ⟨i, fun B hb => ?_⟩
    by_cases v : Varies B x
    · obtain ⟨j, hj⟩ := once_local (h _ hb) x
      have one := pairs A ha B hb
      exact (synchronized varies v hi hj one).symm ▸ hj
    · exact local_of_constant v _
  · exact ⟨0, fun A ha => local_of_constant (fun v => use ⟨A,ha,v⟩) _⟩

theorem Feasible.common (h : Feasible L) (x : Stream) :
    ∃ i, ∀ A ∈ L, Local A x i :=
  common_of_pairs (L := L) (fun _ ha _ hb => h _ (BooleanSubalgebra.inf_mem ha hb)) x

/-- No assumption that the offered family is already Boolean. Even for
infinitely many events, testing every binary conjunction suffices here. -/
theorem pair_policy {F : Set Event} :
    (∀ A ∈ F, ∀ B ∈ F, Once consume (A ∩ B)) ↔
      ∃ σ, ∀ A ∈ F, A ∈ language σ := by
  constructor
  · intro pairs
    choose σ common using common_of_pairs pairs
    refine ⟨σ, fun A h => ⟨?_, fun x => common x A h⟩⟩
    exact (once_iff.mp (by simpa using pairs A h A h)).1
  · rintro ⟨σ, all⟩ A ha B hb
    exact feasible σ _ (BooleanSubalgebra.inf_mem (all A ha) (all B hb))

/-- All Boolean languages of single-use events, not just fixed menus. -/
theorem classification : Feasible L ↔ ∃ σ, L ≤ language σ := by
  constructor
  · intro h
    choose σ common using h.common
    exact ⟨σ, fun A ha => ⟨(once_iff.mp (h A ha)).1, fun x => common x A ha⟩⟩
  · rintro ⟨σ, sub⟩
    exact fun A h => feasible σ A (sub h)

theorem reusable_in_every (σ : Stream → ℕ) :
    reusable consume ≤ language σ := by
  intro A h
  have fullMem := (once_iff.mp (reusable_once consume h)).1
  rw [reusable_exact, Reports.finite_event] at h
  obtain ⟨_, hk⟩ := h
  exact ⟨fullMem, fun x y z _ => hk (x,y) (x,z) rfl⟩

/-- The two operational disciplines are the union and the intersection
of the very same parameterized languages. The union is not a subalgebra. -/
theorem some_language : (∃ σ, A ∈ language σ) ↔ Once consume A := by
  constructor
  · rintro ⟨σ, h⟩
    exact feasible σ A h
  · intro h
    choose σ reads using once_local h
    exact ⟨σ, (once_iff.mp h).1, reads⟩

theorem every_language : (∀ σ, A ∈ language σ) ↔ A ∈ reusable consume := by
  refine ⟨fun h => ?_, fun h σ => reusable_in_every σ h⟩
  have zero := h (fun _ => 0)
  have one := h (fun _ => 1)
  have constant (x : Stream) : ¬ Varies A x :=
    fun v => Nat.zero_ne_one (Local.unique v (zero.2 x) (one.2 x))
  obtain ⟨n, same⟩ := finite_full.mp zero.1
  have ignore (x y : Stream) : (x,y) ∈ A ↔ (x,emptyTape) ∈ A := by
    exact ⟨fun h => by_contra fun k => constant x ⟨y, emptyTape, h, k⟩,
      fun h => by_contra fun k => constant x ⟨emptyTape, y, h, k⟩⟩
  rw [reusable_exact, Reports.finite_event]
  refine ⟨n, ?_⟩
  rintro ⟨x,y⟩ ⟨u,v⟩ eq
  exact (ignore x y).trans ((same x emptyTape u emptyTape eq rfl).trans (ignore u v).symm)

/-- A usable policy decision has a finite local certificate. -/
def Licensed (σ : Stream → ℕ) (x : Stream) (i : ℕ) : Prop :=
  ∃ k, ∀ u, depth k u = depth k x → σ u = i

variable {σ τ : Stream → ℕ}

theorem Licensed.atPoint (h : Licensed σ x i) : σ x = i := by
  obtain ⟨_, hk⟩ := h
  exact hk _ rfl

theorem Licensed.around (h : Licensed σ x i) :
    ∃ k, ∀ u, depth k u = depth k x → Licensed σ u i := by
  obtain ⟨k, hk⟩ := h
  exact ⟨k, fun _ e => ⟨k, fun v h => hk v (h.trans e)⟩⟩

theorem licensed_of_varies (h : A ∈ language σ) (v : Varies A x) :
    Licensed σ x (σ x) := by
  obtain ⟨k, same⟩ := finite_full.mp h.1
  refine ⟨k, fun z he => ?_⟩
  have move (y : Stream) := same x y z y he.symm rfl
  have atZ : Local A x (σ z) := fun y w eq =>
    (move y).trans ((h.2 z y w eq).trans (move w).symm)
  exact Local.unique v atZ (h.2 x)

def test (k : ℕ) (x : Stream) (i : ℕ) : Event :=
  {s | depth k s.1 = depth k x ∧ s.2 i = true}

theorem test_mem {k : ℕ} (h : ∀ u, depth k u = depth k x → σ u = i) :
    test k x i ∈ language σ := by
  constructor
  · apply finite_full.mpr
    refine ⟨max k (i+1), fun a b c d left right => ?_⟩
    have e : depth k a = depth k c := congrArg (truncate (le_max_left k (i+1))) left
    have f := depth_eq_depth_iff.mp right i (lt_max_of_lt_right (Nat.lt_succ_self _))
    simp [test, e, f]
  · intro z a b same
    by_cases hz : depth k z = depth k x
    · rw [h z hz] at same
      simp [test, same]
    · simp [test, hz]

theorem test_varies (k : ℕ) (x : Stream) (i : ℕ) : Varies (test k x i) x :=
  ⟨(fun _ => true), (fun _ => false), ⟨rfl,rfl⟩, fun h => Bool.false_ne_true h.2⟩

/-- The order on languages sees precisely the *locally certified*
choices. Two set-theoretic assignments may present the same language. -/
theorem inclusion_iff :
    language σ ≤ language τ ↔ ∀ x i, Licensed σ x i → Licensed τ x i := by
  constructor
  · intro sub x i h
    obtain ⟨k, hk⟩ := h
    have mem := sub (test_mem hk)
    have varies := test_varies k x i
    have localTest : Local (test k x i) x i := by
      intro y z e
      simp [test, e]
    exact (Local.unique varies (mem.2 x) localTest) ▸ licensed_of_varies mem varies
  · intro inc A h
    refine ⟨h.1, fun x => ?_⟩
    by_cases v : Varies A x
    · have e := (inc _ _ (licensed_of_varies h v)).atPoint
      rw [e]
      exact h.2 x
    · exact local_of_constant v _

def Saturated (σ : Stream → ℕ) : Prop :=
  ∀ x i, (∃ n, ∀ y, depth n y = depth n x → ∀ j, Licensed σ y j → j = i) →
    Licensed σ x i

/-- Fill one finite region on which all previously usable choices agree.
Unobservable choices on its boundary need not be preserved. -/
theorem extend_region {k : ℕ} (compatible :
    ∀ y, depth k y = depth k x → ∀ j, Licensed σ y j → j = i) :
    ∃ τ, language σ ≤ language τ ∧ Licensed τ x i := by
  let τ : Stream → ℕ := fun y => if depth k y = depth k x then i else σ y
  refine ⟨τ, inclusion_iff.mpr ?_, k, fun y h => by simp [τ, h]⟩
  intro u j hj
  obtain ⟨n, around⟩ := hj.around
  refine ⟨max k n, fun v h => ?_⟩
  have he : depth k v = depth k u := congrArg (truncate (le_max_left k n)) h
  have active := around v (congrArg (truncate (le_max_right k n)) h)
  by_cases inside : depth k u = depth k x
  · simp [τ, he, inside, compatible u inside j hj]
  · simp [τ, he, inside, active.atPoint]

/-- Maximal in the partially ordered set of Boolean languages all of
whose predicates can be implemented in one run. -/
theorem maximal_iff :
    Maximal Feasible (language σ) ↔ Saturated σ := by
  constructor
  · rintro maximal x i ⟨_, h⟩
    obtain ⟨τ, sub, atX⟩ := extend_region h
    exact inclusion_iff.mp (maximal.2 (feasible τ) sub) x i atX
  · refine fun full => ⟨feasible _, ?_⟩
    intro K good sub
    obtain ⟨τ, inc⟩ := classification.mp good
    have old := inclusion_iff.mp (sub.trans inc)
    apply inc.trans
    apply inclusion_iff.mpr
    rintro x i ⟨n, hn⟩
    exact full x i ⟨n, fun y e j h => (old y j h).atPoint.symm.trans (hn y e)⟩

theorem maximal_classification :
    Maximal Feasible L ↔ ∃ σ, Saturated σ ∧ L = language σ := by
  constructor
  · intro h
    obtain ⟨σ, inc⟩ := classification.mp h.1
    have eq := le_antisymm inc (h.2 (feasible σ) inc)
    exact ⟨σ, maximal_iff.mp (eq ▸ h), eq⟩
  · rintro ⟨_, h, rfl⟩
    exact maximal_iff.mpr h

theorem maximal_of_locally_decided (total : ∀ x, Licensed σ x (σ x)) :
    Maximal Feasible (language σ) := by
  apply maximal_iff.mpr
  rintro x i ⟨n, agrees⟩
  exact (agrees x rfl _ (total x)) ▸ total x

theorem constant_maximal (i : ℕ) : Maximal Feasible (language (fun _ => i)) :=
  maximal_of_locally_decided fun _ => ⟨0, fun _ _ => rfl⟩

theorem no_common_extension (diff : i ≠ j) (good : Feasible K)
    (left : language (fun _ => i) ≤ K) (right : language (fun _ => j) ≤ K) : False := by
  have eq := left.trans ((constant_maximal j).2 good right)
  have he := (inclusion_iff.mp eq emptyTape i ⟨0, fun _ _ => rfl⟩).atPoint
  exact diff he.symm

theorem no_greatest : ¬ ∃ L, Feasible L ∧ ∀ K, Feasible K → K ≤ L := by
  rintro ⟨L, good, greatest⟩
  exact no_common_extension Nat.zero_ne_one good (greatest _ (feasible _))
    (greatest _ (feasible _))

open Mettapedia.Logic.Metaphysics

/-- All languages between the archive and the complete space of finite
observations are atomless. The unused part of the archive can split
any proposed atom, independently of the specimen. -/
theorem models_between (below : reusable consume ≤ L)
    (above : L ≤ Reports.events full) (domain : Set (Set L)) :
    SatTheory domain T_UI := by
  rw [Reports.event_model_iff]
  intro A ne
  obtain ⟨⟨x,y⟩, h⟩ := Set.nonempty_iff_ne_empty.mpr
    (show (A.val : Set State) ≠ ∅ from fun e => ne (Subtype.ext e))
  obtain ⟨k, same⟩ := finite_full.mp (above A.2)
  let z := Function.update x k (!x k)
  have he : depth k x = depth k z :=
    depth_eq_depth_iff.mpr fun i hi => (Function.update_of_ne hi.ne _ _).symm
  have hz := (same x y z y he rfl).mp h
  let B : Event := {s | s.1 k = x k}
  have allowed : B ∈ L := by
    apply below
    rw [reusable_exact, Reports.finite_event]
    refine ⟨k+1, fun p q eq => ?_⟩
    exact iff_of_eq (congrArg (· = x k) (depth_eq_depth_iff.mp eq k (Nat.lt_succ_self _)))
  refine ⟨A ⊓ ⟨B, allowed⟩, ?_, inf_lt_left.mpr ?_⟩
  · intro empty
    have mem : (x,y) ∈ (A ⊓ (⟨B,allowed⟩ : L)).val := ⟨h,rfl⟩
    rw [empty] at mem
    exact mem
  · intro sub
    have eq : z k = x k := sub hz
    simp [z] at eq

theorem every_policy_models (σ : Stream → ℕ) (domain : Set (Set (language σ))) :
    SatTheory domain T_UI :=
  models_between (reusable_in_every σ) (fun _ h => h.1) domain

section FirstSignal

def First (x : Stream) (i : ℕ) := x i = true ∧ ∀ j < i, x j = false

open Classical in
/-- A set-theoretic completion of "use the position of the first signal".
The choice made on an infinite silence should have no observable effect. -/
noncomputable def firstOr (defaultIndex : ℕ) (x : Stream) :=
  if h : ∃ i, x i = true then Nat.find h else defaultIndex

theorem First.agree (h : First x i) {y : Stream} (e : depth (i+1) y = depth (i+1) x) :
    First y i := by
  have he := depth_eq_depth_iff.mp e
  exact ⟨(he i (Nat.lt_succ_self _)).trans h.1, fun j lt =>
    (he j (by omega)).trans (h.2 _ lt)⟩

theorem First.value (h : First x i) (b : ℕ) : firstOr b x = i := by
  unfold firstOr
  split
  next existsSignal =>
    apply le_antisymm (Nat.find_min' existsSignal h.1)
    exact le_of_not_gt fun lt =>
      Bool.false_ne_true ((h.2 _ lt).symm.trans (Nat.find_spec existsSignal))
  next absent => exact (absent ⟨_, h.1⟩).elim

theorem First.licensed (h : First x i) (b : ℕ) : Licensed (firstOr b) x i :=
  ⟨i+1, fun _ e => (h.agree e).value b⟩

/-- After any silence of length k there are two arbitrarily late,
incompatible and individually certified choices. -/
theorem late_signal {k : ℕ} (le : k ≤ i) :
    ∃ x, depth k x = depth k emptyTape ∧ First x i := by
  refine ⟨Function.update emptyTape i true,
    depth_eq_depth_iff.mpr (fun j lt => Function.update_of_ne (by omega : j ≠ i) _ _),
    Function.update_self .., fun j lt => ?_⟩
  exact Function.update_of_ne lt.ne _ _

theorem silence_gap (b k i : ℕ) :
    ∃ y j, depth k y = depth k emptyTape ∧ Licensed (firstOr b) y j ∧ j ≠ i := by
  obtain ⟨y, eq, late⟩ := late_signal (show k ≤ k+i+1 by omega)
  exact ⟨y, _, eq, late.licensed b, by omega⟩

theorem silence_unlicensed (b i : ℕ) : ¬ Licensed (firstOr b) emptyTape i := by
  rintro ⟨k, hk⟩
  obtain ⟨y, j, e, licensed, ne⟩ := silence_gap b k i
  exact ne (licensed.atPoint.symm.trans (hk y e))

open Classical in
theorem signal_cases (x : Stream) : x = emptyTape ∨ ∃ i, First x i := by
  by_cases h : ∃ i, x i = true
  · exact Or.inr ⟨Nat.find h, Nat.find_spec h,
      fun _ lt => Bool.eq_false_iff.mpr (Nat.find_min h lt)⟩
  · exact Or.inl (funext fun i => Bool.eq_false_iff.mpr (fun hi => h ⟨i,hi⟩))

theorem signal_iff (b : ℕ) :
    Licensed (firstOr b) x i ↔ First x i := by
  refine ⟨fun h => ?_, fun h => h.licensed b⟩
  rcases signal_cases x with rfl | ⟨j,hj⟩
  · exact (silence_unlicensed b i h).elim
  · exact (hj.value b).symm.trans h.atPoint ▸ hj

theorem signal_maximal (b : ℕ) : Maximal Feasible (language (firstOr b)) := by
  apply maximal_iff.mpr
  rintro x i ⟨k, compatible⟩
  rcases signal_cases x with rfl | ⟨j,hj⟩
  · obtain ⟨y, j, e, licensed, ne⟩ := silence_gap b k i
    exact (ne (compatible y e j licensed)).elim
  · exact (compatible x rfl j (hj.licensed b)) ▸ hj.licensed b

theorem irrelevant_default (b c : ℕ) : language (firstOr b) = language (firstOr c) :=
  le_antisymm (inclusion_iff.mpr fun _ _ h => ((signal_iff b).mp h).licensed c)
    (inclusion_iff.mpr fun _ _ h => ((signal_iff c).mp h).licensed b)

/-- No total finite choice of address can even *cover* this language.
This does not prevent finite programs for each of its events. -/
theorem no_total_selector (b : ℕ) :
    ¬ ∃ d : DecisionTree ℕ, language (firstOr b) ≤ language d.run := by
  rintro ⟨d, inc⟩
  have inv := (signal_maximal b).2 (feasible _) inc
  exact silence_unlicensed b _ (inclusion_iff.mp inv emptyTape (d.run emptyTape)
    ⟨d.reach, fun _ e => d.run_eq_of_agree (depth_eq_depth_iff.mp e)⟩)

/-- An executable progressive selector. Stop on the first signal;
exhausting the budget is silence, not a default choice. -/
def listen : ℕ → DecisionTree (Option ℕ)
  | 0 => .answer none
  | k+1 => (listen k).bind fun r => match r with
    | some i => .answer (some i)
    | none => .query k (.answer none) (.answer (some k))

theorem listen_none (k : ℕ) (x : Stream) :
    (listen k).run x = none ↔ ∀ i < k, x i = false := by
  induction k with
  | zero => simp [listen, run]
  | succ k ih =>
    rw [listen, run_bind, Nat.forall_lt_succ_right, ← ih]
    cases (listen k).run x <;> cases h : x k <;> simp [run, h]

theorem listen_sound (k : ℕ) {x : Stream} {i : ℕ} (h : (listen k).run x = some i) :
    First x i ∧ i < k := by
  induction k generalizing i with
  | zero => contradiction
  | succ k ih =>
    rw [listen, run_bind] at h
    cases prev : (listen k).run x with
    | some j =>
      rw [prev] at h
      cases h
      exact ⟨(ih prev).1, Nat.lt_succ_of_lt (ih prev).2⟩
    | none =>
      rw [prev] at h
      change cond (x k) (some k) none = some i at h
      cases yes : x k <;> simp [yes] at h
      subst i
      refine ⟨⟨yes, fun j lt => ?_⟩, Nat.lt_succ_self _⟩
      exact (listen_none ..).mp prev j lt

theorem listen_iff (k : ℕ) (x : Stream) (i : ℕ) :
    (listen k).run x = some i ↔ First x i ∧ i < k := by
  refine ⟨listen_sound k, ?_⟩
  rintro ⟨first, lt⟩
  cases h : (listen k).run x with
  | none => exact (Bool.false_ne_true (((listen_none ..).mp h i lt).symm.trans first.1)).elim
  | some j =>
    exact congrArg some (((listen_sound k h).1.value 0).symm.trans (first.value 0))

theorem listen_persists {k l : ℕ} (le : k ≤ l) (h : (listen k).run x = some i) :
    (listen l).run x = some i :=
  (listen_iff ..).mpr ⟨(listen_sound _ h).1, lt_of_lt_of_le (listen_sound _ h).2 le⟩

/-- An event decided with k bits of each tape cannot need a specimen
coordinate at or beyond k. -/
theorem local_below {k : ℕ}
    (cut : ∀ a b c d, depth k a = depth k c → depth k b = depth k d →
        ((a,b) ∈ A ↔ (c,d) ∈ A))
    (v : Varies A x) (h : Local A x i) : i < k := by
  obtain ⟨y,z,yes,no⟩ := v
  by_contra le
  let w := Function.update y i (z i)
  have he : depth k y = depth k w :=
    depth_eq_depth_iff.mpr fun j lt => (Function.update_of_ne (by omega : j ≠ i) _ _).symm
  exact no ((h w z (Function.update_self ..)).mp ((cut x y x w rfl he).mp yes))

/-- The non-uniform policy is the increasing union of its executable
stages. The budget belongs to the event, not to the universe. -/
theorem finite_stage (b : ℕ) :
    A ∈ language (firstOr b) ↔ A ∈ Reports.events full ∧
      ∃ k, ∀ x, Varies A x → ∃ i, (listen k).run x = some i ∧ Local A x i := by
  constructor
  · intro h
    obtain ⟨k, cut⟩ := finite_full.mp h.1
    refine ⟨h.1, k, fun x v => ⟨_, ?_, h.2 x⟩⟩
    exact (listen_iff ..).mpr ⟨(signal_iff b).mp (licensed_of_varies h v),
      local_below cut v (h.2 x)⟩
  · rintro ⟨mem, k, atStage⟩
    refine ⟨mem, fun x => ?_⟩
    by_cases v : Varies A x
    · obtain ⟨i, hit, reads⟩ := atStage x v
      rw [(listen_sound k hit).1.value b]
      exact reads
    · exact local_of_constant v _

end FirstSignal

end Mettapedia.GSLT.Dynamics.ObserverPolicies
