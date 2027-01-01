module

public import Mettapedia.Machines.ConstraintPropagation.LinearSums

/-!
# The same unknown at several places

A constraint has places, and `e` says which unknown stands at each of them. If an unknown stands at
two places, the constraint is another one than for two different unknowns.

* One can treat the places as if they were different unknowns and take from an unknown what it loses
  at any of its places (`through`). This has the right law with both halves (`through_rests`), and
  it wakes for the same views (`through_listens`).
* It can miss something. The strongest propagator for the constraint with its places filled says at
  least as much (`through_le_common`). For a sum this means to collect the coefficients of equal
  unknowns first (`filled_sumIn`, `collect_first`). In `x - x ≤ -1` nothing is left of the
  unknown, and the constraint is false at once, whereas the places by themselves see nothing
  (`same_unknown_not_seen`). What cancels has to be left out (`zero_left_out`).

**Two unknowns become one.** Now `e` says for each old unknown which one stands for it.

* Their knowledge is joined (`joined`). This is the least that keeps all that was known
  (`joined_galois`), and what is open afterwards are the worlds that were open before and give the
  merged unknowns one value (`open_joined`, `merged_solutions`).
* Who waits for either waits for the one (`waitsAfter`, `waitsAfter_enough`). A propagator has to be
  woken if its view has changed (`quiet_after_merge`). It also has to be woken if two of its own
  unknowns have become one, though no domain has changed: `x ≠ y` fails then
  (`domains_not_enough`).
* All this is again adding knowledge. What is known consists of the domains and of which unknowns
  are the same (`Merged`). That two are the same is told like any other fact (`bind_rests`), and to
  join the domains of equal unknowns is a propagator whose law always holds (`share_rests`). It gives
  what the one unknown has that stands for them (`share_eq_joined`). So
  merging can take place at any time between other steps, and the results about runs, waking and
  going back hold for it.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Machines.ConstraintPropagation.SharedUnknowns

open RestingPoints

section Places

variable {Q R V : Type*} (e : Q → R)

/-- The law of a constraint whose places are filled by `e`. -/
def filled (law : Set (Q → V)) : Set (R → V) := {w | w ∘ e ∈ law}

/-- What is known at each place. -/
def atPlaces (D : Domains fun _ : R => V) : Domains fun _ : Q => V :=
  OrderDual.toDual fun q => D.ofDual (e q)

theorem atPlaces_monotone : Monotone (atPlaces (V := V) e) := fun _ _ more q => more (e q)

theorem atPlaces_single (w : R → V) : atPlaces e (single w) = single (w ∘ e) := rfl

/-- The places on their own: an unknown loses what it loses at any of its places. -/
def through (p : Propagator (Domains fun _ : Q => V)) : Propagator (Domains fun _ : R => V) where
  apply D := OrderDual.toDual fun r =>
    {v ∈ D.ofDual r | ∀ q, e q = r → v ∈ (p.apply (atPlaces e D)).ofDual q}
  monotone_apply _ _ more r _ stays := ⟨more r stays.1, fun q same =>
    p.monotone_apply (atPlaces_monotone e more) q (stays.2 q same)⟩
  le_apply _ _ _ stays := stays.1

variable {e} {p : Propagator (Domains fun _ : Q => V)}

theorem through_eq_iff {D : Domains fun _ : R => V} :
    (through e p).apply D = D ↔ p.apply (atPlaces e D) = atPlaces e D := by
  constructor
  · refine fun quiet => le_antisymm (fun q v here => ?_) (p.le_apply _)
    exact (show v ∈ ((through e p).apply D).ofDual (e q) by rw [quiet]; exact here).2 q rfl
  · refine fun quiet => le_antisymm (fun r v here => ⟨here, ?_⟩) ((through e p).le_apply _)
    rintro q rfl
    rw [quiet]
    exact here

/-- Both halves carry over: it rests where the filled law holds, and nowhere else. -/
theorem through_rests {law : Set (Q → V)} (own : rests single p.apply = law) :
    rests single (through e p).apply = filled e law := by
  subst own
  exact Set.ext fun w => through_eq_iff

theorem through_listens {E : Type*} {view : (Domains fun _ : Q => V) → E}
    (listens : Listens p.apply view) : Listens (through e p).apply (view ∘ atPlaces e) :=
  fun _ _ more same quiet => through_eq_iff.mpr
    (listens (atPlaces_monotone e more) same (through_eq_iff.mp quiet))

/-- If no solution is lost at the places, none is lost for the filled law. -/
theorem through_keeps {law : Set (Q → V)} (keeps : Keeps single law p.apply) :
    Keeps single (filled e law) (through e p).apply := by
  rintro D w ⟨possible, solution⟩
  refine mem_open.mpr fun r => ⟨mem_open.mp possible r, ?_⟩
  rintro q rfl
  exact mem_open.mp (keeps (atPlaces e D) ⟨mem_open.mpr fun q => mem_open.mp possible (e q), solution⟩) q

/-- The strongest propagator for the filled law says at least as much. -/
theorem through_le_common {law : Set (Q → V)} (keeps : Keeps single law p.apply)
    (D : Domains fun _ : R => V) :
    (through e p).apply D ≤ (common single (filled e law)).apply D :=
  common_strongest single (through_keeps keeps) D

/-- If different places have different unknowns, it says no more about them. The unknowns that stand
nowhere need a value. -/
theorem through_exact (different : Function.Injective e) (law : Set (Q → V))
    {D : Domains fun _ : R => V} (full : ∀ r, (D.ofDual r).Nonempty) (q : Q) :
    ((through e (common single law)).apply D).ofDual (e q) =
      ((common single (filled e law)).apply D).ofDual (e q) := by
  classical
  refine Set.ext fun v => ?_
  rw [domain_consistency]
  constructor
  · rintro ⟨-, stays⟩
    obtain ⟨w, solution, fits, rfl⟩ := (domain_consistency law _ q v).mp (stays q rfl)
    choose u hu using full
    refine ⟨Function.extend e w u, ?_, fun r => ?_, different.extend_apply w u q⟩
    · rwa [filled, Set.mem_ofPred_eq, Function.extend_comp different w u]
    · by_cases h : ∃ q, e q = r
      · obtain ⟨q, rfl⟩ := h
        rw [different.extend_apply]
        exact fits q
      · rw [Function.extend_apply' _ _ _ h]
        exact hu r
  · rintro ⟨w, solution, fits, rfl⟩
    refine ⟨fits (e q), fun q' same => ?_⟩
    obtain rfl := different same
    exact (domain_consistency law _ q' _).mpr ⟨w ∘ e, solution, fun q => fits (e q), rfl⟩

end Places

section Sums

open LinearSums Finset

variable {Q R : Type*} [Fintype Q] [Fintype R] [DecidableEq R] (e : Q → R) (a : Q → ℤ)

/-- The coefficient of an unknown is what its places have together. -/
def collected (r : R) : ℤ := ∑ q with e q = r, a q

/-- Collecting does not change the law. -/
theorem filled_sumIn (B : Set ℤ) : filled e (sumIn a B) = sumIn (collected e a) B := by
  refine Set.ext fun w => ?_
  have same : ∑ q, a q * w (e q) = ∑ r, collected e a r * w r := by
    rw [← sum_fiberwise univ e]
    refine sum_congr rfl fun r _ => ?_
    rw [collected, sum_mul]
    exact sum_congr rfl fun q hq => by rw [(mem_filter.mp hq).2]
  change ∑ q, a q * w (e q) ∈ B ↔ ∑ r, collected e a r * w r ∈ B
  rw [same]

/-- To collect first is at least as strong as to look at each place. -/
theorem collect_first (B : Set ℤ) (D : Sets R) :
    (through e (common single (sumIn a B))).apply D ≤
      (common single (sumIn (collected e a) B)).apply D :=
  filled_sumIn e a B ▸ through_le_common (common_keeps single _) D

omit [Fintype R] [DecidableEq R] in
/-- An unknown whose coefficient has become `0` can be left out. If all have, there is no unknown
left, and the constraint has to be decided at once. -/
theorem zero_left_out (B : Set ℤ) :
    sumIn a B = filled Subtype.val (sumIn (fun q : {q // a q ≠ 0} => a q) B) := by
  refine Set.ext fun w => ?_
  have same : ∑ q, a q * w q = ∑ q : {q // a q ≠ 0}, a q * w q := by
    rw [← sum_subtype (univ.filter fun q => a q ≠ 0) (by simp) (fun q => a q * w q)]
    exact (sum_subset (filter_subset _ _) fun q _ out => by simp_all).symm
  change ∑ q, a q * w q ∈ B ↔ ∑ q : {q // a q ≠ 0}, a q * w q ∈ B
  rw [same]

/-- In `x - x ≤ -1` the two places by themselves see nothing if `x` is unbounded, and in `x ≠ x`
they never do. Collected, both constraints fail at once. -/
theorem same_unknown_not_seen :
    let D : Domains fun _ : Unit => ℤ := OrderDual.toDual fun _ => Set.univ
    let e : Fin 2 → Unit := fun _ => ()
    (through e (common single (atMost ![1, -1] (-1)))).apply D = D ∧
    (through e (common single (differs ![1, -1] 0))).apply D = D ∧
    (common single (filled e (atMost ![1, -1] (-1)))).apply D = ⊤ ∧
    (common single (filled e (differs ![1, -1] 0))).apply D = ⊤ := by
  intro D e
  have full (q : Fin 2) : ((atPlaces e D).ofDual q).Nonempty := Set.univ_nonempty
  have zero (w : Unit → ℤ) : ∑ q, ![1, -1] q * (w ∘ e) q = 0 := by
    rw [Fin.sum_univ_two]
    change 1 * w () + -1 * w () = 0
    ring
  refine ⟨through_eq_iff.mpr ?_, through_eq_iff.mpr ?_, common_eq_top single ?_,
    common_eq_top single ?_⟩
  · rw [← trim_eq_common]
    refine OrderDual.ofDual.injective (funext fun i => ?_)
    have other : 1 - i ≠ i := by fin_cases i <;> decide
    refine trim_of_unbounded full other fun l least => ?_
    obtain ⟨x, -, rfl⟩ := least.1
    have below := least.2
    fin_cases i
    · exact (sub_one_lt (![1, -1] 1 * x)).not_ge (below ⟨x + 1, trivial, by simp; ring⟩)
    · exact (sub_one_lt (![1, -1] 0 * x)).not_ge (below ⟨x - 1, trivial, by simp⟩)
  · rw [← strike_eq_common _ _ _ (by decide)]
    exact strike_two_open full (i := 0) (j := 1) (by decide) Set.nontrivial_univ
      Set.nontrivial_univ
  · refine Set.eq_empty_of_forall_notMem fun w ⟨_, le⟩ => ?_
    have := (zero w).symm.trans_le le
    omega
  · exact Set.eq_empty_of_forall_notMem fun w ⟨_, different⟩ => different (zero w)

end Sums

section Merging

variable {Q R V : Type*} (e : Q → R)

/-- A merged unknown has the values that all its old unknowns have. -/
def joined (D : Domains fun _ : Q => V) : Domains fun _ : R => V :=
  OrderDual.toDual fun r => {v | ∀ q, e q = r → v ∈ D.ofDual q}

/-- This is the least knowledge about the new unknowns that keeps what was known about the old. -/
theorem joined_galois : GaloisConnection (joined (V := V) e) (atPlaces e) := by
  intro D E
  constructor
  · exact fun above q v here => above (e q) here q rfl
  · rintro above r v here q rfl
    exact above q here

theorem open_joined {D : Domains fun _ : Q => V} {w : R → V} :
    w ∈ Open single (joined e D) ↔ w ∘ e ∈ Open single D := joined_galois e D (single w)

/-- From `1` to `3` and from `2` to `5` make from `2` to `3`. -/
theorem joined_example : (joined (fun _ : Fin 2 => ()) (OrderDual.toDual
    ![Set.Icc 1 3, Set.Icc 2 5] : Domains fun _ : Fin 2 => ℤ)).ofDual () = Set.Icc 2 3 := by
  ext v
  constructor
  · exact fun here => ⟨(here 1 rfl).1, (here 0 rfl).2⟩
  · rintro ⟨low, high⟩ q -
    have low : (2 : ℤ) ≤ v := low
    have high : v ≤ (3 : ℤ) := high
    fin_cases q
    · exact ⟨one_le_two.trans low, high⟩
    · exact ⟨low, high.trans (by decide)⟩

variable {e} in
/-- The solutions afterwards are the solutions before in which the merged unknowns are equal. There may be new
unknowns that stand for none of the old ones. -/
theorem merged_solutions [Nonempty V] (law : Set (Q → V)) (D : Domains fun _ : Q => V) :
    (· ∘ e) '' (Open single (joined e D) ∩ filled e law) =
      (Open single D ∩ law) ∩ {w | ∀ p q, e p = e q → w p = w q} := by
  ext w
  constructor
  · rintro ⟨w, ⟨possible, solution⟩, rfl⟩
    exact ⟨⟨(open_joined e).mp possible, solution⟩, fun p q same => congrArg w same⟩
  · rintro ⟨⟨possible, solution⟩, equal⟩
    have factors : w.FactorsThrough e := fun p q same => equal p q same
    have back : Function.extend e w (fun _ => Classical.arbitrary V) ∘ e = w :=
      funext fun q => factors.extend_apply _ q
    exact ⟨_, ⟨(open_joined e).mpr (back.symm ▸ possible),
      show _ ∘ e ∈ law from back.symm ▸ solution⟩, back⟩

variable {e} in
/-- Whoever rested before and sees no change in its view still rests. -/
theorem quiet_after_merge {E : Type*} {p : Propagator (Domains fun _ : Q => V)}
    {view : (Domains fun _ : Q => V) → E} (listens : Listens p.apply view)
    {D : Domains fun _ : Q => V} (quiet : p.apply D = D)
    (same : view D = view (atPlaces e (joined e D))) :
    (through e p).apply (joined e D) = joined e D :=
  through_eq_iff.mpr (listens ((joined_galois e).le_u_l D) same quiet)

/-- Who waits for the merged unknown: all who waited for one of the old ones. -/
def waitsAfter {I : Type*} (waits : Q → Set I) (r : R) : Set I := {i | ∃ q, e q = r ∧ i ∈ waits q}

/-- If it was enough to look at the unknowns that somebody waits for, it is still enough. -/
theorem waitsAfter_enough {I E : Type*} {waits : Q → Set I} {i : I}
    {view : (Domains fun _ : Q => V) → E}
    (enough : ∀ D D', (∀ q, i ∈ waits q → D.ofDual q = D'.ofDual q) → view D = view D')
    {D D' : Domains fun _ : R => V}
    (same : ∀ r, i ∈ waitsAfter e waits r → D.ofDual r = D'.ofDual r) :
    view (atPlaces e D) = view (atPlaces e D') :=
  enough _ _ fun q waiting => same (e q) ⟨q, rfl, waiting⟩

/-- Which unknowns are known to be the same, and a set of values for each. -/
abbrev Merged (Q V : Type*) := Setoid Q × Domains fun _ : Q => V

/-- In a world unknowns are the same if they have the same value. -/
def solved (w : Q → V) : Merged Q V := (Setoid.ker w, single w)

theorem mem_open_solved {k : Merged Q V} {w : Q → V} :
    w ∈ Open solved k ↔ (∀ p q, k.1 p q → w p = w q) ∧ ∀ q, w q ∈ k.2.ofDual q :=
  and_congr Iff.rfl mem_open

theorem solved_apart : Apart (solved (Q := Q) (V := V)) := fun v w below => single_apart v w below.2

/-- Only `x` and `y` are the same. -/
def pair (x y : Q) : Setoid Q where
  r p q := p = q ∨ (p = x ∧ q = y) ∨ (p = y ∧ q = x)
  iseqv := by
    refine ⟨fun _ => .inl rfl, ?_, ?_⟩
    · rintro p q (rfl | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> simp
    · rintro p q r (rfl | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) (rfl | ⟨h, rfl⟩ | ⟨h, rfl⟩) <;> simp_all

theorem pair_le_iff {x y : Q} {r : Setoid Q} : pair x y ≤ r ↔ r x y := by
  constructor
  · exact fun le => le (.inr (.inl ⟨rfl, rfl⟩))
  · rintro same p q (rfl | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    exacts [r.refl _, same, r.symm same]

/-- To bind `x` to `y` is to tell that they are the same. -/
def bind (x y : Q) : Propagator (Merged Q V) := tell (pair x y, ⊥)

theorem bind_rests (x y : Q) : rests solved (bind (V := V) x y).apply = {w | w x = w y} := by
  rw [bind, tell_rests]
  ext w
  exact ⟨fun h => pair_le_iff.mp h.1, fun same => ⟨pair_le_iff.mpr same, bot_le⟩⟩

/-- Unknowns that are the same have the values that all of them have. -/
def share : Propagator (Merged Q V) where
  apply k := (k.1, OrderDual.toDual fun q => {v | ∀ p, k.1 p q → v ∈ k.2.ofDual p})
  monotone_apply _ _ more := ⟨more.1, fun _ _ here p same => more.2 p (here p (more.1 same))⟩
  le_apply k := ⟨le_rfl, fun q _ here => here q (k.1.refl q)⟩

/-- Nothing is lost by this in any world. -/
theorem share_rests : rests solved (share (Q := Q) (V := V)).apply = Set.univ := by
  refine Set.eq_univ_of_forall fun w =>
    le_antisymm (Prod.le_def.mpr ⟨le_rfl, ?_⟩) (share.le_apply _)
  rintro q _ rfl p same
  exact (show w p = w q from same).symm

theorem share_same {k : Merged Q V} {p q : Q} (same : k.1 p q) :
    (share.apply k).2.ofDual p = (share.apply k).2.ofDual q :=
  Set.ext fun _ => ⟨fun here _ h => here _ (k.1.trans h (k.1.symm same)),
    fun here _ h => here _ (k.1.trans h same)⟩

/-- What equal unknowns share is what the one has that stands for them. So the two descriptions of merging, by
`joined` and by telling that unknowns are the same, know the same. -/
theorem share_eq_joined (k : Merged Q V) : (share.apply k).2 =
    atPlaces (Quotient.mk k.1) (joined (Quotient.mk k.1) k.2) :=
  OrderDual.ofDual.injective (funext fun _ => Set.ext fun _ =>
    forall_congr' fun _ => imp_congr (Quotient.eq (r := k.1)).symm Iff.rfl)

/-- A propagator that knows only domains works in the same way beside the merging. -/
def beside (p : Propagator (Domains fun _ : Q => V)) : Propagator (Merged Q V) where
  apply k := (k.1, p.apply k.2)
  monotone_apply _ _ more := ⟨more.1, p.monotone_apply more.2⟩
  le_apply k := ⟨le_rfl, p.le_apply k.2⟩

theorem beside_rests (p : Propagator (Domains fun _ : Q => V)) :
    rests solved (beside p).apply = rests single p.apply :=
  Set.ext fun _ => ⟨fun quiet => congrArg Prod.snd quiet, fun quiet => Prod.ext rfl quiet⟩

/-- The strongest propagator for `x ≠ y` rests while both have two values. When they become one it
has to fail, although no domain has changed. So the domains alone are not enough as a view. -/
theorem domains_not_enough :
    ¬ Listens (common solved {w : Fin 2 → Bool | w 0 ≠ w 1}).apply (fun k => k.2) := by
  intro listens
  let before : Merged (Fin 2) Bool := (⊥, OrderDual.toDual fun _ => Set.univ)
  let after : Merged (Fin 2) Bool := (pair 0 1, OrderDual.toDual fun _ => Set.univ)
  have possible (w : Fin 2 → Bool) : w ∈ Open solved before :=
    mem_open_solved.mpr ⟨fun p q same => congrArg w same, fun _ => trivial⟩
  have quiet : (common solved {w : Fin 2 → Bool | w 0 ≠ w 1}).apply before = before := by
    refine le_antisymm (Prod.le_def.mpr ⟨?_, fun q v _ => ?_⟩) ((common solved _).le_apply _)
    · have one := common_keeps solved {w : Fin 2 → Bool | w 0 ≠ w 1} before
        ⟨possible ![true, false], show true ≠ false by decide⟩
      refine le_trans one.1 fun p q same => ?_
      have same : ![true, false] p = ![true, false] q := same
      fin_cases p <;> fin_cases q <;> simp_all
    · have two := common_keeps solved {w : Fin 2 → Bool | w 0 ≠ w 1} before
        ⟨possible fun i => if i = q then v else !v, by fin_cases q <;> cases v <;> decide⟩
      have here := (mem_open_solved.mp two).2 q
      simp only [ite_true] at here
      exact here
  have still := listens (show before ≤ after from ⟨bot_le, le_rfl⟩) rfl quiet
  have none : Open solved after ∩ {w : Fin 2 → Bool | w 0 ≠ w 1} = ∅ :=
    Set.eq_empty_of_forall_notMem fun w h =>
      h.2 ((mem_open_solved.mp h.1).1 0 1 (.inr (.inl ⟨rfl, rfl⟩)))
  rw [common_eq_top solved none] at still
  have empty : (true ∈ (⊤ : Merged (Fin 2) Bool).2.ofDual 0) := by
    rw [still]
    trivial
  exact empty

end Merging

end Mettapedia.Machines.ConstraintPropagation.SharedUnknowns
