module

public import Mettapedia.ProbabilityTheory.BeliefFunctions.Basic
public import Mettapedia.ProbabilityTheory.Hypercube.FiniteCredal

/-!
# Finite belief functions as credal sets

Each focal set contributes one row of nonnegative mass. A row is supported on
its focal set and its total is the assigned mass. Summing columns gives a
precise distribution. The same allocation interpretation gives sharp belief
and plausibility bounds and transports along deterministic outcome maps.
-/

@[expose] public section

namespace Mettapedia.ProbabilityTheory.BeliefFunctions

open Finset Mettapedia.InformationTheory
open scoped BigOperators
open Mettapedia.ProbabilityTheory.Hypercube.FiniteCredal (eventProbability eventProbability_eq_sum)

variable {X Y : Type*} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]

theorem MassFunction.sum_univ (m : MassFunction X) : ∑ A, m.m A = 1 := by
  simpa only [Finset.powerset_univ] using m.m_sum_one

def MassFunction.focalDistribution (m : MassFunction X) : Prob (Finset X) :=
  ⟨m.m, m.m_nonneg, m.sum_univ⟩

@[ext] theorem MassFunction.extensional {left right : MassFunction X} (h : left.m = right.m) :
    left = right := by
  cases left
  cases right
  cases h
  rfl

theorem belief_eq_sum (m : MassFunction X) (event : Finset X) :
    belief m event = ∑ A, if A ⊆ event then m.m A else 0 := by
  have filter_eq : Finset.univ.filter (· ⊆ event) = event.powerset := by
    ext A
    simp
  rw [← Finset.sum_filter, filter_eq]
  rfl

theorem plausibility_eq_sum (m : MassFunction X) (event : Finset X) :
    plausibility m event = ∑ A, if (A ∩ event).Nonempty then m.m A else 0 := by
  simp only [plausibility, Finset.powerset_univ, Finset.sum_filter]

/-- How a focal mass is allocated among its possible outcomes. -/
structure Allocation (m : MassFunction X) where
  weight : Finset X → X → ℝ
  nonneg : ∀ A x, 0 ≤ weight A x
  supported : ∀ A x, x ∉ A → weight A x = 0
  total : ∀ A, ∑ x, weight A x = m.m A

namespace Allocation

variable {m : MassFunction X}

noncomputable def distribution (a : Allocation m) : Prob X :=
  ⟨fun x => ∑ A, a.weight A x, by
    constructor
    · intro x
      exact Finset.sum_nonneg fun A _ => a.nonneg A x
    · rw [Finset.sum_comm]
      simp only [a.total, m.sum_univ]⟩

theorem eventProbability_eq (a : Allocation m) (event : Finset X) :
    eventProbability a.distribution event = ∑ A, ∑ x ∈ event, a.weight A x := by
  rw [eventProbability_eq_sum]
  exact Finset.sum_comm

theorem event_total_of_subset (a : Allocation m) {A event : Finset X}
    (included : A ⊆ event) :
    ∑ x ∈ event, a.weight A x = m.m A := by
  rw [← a.total A]
  apply Finset.sum_subset (Finset.subset_univ event)
  exact fun x _ outside => a.supported A x (fun hx => outside (included hx))

theorem bounds (a : Allocation m) (event : Finset X) :
    belief m event ≤ eventProbability a.distribution event ∧
      eventProbability a.distribution event ≤ plausibility m event := by
  rw [eventProbability_eq, belief_eq_sum, plausibility_eq_sum]
  constructor
  · apply Finset.sum_le_sum
    intro A _
    by_cases included : A ⊆ event
    · simp [included, a.event_total_of_subset included]
    · simpa only [ite_eq_right included] using Finset.sum_nonneg (fun x _ => a.nonneg A x)
  · apply Finset.sum_le_sum
    intro A _
    by_cases hit : (A ∩ event).Nonempty
    · rw [ite_eq_left hit, ← a.total A]
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ event)
        (fun x _ _ => a.nonneg A x)
    · rw [ite_eq_right hit]
      apply le_of_eq
      apply Finset.sum_eq_zero
      intro x hx
      apply a.supported A x
      exact fun hA => hit ⟨x, Finset.mem_inter.mpr ⟨hA, hx⟩⟩

open scoped Classical in
/-- Concentrate each focal row at a selected outcome. -/
noncomputable def concentrate (m : MassFunction X)
    (choose : (A : Finset X) → A.Nonempty → {x // x ∈ A}) : Allocation m where
  weight A x := if h : A.Nonempty then
    if x = (choose A h).1 then m.m A else 0
    else 0
  nonneg A x := by split_ifs <;> simp [m.m_nonneg]
  supported A x outside := by
    split_ifs with exists_x equal
    · exact False.elim (outside (equal ▸ (choose A exists_x).2))
    · rfl
    · rfl
  total A := by
    by_cases nonempty : A.Nonempty
    · simp [nonempty]
    · simp [Finset.not_nonempty_iff_eq_empty.mp nonempty, m.m_empty]

theorem concentrate_event (m : MassFunction X)
    (choose : (A : Finset X) → A.Nonempty → {x // x ∈ A})
    (A event : Finset X) (h : A.Nonempty) :
    ∑ x ∈ event, (concentrate m choose).weight A x =
      if (choose A h).1 ∈ event then m.m A else 0 := by
  simp [concentrate, h, Finset.sum_ite_eq']

private noncomputable def prefer (event A : Finset X) (h : A.Nonempty) : {x // x ∈ A} := by
  classical
  exact if hit : (A ∩ event).Nonempty then
    ⟨hit.choose, (Finset.mem_inter.mp hit.choose_spec).1⟩
  else ⟨h.choose, h.choose_spec⟩

omit [Fintype X] in
private theorem prefer_mem_iff (event A : Finset X) (h : A.Nonempty) :
    (prefer event A h).1 ∈ event ↔ (A ∩ event).Nonempty := by
  classical
  by_cases hit : (A ∩ event).Nonempty
  · simpa [prefer, hit] using (Finset.mem_inter.mp hit.choose_spec).2
  · simp only [hit, iff_false]
    exact fun selected => hit ⟨_, Finset.mem_inter.mpr ⟨(prefer event A h).2, selected⟩⟩

theorem attain_plausibility (m : MassFunction X) (event : Finset X) :
    ∃ a : Allocation m, eventProbability a.distribution event = plausibility m event := by
  classical
  refine ⟨concentrate m (prefer event), ?_⟩
  rw [eventProbability_eq, plausibility_eq_sum]
  apply Finset.sum_congr rfl
  intro A _
  by_cases h : A.Nonempty
  · rw [concentrate_event _ _ _ _ h, if_congr (prefer_mem_iff event A h) rfl rfl]
  · simp [Finset.not_nonempty_iff_eq_empty.mp h, concentrate]

theorem attain_belief (m : MassFunction X) (event : Finset X) :
    ∃ a : Allocation m, eventProbability a.distribution event = belief m event := by
  classical
  refine ⟨concentrate m (prefer (Finset.univ \ event)), ?_⟩
  rw [eventProbability_eq, belief_eq_sum]
  apply Finset.sum_congr rfl
  intro A _
  by_cases h : A.Nonempty
  · rw [concentrate_event _ _ _ _ h]
    suffices (prefer (Finset.univ \ event) A h).1 ∈ event ↔ A ⊆ event by
      rw [if_congr this rfl rfl]
    constructor
    · intro selected x hx
      by_contra outside
      have preferred : (prefer (Finset.univ \ event) A h).1 ∈ (Finset.univ \ event) :=
        (prefer_mem_iff _ A h).2 ⟨x, by simp [hx, outside]⟩
      exact (Finset.mem_sdiff.mp preferred).2 selected
    · exact fun included => included (prefer _ A h).2
  · simp [Finset.not_nonempty_iff_eq_empty.mp h, concentrate, m.m_empty]

end Allocation

noncomputable def credalSet (m : MassFunction X) : Set (Prob X) :=
  Set.range (Allocation.distribution (m := m))

theorem credal_belief_plausibility (m : MassFunction X) (event : Finset X) :
    IsLeast ((fun p => eventProbability p event) '' credalSet m) (belief m event) ∧
      IsGreatest ((fun p => eventProbability p event) '' credalSet m) (plausibility m event) := by
  obtain ⟨a, ha⟩ := Allocation.attain_belief m event
  obtain ⟨b, hb⟩ := Allocation.attain_plausibility m event
  refine ⟨⟨⟨a.distribution, ⟨a, rfl⟩, ha⟩, ?_⟩, ⟨⟨b.distribution, ⟨b, rfl⟩, hb⟩, ?_⟩⟩
  · rintro _ ⟨_, ⟨c, rfl⟩, rfl⟩
    exact (c.bounds event).1
  · rintro _ ⟨_, ⟨c, rfl⟩, rfl⟩
    exact (c.bounds event).2

/-! ## Deterministic pushforward -/

noncomputable def MassFunction.pushforward (m : MassFunction X) (f : X → Y) : MassFunction Y where
  m := FiniteRV.pushforward m.m (Finset.image f)
  m_empty := by
    apply (FiniteRV.pushforward_eq_zero_iff m.m m.m_nonneg _ _).2
    intro A empty
    simpa [Finset.image_eq_empty.mp empty] using m.m_empty
  m_nonneg := FiniteRV.pushforward_nonneg m.m m.m_nonneg _
  m_sum_one := by
    rw [Finset.powerset_univ, FiniteRV.sum_pushforward, m.sum_univ]

@[simp] theorem MassFunction.pushforward_id (m : MassFunction X) :
    m.pushforward id = m := by
  apply MassFunction.extensional
  funext B
  simp [MassFunction.pushforward, FiniteRV.pushforward_eq_sum_ite]

theorem MassFunction.pushforward_comp {Z : Type*} [Fintype Z] [DecidableEq Z]
    (m : MassFunction X) (f : X → Y) (g : Y → Z) :
    (m.pushforward f).pushforward g = m.pushforward (g ∘ f) := by
  apply MassFunction.extensional
  funext B
  simp only [MassFunction.pushforward, FiniteRV.pushforward_pushforward]
  congr 1
  funext A
  exact Finset.image_image

theorem MassFunction.pushforward_singleFocal (f : X → Y) (A : Finset X) (nonempty : A.Nonempty) :
    (MassFunction.singleFocal A nonempty).pushforward f =
      MassFunction.singleFocal (A.image f) (nonempty.image f) := by
  apply MassFunction.extensional
  change (Prob.coarsen (Prob.dirac A) (Finset.image f)).1 = (Prob.dirac (A.image f)).1
  rw [Prob.coarsen_dirac]

namespace Allocation

open FiniteRV
variable {m : MassFunction X}

noncomputable def pushforward (a : Allocation m) (f : X → Y) : Allocation (m.pushforward f) where
  weight B y := FiniteRV.pushforward
    (fun A => FiniteRV.pushforward (a.weight A) f y) (Finset.image f) B
  nonneg B y := pushforward_nonneg _ (fun A => pushforward_nonneg _ (a.nonneg A) _ _) _ _
  supported B y outside := by
    apply (pushforward_eq_zero_iff _ (fun A => pushforward_nonneg _ (a.nonneg A) _ _) _ _).2
    intro A maps
    apply (pushforward_eq_zero_iff _ (a.nonneg A) _ _).2
    intro x equal
    exact a.supported _ _ fun hx => outside (maps ▸ equal ▸ Finset.mem_image_of_mem f hx)
  total B := by
    change (∑ y, ∑ A ∈ Finset.univ.filter (fun A => A.image f = B),
      FiniteRV.pushforward (a.weight A) f y) = _
    rw [Finset.sum_comm]
    simp only [sum_pushforward, a.total]
    rfl

theorem distribution_pushforward (a : Allocation m) (f : X → Y) :
    (a.pushforward f).distribution = Prob.coarsen a.distribution f := by
  apply Subtype.ext
  funext y
  change (∑ B, FiniteRV.pushforward
    (fun A => FiniteRV.pushforward (a.weight A) f y) (Finset.image f) B) =
    FiniteRV.pushforward (fun x => ∑ A, a.weight A x) f y
  rw [sum_pushforward]
  exact Finset.sum_comm

noncomputable def representative (f : X → Y) (A : Finset X) (y : Y) : Option X :=
  if covered : y ∈ A.image f then some (Finset.mem_image.mp covered).choose else none

omit [Fintype X] [DecidableEq X] [Fintype Y] in
private theorem representative_spec {f : X → Y} {A : Finset X} {y : Y} {x : X}
    (selected : representative f A y = some x) : x ∈ A ∧ f x = y := by
  unfold representative at selected
  split at selected
  · rename_i covered
    obtain rfl := Option.some.inj selected
    exact (Finset.mem_image.mp covered).choose_spec
  · contradiction

noncomputable def liftRow (f : X → Y) (A : Finset X) (w : Y → ℝ) (x : X) : ℝ :=
  ∑ y, if representative f A y = some x then w y else 0

private theorem liftRow_pushforward (f : X → Y) (A : Finset X) (w : Y → ℝ)
    (supported : ∀ y, y ∉ A.image f → w y = 0) (z : Y) :
    FiniteRV.pushforward (liftRow f A w) f z = w z := by
  change (∑ x ∈ Finset.univ.filter (fun x => f x = z),
    ∑ y, if representative f A y = some x then w y else 0) = _
  rw [Finset.sum_comm]
  calc
    _ = ∑ y, if y = z then w y else 0 := by
      apply Finset.sum_congr rfl
      intro y _
      by_cases covered : y ∈ A.image f
      · let x := (Finset.mem_image.mp covered).choose
        have maps : f x = y := (Finset.mem_image.mp covered).choose_spec.2
        simp only [representative, dite_eq_left covered, ← show
          x = (Finset.mem_image.mp covered).choose from rfl, Option.some.injEq, Finset.sum_ite_eq,
          Finset.mem_filter, Finset.mem_univ, true_and, maps]
      · simp [representative, covered, supported y covered]
    _ = _ := by simp

/-- Lift an allocation by splitting each image row in proportion to the
original masses and selecting a preimage within each original focal set. -/
noncomputable def lift (f : X → Y) (b : Allocation (m.pushforward f)) : Allocation m where
  weight A := liftRow f A
    (fun y => (m.m A / (m.pushforward f).m (A.image f)) * b.weight (A.image f) y)
  nonneg A x := by
    apply Finset.sum_nonneg
    intro y _
    split_ifs
    · exact mul_nonneg (div_nonneg (m.m_nonneg A) ((m.pushforward f).m_nonneg _)) (b.nonneg _ _)
    · rfl
  supported A x outside := by
    apply Finset.sum_eq_zero
    intro y _
    exact ite_eq_right fun selected => outside (representative_spec selected).1
  total A := by
    let ratio := m.m A / (m.pushforward f).m (A.image f)
    change (∑ x, liftRow f A (fun y => ratio * b.weight (A.image f) y) x) = m.m A
    rw [← sum_pushforward _ f]
    simp_rw [liftRow_pushforward f A (fun y => ratio * b.weight (A.image f) y)
      (fun y hy => by rw [b.supported _ y hy, mul_zero])]
    rw [← Finset.mul_sum, b.total]
    by_cases zero : (m.pushforward f).m (A.image f) = 0
    · have le := le_pushforward m.m m.m_nonneg (Finset.image f) A
      change m.m A ≤ (m.pushforward f).m (A.image f) at le
      rw [zero] at le
      simp [zero, le_antisymm le (m.m_nonneg A)]
    · exact div_mul_cancel₀ _ zero

theorem distribution_lift (f : X → Y) (b : Allocation (m.pushforward f)) :
    Prob.coarsen (lift f b).distribution f = b.distribution := by
  apply Subtype.ext
  funext y
  have pushed := congrArg (fun p : Prob Y => p.1 y) ((lift f b).distribution_pushforward f)
  rw [← pushed]
  simp only [distribution, pushforward, sum_pushforward, lift]
  calc
    (∑ A, FiniteRV.pushforward (liftRow f A
        (fun z => m.m A / (m.pushforward f).m (A.image f) * b.weight (A.image f) z)) f y) =
        ∑ A, m.m A * (b.weight (A.image f) y / (m.pushforward f).m (A.image f)) := by
      apply Finset.sum_congr rfl
      intro A _
      rw [liftRow_pushforward f A _ (fun z hz => by rw [b.supported _ z hz, mul_zero])]
      ring
    _ = ∑ B, (m.pushforward f).m B * (b.weight B y / (m.pushforward f).m B) := by
      exact (sum_pushforward_mul m.m (Finset.image f)
        (fun B => b.weight B y / (m.pushforward f).m B)).symm
    _ = ∑ B, b.weight B y := by
      apply Finset.sum_congr rfl
      intro B _
      by_cases zero : (m.pushforward f).m B = 0
      · have all_zero := b.total B
        rw [zero, Finset.sum_eq_zero_iff_of_nonneg (fun z _ => b.nonneg B z)] at all_zero
        simp [zero, all_zero y (Finset.mem_univ y)]
      · field_simp

end Allocation

theorem credal_pushforward (m : MassFunction X) (f : X → Y) :
    (fun p => Prob.coarsen p f) '' credalSet m = credalSet (m.pushforward f) := by
  ext q
  constructor
  · rintro ⟨_, ⟨a, rfl⟩, rfl⟩
    exact ⟨a.pushforward f, a.distribution_pushforward f⟩
  · rintro ⟨b, rfl⟩
    exact ⟨(Allocation.lift f b).distribution, ⟨_, rfl⟩, Allocation.distribution_lift f b⟩

theorem credal_singleFocal_univ [Nonempty X] :
    credalSet (MassFunction.singleFocal (Finset.univ : Finset X) Finset.univ_nonempty) = Set.univ := by
  ext p
  simp only [Set.mem_univ, iff_true]
  let allocation : Allocation (MassFunction.singleFocal (Finset.univ : Finset X) Finset.univ_nonempty) :=
    { weight := fun A x => if A = Finset.univ then p.1 x else 0
      nonneg := by intro A x; split_ifs <;> simp [p.2.1]
      supported := by
        intro A x outside
        apply ite_eq_right
        intro full
        exact outside (full ▸ Finset.mem_univ x)
      total := by
        intro A
        by_cases full : A = Finset.univ <;> simp [MassFunction.singleFocal, full, p.2.2] }
  refine ⟨allocation, Subtype.ext (funext fun x => ?_)⟩
  change (∑ A : Finset X, if A = Finset.univ then p.1 x else 0) = p.1 x
  simp

/-! ## Dempster combination -/

namespace MassFunction

open Mettapedia.ProbabilityTheory.Hypercube.FiniteCredal (condition condition_apply)

/-- The intersection law under the product of the two focal distributions. -/
noncomputable def intersectionLaw (left right : MassFunction X) : Prob (Finset X) :=
  Prob.bind left.focalDistribution fun A => Prob.coarsen right.focalDistribution (A ∩ ·)

theorem intersectionLaw_apply (left right : MassFunction X) (C : Finset X) :
    (left.intersectionLaw right).1 C =
      ∑ A, ∑ B, if A ∩ B = C then left.m A * right.m B else 0 := by
  simp [intersectionLaw, focalDistribution, FiniteRV.pushforward_eq_sum_ite, Finset.mul_sum, mul_ite]

theorem intersectionLaw_comm (left right : MassFunction X) :
    left.intersectionLaw right = right.intersectionLaw left := by
  apply Subtype.ext
  funext C
  rw [intersectionLaw_apply, intersectionLaw_apply, Finset.sum_comm]
  simp only [Finset.inter_comm, mul_comm]

theorem intersectionLaw_vacuous [Nonempty X] (m : MassFunction X) :
    (singleFocal (Finset.univ : Finset X) Finset.univ_nonempty).intersectionLaw m =
      m.focalDistribution := by
  unfold intersectionLaw
  change Prob.bind (Prob.dirac Finset.univ) (fun A => Prob.coarsen m.focalDistribution (A ∩ ·)) = _
  rw [Prob.bind_dirac]
  apply Subtype.ext
  funext C
  simp [FiniteRV.pushforward_eq_sum_ite]

theorem nonconflictMass (left right : MassFunction X) :
    eventProbability (left.intersectionLaw right) (Finset.univ.erase ∅) =
      1 - (left.intersectionLaw right).1 ∅ := by
  rw [eventProbability_eq_sum]
  have total := (left.intersectionLaw right).2.2
  linarith [Finset.sum_erase_add (f := (left.intersectionLaw right).1) Finset.univ (Finset.mem_univ ∅)]

/-- The normalized Dempster result, defined exactly when the independent
intersection is nonempty with positive probability. -/
noncomputable def dempster (left right : MassFunction X) : Option (MassFunction X) := by
  let law := left.intersectionLaw right
  let nonempty := (Finset.univ : Finset (Finset X)).erase ∅
  exact if possible : 0 < eventProbability law nonempty then
    let posterior := condition law nonempty possible
    some ⟨posterior.1, by
      simp [posterior, nonempty, condition_apply], posterior.2.1, by
      simpa only [Finset.powerset_univ] using posterior.2.2⟩
  else none

theorem dempster_none_iff (left right : MassFunction X) :
    left.dempster right = none ↔ (left.intersectionLaw right).1 ∅ = 1 := by
  unfold dempster
  dsimp only
  split_ifs with possible
  · simp only [false_iff]
    rw [nonconflictMass] at possible
    linarith
  · simp only [true_iff]
    rw [nonconflictMass] at possible
    have nonnegative := Mettapedia.ProbabilityTheory.Hypercube.FiniteCredal.eventProbability_nonneg
      (left.intersectionLaw right) ((Finset.univ : Finset (Finset X)).erase ∅)
    rw [nonconflictMass] at nonnegative
    linarith

theorem dempster_of_nonempty (left right : MassFunction X) {result : MassFunction X}
    (combined : left.dempster right = some result) {C : Finset X} (nonempty : C.Nonempty) :
    result.m C = (left.intersectionLaw right).1 C / (1 - (left.intersectionLaw right).1 ∅) := by
  unfold dempster at combined
  dsimp only at combined
  split_ifs at combined
  cases combined
  simp [condition_apply, nonempty.ne_empty, nonconflictMass]

end MassFunction

end Mettapedia.ProbabilityTheory.BeliefFunctions
