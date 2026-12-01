import Mettapedia.ProbabilityTheory.Hypercube.MarkovAfterPrefix

/-! # Recurrence classes of canonical finite Markov trajectories

The positive transition graph determines its bottom strongly connected
components. Almost every trajectory enters one of these components, stays
there and visits each member infinitely often. Generalized Büchi acceptance
on the observed Markov states is first passage to an accepting component.
-/

set_option autoImplicit false
namespace Mettapedia.ProbabilityTheory.Hypercube.MarkovBottomClasses
open MeasureTheory Filter Mettapedia.InformationTheory
open Mettapedia.ProbabilityTheory.Exchangeability.MarkovDeFinettiSequenceKernel (markovSequenceMeasure)
open FirstPassagePathLaw (model Path)
open QualitativeFirstPassage (limit)
open MarkovAfterPrefix (HitFrom)
open scoped ENNReal

section Graph
variable {X I : Type} [Fintype X] [DecidableEq X] (rows : X → Finset X)

abbrev Access (x y : X) := Relation.ReflTransGen (fun u v => v ∈ rows u) x y

def reachable (x : X) : Finset X := Mettapedia.Logic.Relation.reachSet rows {x}

theorem mem_reachable (x y : X) : y ∈ reachable rows x ↔ Access rows x y := by
  rw [reachable,Mettapedia.Logic.Relation.mem_reachSet_iff]
  simp

/-- At a bottom state every reachable state has a return path. Its whole
forward-reachable set is then exactly its strongly connected component. -/
def bottom (x : X) : Bool := decide (∀ y ∈ reachable rows x, x ∈ reachable rows y)

theorem bottom_iff (x : X) : bottom rows x = true ↔ ∀ y, Access rows x y → Access rows y x := by
  simp [bottom,mem_reachable]

/-- The strongly connected component of x, consisting exactly of
vertices reachable from x with a path back to x. -/
def component (x : X) : Finset X := (reachable rows x).filter (fun y => x ∈ reachable rows y)

theorem mem_component (x y : X) : y ∈ component rows x ↔ Access rows x y ∧ Access rows y x := by
  simp [component,mem_reachable]

theorem component_of_bottom (x : X) (closed : bottom rows x = true) : component rows x = reachable rows x := by
  ext y
  rw [mem_component,mem_reachable]
  exact and_iff_left_of_imp ((bottom_iff ..).mp closed y)

theorem reaches_bottom (x : X) : ∃ b, Access rows x b ∧ bottom rows b = true := by
  have occupied : (reachable rows x).Nonempty := ⟨x,(mem_reachable ..).mpr .refl⟩
  obtain ⟨b,found,least⟩ := Finset.exists_min_image (reachable rows x) (fun y => (reachable rows y).card) occupied
  have reach := (mem_reachable ..).mp found
  refine ⟨b,reach,(bottom_iff ..).mpr ?_⟩
  intro y forward
  have included : reachable rows y ⊆ reachable rows b := fun z member =>
    (mem_reachable ..).mpr (forward.trans ((mem_reachable ..).mp member))
  have eq := Finset.eq_of_subset_of_card_le included (least y ((mem_reachable ..).mpr (reach.trans forward)))
  exact (mem_reachable ..).mp (eq.symm ▸ ((mem_reachable rows b b).mpr .refl))

def accepting [Fintype I] (good : I → X → Bool) (x : X) : Bool :=
  bottom rows x && decide (∀ i, ∃ y ∈ reachable rows x, good i y = true)

theorem accepting_iff [Fintype I] (good : I → X → Bool) (x : X) :
    accepting rows good x = true ↔ bottom rows x = true ∧ ∀ i, ∃ y, Access rows x y ∧ good i y = true := by
  simp [accepting,mem_reachable]

end Graph

variable {k : Nat} (K : Fin k → Prob (Fin k)) (rows : Fin k → Finset (Fin k))
variable (support : ∀ x y, y ∈ rows x ↔ 0 < (K x).1 y)
include support

private theorem omit_stops (g : Fin k → Bool) {x y : Fin k} (path : QualitativeFirstPassage.Reach K g x y) :
    Access rows x y := by
  induction path with
  | refl => exact .refl
  | tail _ e ih => exact ih.tail ((support ..).mpr e.2)

private theorem stop_at_first (g : Fin k → Bool) {x y : Fin k} (path : Access rows x y) (target : g y = true) :
    ∃ z, QualitativeFirstPassage.Reach K g x z ∧ g z = true := by
  have split : (∃ z, QualitativeFirstPassage.Reach K g x z ∧ g z = true) ∨ QualitativeFirstPassage.Reach K g x y := by
    clear target
    induction path with
    | refl => exact Or.inr .refl
    | @tail u v earlier step ih =>
      rcases ih with hit | reaches
      · exact Or.inl hit
      · cases h : g u with
        | true => exact Or.inl ⟨u,reaches,h⟩
        | false => exact Or.inr (reaches.tail ⟨h,(support ..).mp step⟩)
  exact split.elim id (fun p => ⟨y,p,target⟩)

private theorem hits_bottom (s : Fin k) : limit K (bottom rows) s = 1 := by
  apply (QualitativeFirstPassage.one_iff ..).mpr
  intro u _
  obtain ⟨b,reach,good⟩ := reaches_bottom rows u
  exact stop_at_first K rows support _ reach good

private def outside (rows : Fin k → Finset (Fin k)) (x y : Fin k) := decide (y ∉ reachable rows x)

private theorem never_outside (x : Fin k) : limit K (outside rows x) x = 0 := by
  apply le_antisymm _ (QualitativeFirstPassage.limit_range ..).1
  apply le_of_not_gt
  intro pos
  obtain ⟨y,reach,hit⟩ := (QualitativeFirstPassage.positive_iff ..).mp pos
  have inside := (mem_reachable ..).mpr (omit_stops K rows support _ reach)
  simp [outside,inside] at hit

private theorem hits_member {b u y : Fin k} (terminal : bottom rows b = true)
    (atU : Access rows b u) (atY : Access rows b y) : limit K (fun z => decide (z = y)) u = 1 := by
  apply (QualitativeFirstPassage.one_iff ..).mpr
  intro z stopped
  have seen := atU.trans (omit_stops K rows support _ stopped)
  have back := (bottom_iff ..).mp terminal z seen
  exact stop_at_first K rows support _ (back.trans atY) (by simp)

/-- The forward cone of every visited state contains the rest of the
trajectory, almost surely. The initial cone is also included explicitly. -/
private theorem accessible (s : Fin k) :
    ∀ᵐ w ∂markovSequenceMeasure (model K s), (∀ t, Access rows s (w t)) ∧
      ∀ t d, Access rows (w t) (w (t+d)) := by
  let μ := markovSequenceMeasure (model K s)
  have zero : μ {w | ∃ t, outside rows s (w t) = true} = 0 := by
    rw [FirstPassagePathLaw.event_law,never_outside K rows support,ENNReal.ofReal_zero]
  have initial : ∀ᵐ w ∂μ, ¬ ∃ t, outside rows s (w t) = true := compl_mem_ae_iff.mpr zero
  filter_upwards [MarkovAfterPrefix.restart K s,initial] with w after first
  constructor
  · intro t
    apply (mem_reachable ..).mp
    by_contra h
    exact first ⟨t,by simp [outside,h]⟩
  · intro t d
    apply (mem_reachable ..).mp
    by_contra h
    exact (after (outside rows (w t)) t).2 (never_outside K rows support _) ⟨d,by simp [outside,h]⟩

def Recurs {X : Type} (w : Nat → X) (y : X) : Prop := ∀ N, ∃ t ≥ N, w t = y

theorem visit_class (s : Fin k) : ∀ᵐ w ∂markovSequenceMeasure (model K s),
    ∀ t, bottom rows (w t) = true → ∀ y, Access rows (w t) y → Recurs w y := by
  filter_upwards [accessible K rows support s,MarkovAfterPrefix.restart K s] with w legal future t terminal y connected N
  let m := t+N
  have certain := hits_member K rows support terminal (legal.2 t N) connected
  obtain ⟨j,match'⟩ := (future (fun z => decide (z = y)) m).1 certain
  exact ⟨m+j,by dsimp [m]; omega,of_decide_eq_true match'⟩

/-- Almost every path eventually remains in one reachable bottom strongly
connected component, and visits every state of that component infinitely often. -/
theorem almost_every_path (s : Fin k) : ∀ᵐ w ∂markovSequenceMeasure (model K s),
    ∃ T, Access rows s (w T) ∧ bottom rows (w T) = true ∧
      (∀ t ≥ T, Access rows (w T) (w t)) ∧ ∀ y, Access rows (w T) y → Recurs w y := by
  have seen : ∀ᵐ w ∂markovSequenceMeasure (model K s), ∃ T, bottom rows (w T) = true := by
    apply (mem_ae_iff_prob_eq_one (s := {w : Path k | ∃ t, bottom rows (w t) = true}) ?_).mpr
    · rw [FirstPassagePathLaw.event_law,hits_bottom K rows support s,ENNReal.ofReal_one]
    · simpa [MarkovAfterPrefix.HitFrom] using MarkovAfterPrefix.measurable_hitFrom (bottom rows) 0
  filter_upwards [seen,accessible K rows support s,visit_class K rows support s] with w arrived legal visits
  obtain ⟨T,terminal⟩ := arrived
  refine ⟨T,legal.1 T,terminal,?_,visits T terminal⟩
  intro t later
  simpa [Nat.add_sub_of_le later] using legal.2 T (t-T)

omit support

/-- The set of source states that occur arbitrarily late in the path. -/
noncomputable def recurrentStates (w : Path k) : Finset (Fin k) := by
  classical
  exact Finset.univ.filter (Recurs w)

@[simp] theorem mem_recurrentStates (w : Path k) (y : Fin k) : y ∈ recurrentStates w ↔ Recurs w y := by
  classical
  simp [recurrentStates]

theorem measurable_recurs (y : Fin k) : MeasurableSet {w : Path k | Recurs w y} := by
  have eq : {w : Path k | Recurs w y} = ⋂ N, HitFrom (fun x => decide (x = y)) N := by
    ext w
    simp only [Set.mem_iInter,Set.mem_ofPred_eq]
    constructor
    · intro visits N
      obtain ⟨t,le,h⟩ := visits N
      exact ⟨t-N,by simp [Nat.add_sub_of_le le,h]⟩
    · intro visits N
      obtain ⟨d,hit⟩ := visits N
      exact ⟨N+d,Nat.le_add_right _ _,of_decide_eq_true hit⟩
  rw [eq]
  exact MeasurableSet.iInter (fun _ => MarkovAfterPrefix.measurable_hitFrom ..)

theorem measurable_muller (family : Finset (Fin k) → Bool) : MeasurableSet {w | family (recurrentStates w) = true} := by
  classical
  have one (C : Finset (Fin k)) : MeasurableSet {w : Path k | recurrentStates w = C} := by
    have eq : {w : Path k | recurrentStates w = C} = ⋂ y : Fin k,
        (if y ∈ C then {w : Path k | Recurs w y} else {w : Path k | Recurs w y}ᶜ) := by
      ext w
      simp only [Set.mem_ofPred_eq,Set.mem_iInter,Finset.ext_iff,mem_recurrentStates]
      exact forall_congr' fun y => by by_cases h : y ∈ C <;> simp [h]
    rw [eq]
    apply MeasurableSet.iInter
    intro y
    split <;> first | exact measurable_recurs y | exact (measurable_recurs y).compl
  have eq : {w | family (recurrentStates w) = true} =
      ⋃ C : Finset (Fin k), if family C then {w : Path k | recurrentStates w = C} else ∅ := by
    ext w
    simp only [Set.mem_iUnion,Set.mem_ofPred_eq]
    constructor
    · intro yes
      exact ⟨_,by rw [if_pos yes]; rfl⟩
    · rintro ⟨C,member⟩
      split at member
      · rename_i hit
        exact (show recurrentStates w = C from member) ▸ hit
      · exact member.elim
  rw [eq]
  apply MeasurableSet.iUnion
  intro C
  split <;> first | exact one C | exact MeasurableSet.empty

include support

/-- Any bottom state visited by a typical path indexes precisely its
states of infinite recurrence. -/
theorem recurrent_class (s : Fin k) : ∀ᵐ w ∂markovSequenceMeasure (model K s),
    ∀ T, bottom rows (w T) = true → recurrentStates w = component rows (w T) := by
  filter_upwards [accessible K rows support s,visit_class K rows support s] with w legal visits T terminal
  rw [component_of_bottom _ _ terminal]
  ext y
  rw [mem_recurrentStates,mem_reachable]
  constructor
  · intro recurring
    obtain ⟨t,later,hit⟩ := recurring T
    simpa [Nat.add_sub_of_le later,hit] using legal.2 T (t-T)
  · exact visits T terminal y

def mullerGoal (rows : Fin k → Finset (Fin k)) (family : Finset (Fin k) → Bool) (x : Fin k) : Bool :=
  bottom rows x && family (component rows x)

/-- An arbitrary Muller family on a finite chain reduces to first passage
to exactly the bottom components belonging to the family. -/
theorem muller_probability (s : Fin k) (family : Finset (Fin k) → Bool) :
    markovSequenceMeasure (model K s) {w | family (recurrentStates w) = true} =
      ENNReal.ofReal (limit K (mullerGoal rows family) s) := by
  rw [← FirstPassagePathLaw.event_law]
  apply measure_congr
  filter_upwards [almost_every_path K rows support s,recurrent_class K rows support s] with w eventual exactClass
  apply propext
  constructor
  · intro accepted
    obtain ⟨T,_,terminal,_,_⟩ := eventual
    change family (recurrentStates w) = true at accepted
    rw [exactClass T terminal] at accepted
    exact ⟨T,by simp [mullerGoal,terminal,accepted]⟩
  · rintro ⟨t,hit⟩
    obtain ⟨terminal,accepted⟩ := Bool.and_eq_true_iff.mp hit
    change family (recurrentStates w) = true
    rwa [exactClass t terminal]

omit support

/-- In a finite alphabet, infinite visits to a marked set are equivalent
to infinite visits to at least one marked state. -/
theorem recurrent_mark (w : Path k) (mark : Fin k → Bool) :
    (∀ N, ∃ t ≥ N, mark (w t) = true) ↔ ∃ y ∈ recurrentStates w, mark y = true := by
  classical
  constructor
  · intro often
    by_contra absent
    have lastVisit (y : Fin k) : ∃ N, ∀ t ≥ N, mark y = true → w t ≠ y := by
      by_cases hy : mark y = true
      · have fail : ¬Recurs w y := fun yes => absent ⟨y,(mem_recurrentStates ..).mpr yes,hy⟩
        simp only [Recurs,not_forall,not_exists,not_and] at fail
        obtain ⟨N,later⟩ := fail
        exact ⟨N,fun t le _ => later t le⟩
      · exact ⟨0,fun _ _ h => (hy h).elim⟩
    choose N last using lastVisit
    obtain ⟨t,later,hit⟩ := often (Finset.univ.sup N)
    exact last (w t) t ((Finset.le_sup (Finset.mem_univ _)).trans later) hit rfl
  · rintro ⟨y,member,hit⟩ N
    obtain ⟨t,le,e⟩ := (mem_recurrentStates ..).mp member N
    exact ⟨t,le,e ▸ hit⟩

variable {I : Type}

def Accepts (good : I → Fin k → Bool) (w : Path k) : Prop := ∀ i N, ∃ t ≥ N, good i (w t) = true

theorem accepts_iff (good : I → Fin k → Bool) (w : Path k) :
    Accepts good w ↔ ∀ i, ∃ y ∈ recurrentStates w, good i y = true :=
  forall_congr' fun i => recurrent_mark w (good i)

variable [Fintype I]
include support

/-- Generalized Büchi is the Muller family meeting every acceptance set. -/
theorem buchi_probability (s : Fin k) (good : I → Fin k → Bool) :
    markovSequenceMeasure (model K s) {w | Accepts good w} = ENNReal.ofReal (limit K (accepting rows good) s) := by
  let family (C : Finset (Fin k)) := decide (∀ i, ∃ y ∈ C, good i y = true)
  have equality : {w | Accepts good w} = {w | family (recurrentStates w) = true} := by
    ext w
    simpa only [Set.mem_ofPred_eq,family,decide_eq_true_eq] using accepts_iff good w
  rw [equality]
  have same : accepting rows good = mullerGoal rows family := by
    funext x
    apply Bool.eq_iff_iff.mpr
    cases h : bottom rows x with
    | true => simp [accepting,mullerGoal,family,h,component_of_bottom _ _ h]
    | false => simp [accepting,mullerGoal,h]
  rw [same]
  exact muller_probability K rows support s family

omit support

def EventuallyClear (bad : Fin k → Bool) (w : Path k) : Prop :=
  ∃ N, ∀ t ≥ N, bad (w t) = false

theorem eventuallyClear_iff (bad : Fin k → Bool) (w : Path k) :
    EventuallyClear bad w ↔ ∀ y ∈ recurrentStates w, bad y = false := by
  classical
  have noVisit := not_congr (recurrent_mark w bad)
  simpa [EventuallyClear] using noVisit

/-- Parity uses the convention that the least infinitely recurring
priority is even. -/
def MinEven (priority : Fin k → Nat) (w : Path k) : Prop :=
  ∃ r : Nat, r % 2 = 0 ∧ (∀ N, ∃ t ≥ N, priority (w t) = r) ∧
    ∀ j : Nat, (∀ N, ∃ t ≥ N, priority (w t) = j) → r ≤ j

def evenComponent (priority : Fin k → Nat) (C : Finset (Fin k)) :=
  decide (∃ y ∈ C, priority y % 2 = 0 ∧ ∀ z ∈ C, priority y ≤ priority z)

theorem minEven_iff (priority : Fin k → Nat) (w : Path k) :
    MinEven priority w ↔ evenComponent priority (recurrentStates w) = true := by
  have color (r : Nat) : (∀ N, ∃ t ≥ N, priority (w t) = r) ↔ ∃ y ∈ recurrentStates w, priority y = r := by
    simpa only [decide_eq_true_eq] using recurrent_mark w (fun x => decide (priority x = r))
  rw [evenComponent,decide_eq_true_eq]
  constructor
  · rintro ⟨r,even,occurs,least⟩
    obtain ⟨y,member,rfl⟩ := (color r).mp occurs
    exact ⟨y,member,even,fun z hz => least _ ((color _).mpr ⟨z,hz,rfl⟩)⟩
  · rintro ⟨y,member,even,least⟩
    refine ⟨priority y,even,(color _).mpr ⟨y,member,rfl⟩,?_⟩
    intro j visits
    obtain ⟨z,hz,rfl⟩ := (color j).mp visits
    exact least z hz

include support

theorem coBuchi_probability (s : Fin k) (bad : Fin k → Bool) :
    markovSequenceMeasure (model K s) {w | EventuallyClear bad w} =
      ENNReal.ofReal (limit K (mullerGoal rows (fun C => decide (∀ y ∈ C, bad y = false))) s) := by
  have eq : {w | EventuallyClear bad w} =
      {w | decide (∀ y ∈ recurrentStates w, bad y = false) = true} := by
    ext w
    simpa only [Set.mem_ofPred_eq,decide_eq_true_eq] using eventuallyClear_iff bad w
  rw [eq]
  exact muller_probability K rows support s (fun C => decide (∀ y ∈ C, bad y = false))

theorem parity_probability (s : Fin k) (priority : Fin k → Nat) :
    markovSequenceMeasure (model K s) {w | MinEven priority w} =
      ENNReal.ofReal (limit K (mullerGoal rows (evenComponent priority)) s) := by
  have eq : {w | MinEven priority w} = {w | evenComponent priority (recurrentStates w) = true} :=
    Set.ext fun w => minEven_iff priority w
  rw [eq]
  exact muller_probability K rows support s _

end Mettapedia.ProbabilityTheory.Hypercube.MarkovBottomClasses
