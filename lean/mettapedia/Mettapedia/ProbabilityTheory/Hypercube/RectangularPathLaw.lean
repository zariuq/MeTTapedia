import Mettapedia.ProbabilityTheory.Hypercube.RectangularEventual
import Mettapedia.ProbabilityTheory.Hypercube.MeasurableModels
import Mathlib.Probability.Kernel.IonescuTulcea.Traj
import Mathlib.MeasureTheory.Integral.Lebesgue.Countable

/-! # Infinite trajectories of randomized history-dependent policies

Starting from a known state, coordinate t records the action selected
at time t and the state reached at time t+1. The supplied history uses
the original newest-first policy convention. The path law is constructed
on the infinite product by the Ionescu–Tulcea kernel.
-/

set_option autoImplicit false
namespace Mettapedia.ProbabilityTheory.Hypercube.RectangularPathLaw

open Mettapedia.InformationTheory MeasureTheory Filter
open scoped BigOperators ENNReal
open Preorder
namespace Stream
variable {A : Type*} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]

/-- The finite word observed so far, in publication order. -/
private def pastWord (n : Nat) (u : (i : Finset.Iic n) → A) : List A :=
  List.ofFn fun i : Fin (n+1) => u ⟨i.val,Finset.mem_Iic.mpr (by omega)⟩

private def asPrefix (a : A) (rest : List A) (i : Finset.Iic rest.length) : A :=
  (a::rest).get ⟨i.val,Nat.lt_succ_of_le (Finset.mem_Iic.mp i.property)⟩

omit [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A] in
private theorem prefix_roundtrip (a : A) (rest : List A) :
    pastWord rest.length (asPrefix a rest) = a::rest := by
  change List.ofFn ((a::rest).get) = _
  exact List.ofFn_get _

noncomputable def step (rows : List A → Prob A) (n : Nat) :
    ProbabilityTheory.Kernel ((i : Finset.Iic n) → A) A :=
  MeasurableModels.ofFiniteRows fun u => rows (pastWord n u)

instance (rows : List A → Prob A) (n : Nat) : ProbabilityTheory.IsMarkovKernel (step rows n) :=
  inferInstanceAs (ProbabilityTheory.IsMarkovKernel (MeasurableModels.ofFiniteRows _))

noncomputable def law (rows : List A → Prob A) : Measure (Nat → A) :=
  ProbabilityTheory.Kernel.trajMeasure (MeasurableModels.toPMF (rows [])).toMeasure (step rows)

instance (rows : List A → Prob A) : IsProbabilityMeasure (law rows) :=
  inferInstanceAs (IsProbabilityMeasure (ProbabilityTheory.Kernel.trajMeasure _ _))

def cylinder (w : List A) : Set (Nat → A) := {ω | ∀ i : Fin w.length, ω i.val = w.get i}

omit [Fintype A] in
theorem cylinder_measurable (w : List A) : MeasurableSet (cylinder w) :=
by
  simp only [cylinder,Set.ofPred_forall]
  exact MeasurableSet.iInter (fun i => (MeasurableSet.singleton (w.get i)).preimage (measurable_pi_apply _))

omit [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A] in
theorem cylinder_nil : cylinder ([] : List A) = Set.univ := by ext; simp [cylinder]

omit [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A] in
theorem snoc (w : List A) (a : A) (ω : Nat → A) :
    ω ∈ cylinder (w++[a]) ↔ ω ∈ cylinder w ∧ ω w.length = a := by
  constructor
  · intro h
    constructor
    · intro i
      have first := h ⟨i.val,by simp⟩
      simpa only [List.get_eq_getElem,List.getElem_append_left i.isLt] using first
    · simpa using h ⟨w.length,by simp⟩
  · rintro ⟨before,last⟩ i
    by_cases earlier : i.val < w.length
    · simpa only [List.get_eq_getElem,List.getElem_append_left earlier] using before ⟨i.val,earlier⟩
    · have eq : i.val = w.length := by have h := i.isLt; simp at h; omega
      simpa [List.get_eq_getElem,eq] using last

omit [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A] in
private theorem cylinder_prefix (a : A) (rest : List A) :
    cylinder (a::rest) = (frestrictLe (π := fun _ : Nat => A) rest.length) ⁻¹' {asPrefix a rest} := by
  ext ω
  constructor
  · intro h
    funext i
    exact h ⟨i.val,Nat.lt_succ_of_le (Finset.mem_Iic.mp i.property)⟩
  · intro h i
    exact congrFun (show frestrictLe rest.length ω = asPrefix a rest from h)
      ⟨i.val,Finset.mem_Iic.mpr (by have bound := i.isLt; simp at bound; omega)⟩

private theorem first_mass (rows : List A → Prob A) (a : A) :
    law rows (cylinder [a]) = ENNReal.ofReal ((rows []).1 a) := by
  let e := (MeasurableEquiv.piUnique (fun _ : Finset.Iic 0 => A)).symm
  have initial : (law rows).map (frestrictLe (π := fun _ : Nat => A) 0) = (MeasurableModels.toPMF (rows [])).toMeasure.map e := by
    unfold law ProbabilityTheory.Kernel.trajMeasure
    rw [Measure.map_comp _ _ (by fun_prop),ProbabilityTheory.Kernel.traj_map_frestrictLe,
      ProbabilityTheory.Kernel.partialTraj_self,Measure.id_comp]
  have pull : e ⁻¹' {asPrefix a []} = ({a} : Set A) := by
    ext x
    change e x = asPrefix a [] ↔ x = a
    constructor
    · intro h; exact congrFun h ⟨0,by simp⟩
    · rintro rfl
      funext i
      obtain rfl := Subsingleton.elim i (⟨0,by simp⟩ : Finset.Iic 0)
      rfl
  rw [cylinder_prefix]
  change (law rows) ((frestrictLe (π := fun _ : Nat => A) 0) ⁻¹' {asPrefix a []}) = _
  rw [← Measure.map_apply (Preorder.measurable_frestrictLe (X := fun _ : Nat => A) 0)
    (MeasurableSet.singleton _),initial,Measure.map_apply e.measurable (MeasurableSet.singleton _),pull]
  exact PMF.toMeasure_apply_singleton _ _ (MeasurableSet.singleton a)

/-- The unconditional cylinder identity applies also to a zero-mass
word. It avoids dividing by the probability of the conditioning prefix. -/
theorem extend (rows : List A → Prob A) (w : List A) (z : A) :
    law rows (cylinder (w++[z])) = law rows (cylinder w) * ENNReal.ofReal ((rows w).1 z) := by
  cases w with
  | nil => simpa only [cylinder_nil,measure_univ,List.nil_append,one_mul] using first_mass rows z
  | cons a rest =>
    let t := rest.length
    let pt := asPrefix a rest
    let pair := fun ω : Nat → A => (frestrictLe t ω,ω (t+1))
    have cylinderPair : cylinder ((a::rest)++[z]) = pair ⁻¹' (({pt} : Set ((i : Finset.Iic t) → A)) ×ˢ {z}) := by
      ext ω
      rw [snoc,cylinder_prefix]
      rfl
    have joint := ProbabilityTheory.Kernel.map_frestrictLe_trajMeasure_compProd_eq_map_trajMeasure
      (X := fun _ : Nat => A) (μ₀ := (MeasurableModels.toPMF (rows [])).toMeasure) (κ := step rows) (a := t)
    change ((law rows).map (frestrictLe (π := fun _ : Nat => A) t)).compProd (step rows t) = (law rows).map pair at joint
    have weight : (step rows t pt) {z} = ENNReal.ofReal ((rows (a::rest)).1 z) := by
      change (MeasurableModels.toPMF (rows (pastWord t pt))).toMeasure {z} = _
      rw [show pastWord t pt = a::rest from prefix_roundtrip a rest]
      exact PMF.toMeasure_apply_singleton _ _ (MeasurableSet.singleton _)
    rw [cylinderPair]
    rw [← Measure.map_apply (show Measurable pair by dsimp [pair]; fun_prop) ((MeasurableSet.singleton pt).prod (MeasurableSet.singleton z))]
    rw [← joint,Measure.compProd_apply_prod (MeasurableSet.singleton _) (MeasurableSet.singleton _),
      lintegral_singleton,weight,Measure.map_apply (Preorder.measurable_frestrictLe _) (MeasurableSet.singleton _)]
    rw [cylinder_prefix]
    exact mul_comm _ _
end Stream

open RectangularFirstPassage (Policy hit hit_range hit_zero hit_succ)
variable {X I : Type*}

def advance (context : List (X × I) × X) (move : I × X) : List (X × I) × X :=
  ((context.2,move.1)::context.1,move.2)

def cursor (h : List (X × I)) (s : X) (w : List (I × X)) := w.foldl advance (h,s)

theorem cursor_snoc (h : List (X × I)) (s : X) (w : List (I × X)) (z : I × X) :
    cursor h s (w++[z]) = advance (cursor h s w) z := by simp [cursor]

def stateAt (s : X) (ω : Nat → I × X) : Nat → X
  | 0 => s
  | t+1 => (ω t).2

private theorem current_on_cylinder (h : List (X × I)) (s : X) (w : List (I × X)) {ω}
    (starts : ω ∈ Stream.cylinder w) : stateAt s ω w.length = (cursor h s w).2 := by
  induction w using List.reverseRecOn with
  | nil => rfl
  | append_singleton old z _ =>
    rw [cursor_snoc,List.length_append,List.length_singleton,stateAt]
    exact congrArg Prod.snd ((Stream.snoc old z ω).mp starts).2

def window (goal : X → Bool) (h : List (X × I)) (s : X) : Nat → List (I × X) → Set (Nat → I × X)
  | 0,w => if goal (cursor h s w).2 then Stream.cylinder w else ∅
  | k+1,w => if goal (cursor h s w).2 then Stream.cylinder w else ⋃ z : I × X, window goal h s k (w++[z])

theorem window_spec (goal : X → Bool) (h : List (X × I)) (s : X) (k : Nat) (w : List (I × X)) (ω : Nat → I × X) :
    ω ∈ window goal h s k w ↔ ω ∈ Stream.cylinder w ∧ ∃ j ≤ k, goal (stateAt s ω (w.length+j)) = true := by
  induction k generalizing w with
  | zero =>
    cases test : goal (cursor h s w).2
    · simp only [window,test,Bool.false_eq_true,↓reduceIte,Set.mem_empty_iff_false,false_iff]
      rintro ⟨inside,j,le,found⟩
      obtain rfl : j = 0 := Nat.le_zero.mp le
      rw [Nat.add_zero,current_on_cylinder h s w inside,test] at found
      cases found
    · simp only [window,test,↓reduceIte]
      exact ⟨fun starts => ⟨starts,0,le_rfl,by rwa [Nat.add_zero,current_on_cylinder h s w starts]⟩,And.left⟩
  | succ k ih =>
    rw [window]
    split
    next test =>
      exact ⟨fun starts => ⟨starts,0,Nat.zero_le _,by rwa [Nat.add_zero,current_on_cylinder h s w starts]⟩,And.left⟩
    next missed =>
      rw [Set.mem_iUnion]
      constructor
      · rintro ⟨z,mem⟩
        obtain ⟨prefixMem,j,le,found⟩ := (ih _).mp mem
        exact ⟨((Stream.snoc w z ω).mp prefixMem).1,j+1,by omega,by simpa [Nat.add_assoc,Nat.add_comm 1 j] using found⟩
      · rintro ⟨starts,j,le,found⟩
        cases j with
        | zero => exact (missed (by simpa [current_on_cylinder h s w starts] using found)).elim
        | succ j =>
          let z := ω w.length
          exact ⟨z,(ih _).mpr ⟨(Stream.snoc w z ω).mpr ⟨starts,rfl⟩,j,by omega,
            by simpa [Nat.add_assoc,Nat.add_comm 1 j] using found⟩⟩

variable [Fintype X] [Fintype I]
variable (rows : X → I → Prob X) (π : Policy X I)

/-- The selected action is part of the outcome. Its probability multiplies
the corresponding row's probability of the state reached. -/
noncomputable def moveLaw (h : List (X × I)) (s : X) : Prob (I × X) :=
  ⟨fun z => (π h s).1 z.1 * (rows s z.1).1 z.2,
    fun z => mul_nonneg ((π h s).2.1 _) ((rows s z.1).2.1 _),by
      rw [Fintype.sum_prod_type]
      simpa only [← Finset.mul_sum,(rows _ _).2.2,mul_one] using (π h s).2.2⟩

private noncomputable def onWord (h : List (X × I)) (s : X) (w : List (I × X)) :=
  moveLaw rows π (cursor h s w).1 (cursor h s w).2

variable [MeasurableSpace X] [MeasurableSingletonClass X] [MeasurableSpace I] [MeasurableSingletonClass I]

noncomputable def trajectory (h : List (X × I)) (s : X) : Measure (Nat → I × X) :=
  Stream.law (onWord rows π h s)

instance (h : List (X × I)) (s : X) : IsProbabilityMeasure (trajectory rows π h s) :=
  inferInstanceAs (IsProbabilityMeasure (Stream.law _))

theorem next_move (h : List (X × I)) (s : X) (w : List (I × X)) (i : I) (y : X) :
    let seen := cursor h s w
    let μ := trajectory rows π h s
    μ (Stream.cylinder (w++[(i,y)])) = μ (Stream.cylinder w) *
      ENNReal.ofReal ((π seen.1 seen.2).1 i * (rows seen.2 i).1 y) :=
  Stream.extend _ _ _

private theorem measurable_window (goal : X → Bool) (h : List (X × I)) (s : X) (k : Nat) (w : List (I × X)) :
    MeasurableSet (window goal h s k w) := by
  induction k generalizing w with
  | zero => unfold window; split <;> first | exact Stream.cylinder_measurable _ | exact MeasurableSet.empty
  | succ k ih => unfold window; split <;> first | exact Stream.cylinder_measurable _ | exact MeasurableSet.iUnion (fun _ => ih _)

theorem window_law (goal : X → Bool) (h : List (X × I)) (s : X) (k : Nat) (w : List (I × X)) :
    let seen := cursor h s w
    let μ := trajectory rows π h s
    μ (window goal h s k w) = μ (Stream.cylinder w) * ENNReal.ofReal (hit rows goal π k seen.1 seen.2) := by
  dsimp only
  induction k generalizing w with
  | zero => cases g : goal (cursor h s w).2 <;> simp [window,hit_zero,g]
  | succ k ih =>
    cases g : goal (cursor h s w).2
    case true => simp [window,hit_succ,g]
    case false =>
      simp only [window,g,Bool.false_eq_true,↓reduceIte]
      rw [measure_iUnion _ (fun z => measurable_window goal h s k (w++[z])),tsum_fintype]
      · simp only [ih]
        let seen := cursor h s w
        let v := fun z : I × X => hit rows goal π k ((seen.2,z.1)::seen.1) z.2
        let K := moveLaw rows π seen.1 seen.2
        have average : hit rows goal π (k+1) seen.1 seen.2 = ∑ z, K.1 z * v z := by
          rw [hit_succ,show goal seen.2 = false from g,Fintype.sum_prod_type]
          simp only [FiniteCredal.expectation,K,v,moveLaw,Bool.false_eq_true,↓reduceIte,Finset.mul_sum,mul_assoc]
        rw [show hit rows goal π (k+1) (cursor h s w).1 (cursor h s w).2 = _ from average]
        rw [ENNReal.ofReal_sum_of_nonneg (fun z _ => mul_nonneg (K.2.1 z) (hit_range rows goal π k _ _).1),Finset.mul_sum]
        apply Finset.sum_congr rfl
        rintro ⟨i,y⟩ _
        rw [next_move rows π h s w i y,cursor_snoc]
        rw [ENNReal.ofReal_mul (K.2.1 (i,y)),mul_assoc]
        rfl
      · intro i j diff
        apply Set.disjoint_left.mpr
        intro ω hi hj
        have fi := (Stream.snoc w i ω).mp ((window_spec goal h s k _ ω).mp hi).1
        have fj := (Stream.snoc w j ω).mp ((window_spec goal h s k _ ω).mp hj).1
        exact diff (fi.2.symm.trans fj.2)

theorem horizon_law (goal : X → Bool) (h : List (X × I)) (s : X) (k : Nat) :
    trajectory rows π h s {ω | ∃ j ≤ k, goal (stateAt s ω j) = true} = ENNReal.ofReal (hit rows goal π k h s) := by
  have event : window goal h s k [] = {ω | ∃ j ≤ k, goal (stateAt s ω j) = true} := by
    ext ω
    simpa only [Set.mem_ofPred_eq,Stream.cylinder_nil,Set.mem_univ,true_and,List.length_nil,Nat.zero_add]
      using window_spec goal h s k [] ω
  have result := window_law rows π goal h s k []
  simpa only [event,Stream.cylinder_nil,measure_univ,one_mul,cursor,List.foldl_nil] using result

theorem eventual_hit (goal : X → Bool) (h : List (X × I)) (s : X) :
    trajectory rows π h s {ω | ∃ j, goal (stateAt s ω j) = true} = ENNReal.ofReal (RectangularEventual.value rows goal π h s) := by
  let events := fun k : Nat => {ω : Nat → I × X | ∃ j ≤ k, goal (stateAt s ω j) = true}
  have growing : Monotone events := fun _ _ le _ ⟨j,bound,g⟩ => ⟨j,bound.trans le,g⟩
  have allEvents : (⋃ k, events k) = {ω | ∃ j, goal (stateAt s ω j) = true} := by
    ext ω
    exact ⟨fun v => by obtain ⟨_,j,_,g⟩ := Set.mem_iUnion.mp v; exact ⟨j,g⟩,
      fun ⟨j,g⟩ => Set.mem_iUnion.mpr ⟨j,j,le_rfl,g⟩⟩
  have continuous := tendsto_measure_iUnion_atTop (μ := trajectory rows π h s) growing
  rw [allEvents] at continuous
  have each := funext (horizon_law rows π goal h s)
  exact tendsto_nhds_unique continuous (show Tendsto ((trajectory rows π h s) ∘ events) atTop _ by
    change Tendsto (fun k => trajectory rows π h s {ω | ∃ j ≤ k, goal (stateAt s ω j) = true}) atTop _
    rw [each]
    exact ENNReal.tendsto_ofReal (RectangularEventual.hit_tends rows goal π h s))

omit [Fintype I] [MeasurableSingletonClass I] in
/-- The hitting event is measurable on the actual action/arrival streams. -/
theorem measurable_hitting_event (goal : X → Bool) (s : X) :
    MeasurableSet {ω : Nat → I × X | ∃ t, goal (stateAt s ω t) = true} := by
  simp only [Set.ofPred_exists]
  apply MeasurableSet.iUnion
  intro t
  change MeasurableSet ((fun ω : Nat → I × X => stateAt s ω t) ⁻¹' {x | goal x = true})
  apply (Set.toFinite _).measurableSet.preimage
  cases t with
  | zero => exact measurable_const
  | succ t => exact measurable_snd.comp (measurable_pi_apply t)

/-- Forget the actions after generating them with the policy. -/
noncomputable def stateLaw (h : List (X × I)) (s : X) : Measure (Nat → X) :=
  (trajectory rows π h s).map (stateAt s)

omit [Fintype X] [Fintype I] [MeasurableSingletonClass X] [MeasurableSingletonClass I] in
private theorem measurable_states (s : X) : Measurable (stateAt (I := I) s) := by
  apply measurable_pi_lambda
  intro t
  cases t with
  | zero => exact measurable_const
  | succ t => exact measurable_snd.comp (measurable_pi_apply t)

instance (h : List (X × I)) (s : X) : IsProbabilityMeasure (stateLaw rows π h s) :=
  Measure.isProbabilityMeasure_map (measurable_states s).aemeasurable

theorem state_eventual (goal : X → Bool) (h : List (X × I)) (s : X) :
    stateLaw rows π h s {ω | ∃ j, goal (ω j) = true} = ENNReal.ofReal (RectangularEventual.value rows goal π h s) := by
  have measurable : MeasurableSet {ω : Nat → X | ∃ t, goal (ω t) = true} := by
    simp only [Set.ofPred_exists]
    exact MeasurableSet.iUnion (fun t => (Set.toFinite {x | goal x = true}).measurableSet.preimage (measurable_pi_apply t))
  rw [stateLaw,Measure.map_apply (measurable_states s) measurable]
  exact eventual_hit rows π goal h s

/-- The same deterministic stationary choices attain the extrema for the
infinite trajectory probabilities, simultaneously for all starting states
and given past histories. -/
theorem optimal_on_paths [Nonempty I] [DecidableEq I] (goal : X → Bool) :
    ∃ lo hi : X → I, ∀ (policy : Policy X I) h s,
      let event := {ω | ∃ t, goal (stateAt s ω t) = true}
      trajectory rows (RectangularFirstPassage.stationary lo) h s event ≤ trajectory rows policy h s event ∧
        trajectory rows policy h s event ≤ trajectory rows (RectangularFirstPassage.stationary hi) h s event := by
  obtain ⟨lo,minimal⟩ := RectangularEventual.minimal rows goal
  obtain ⟨hi,maximal⟩ := RectangularEventual.maximal rows goal
  refine ⟨lo,hi,fun policy h s => ?_⟩
  dsimp only
  simp only [eventual_hit]
  exact ⟨ENNReal.ofReal_le_ofReal (minimal policy h s),ENNReal.ofReal_le_ofReal (maximal policy h s)⟩

namespace Controls
/-- At the hub, false waits and true moves to the goal. -/
private noncomputable def hub (x action : Bool) : Prob Bool := Prob.dirac (x || action)

/-- Wait initially; after each observed action select the opposite one. -/
private noncomputable def alternate : Policy Bool Bool
  | [],_ => Prob.dirac false
  | (_,a)::_,_ => Prob.dirac (!a)

theorem horizons : hit hub id alternate 1 [] false = 0 ∧ hit hub id alternate 2 [] false = 1 := by
  constructor <;> simp [hit_succ,hit_zero,hub,alternate,FiniteCredal.expectation]

/-- The measure concentrates on the specified ordered pair of moves
for the first two ticks. -/
theorem wait_then_go :
    trajectory hub alternate [] false (Stream.cylinder [(false,false),(true,true)]) = 1 := by
  have initial := next_move hub alternate [] false [] false false
  have second := next_move hub alternate [] false [(false,false)] true true
  simp [Stream.cylinder_nil,cursor,advance,alternate,hub] at initial second
  simpa [initial] using second

theorem hit_at_two :
    trajectory hub alternate [] false {ω | ∃ t ≤ 1, stateAt false ω t = true} = 0 ∧
    trajectory hub alternate [] false {ω | ∃ t ≤ 2, stateAt false ω t = true} = 1 := by
  simpa only [id_eq,horizons.1,horizons.2,ENNReal.ofReal_zero,ENNReal.ofReal_one] using
    And.intro (horizon_law hub alternate id [] false 1) (horizon_law hub alternate id [] false 2)

/-- No fixed homogeneous kernel on these same two *observable states*
can match the two finite hitting probabilities of this policy. -/
theorem no_fixed_state_kernel (K : Bool → Prob Bool) :
    ¬ (QualitativeFirstPassage.byTime K id 1 false = hit hub id alternate 1 [] false ∧
       QualitativeFirstPassage.byTime K id 2 false = hit hub id alternate 2 [] false) := by
  rw [horizons.1,horizons.2]
  intro both
  have forced : (K false).1 true = 0 := by
    simpa [QualitativeFirstPassage.byTime_successor,QualitativeFirstPassage.byTime_zero,FiniteCredal.expectation,Fintype.sum_bool] using both.1
  have impossible : (0 : ℝ) = 1 := by
    simpa only [show (2 : Nat) = 1+1 from rfl,QualitativeFirstPassage.byTime_successor K id 1 false,
      id_eq,Bool.false_eq_true,↓reduceIte,FiniteCredal.expectation,Fintype.sum_bool,forced,zero_mul,
      both.1,mul_zero,add_zero] using both.2
  exact zero_ne_one impossible

private noncomputable def coin : Prob Bool :=
  ⟨fun _ => 1/2,fun _ => by norm_num,by rw [Fintype.sum_bool]; norm_num⟩

private noncomputable def reverseCoin : Policy Bool Bool
  | [],_ => coin
  | (_,a)::_,_ => Prob.dirac (!a)

/-- Randomness at the first decision and dependence on its actual outcome
at the next are both visible in the joint trajectory measure. -/
theorem coin_and_past :
    let μ := trajectory hub reverseCoin [] false
    μ (Stream.cylinder [(false,false),(true,true)]) = ENNReal.ofReal (1/2) ∧
    μ (Stream.cylinder [(false,false),(false,false)]) = 0 := by
  have first := next_move hub reverseCoin [] false [] false false
  have go := next_move hub reverseCoin [] false [(false,false)] true true
  have wait := next_move hub reverseCoin [] false [(false,false)] false false
  simp [Stream.cylinder_nil,cursor,advance,reverseCoin,coin,hub] at first go wait
  exact ⟨by simpa using go.trans first,wait⟩

/-- Choosing a homogeneous kernel once from a finite prior still cannot
reproduce this wait/go experiment on the two observable states. For each
fixed kernel its two-tick success probability is at most twice its
one-tick probability, and that linear inequality survives mixing. -/
theorem no_fixed_mixture {M : Type*} [Fintype M] (prior : Prob M) (K : M → Bool → Prob Bool) :
    ¬ (FiniteCredal.expectation prior (fun m => QualitativeFirstPassage.byTime (K m) id 1 false) = 0 ∧
      FiniteCredal.expectation prior (fun m => QualitativeFirstPassage.byTime (K m) id 2 false) = 1) := by
  intro h
  have per (m : M) : QualitativeFirstPassage.byTime (K m) id 2 false ≤
      QualitativeFirstPassage.byTime (K m) id 1 false + QualitativeFirstPassage.byTime (K m) id 1 false := by
    have norm := (K m false).2.2
    rw [Fintype.sum_bool] at norm
    have nonnegative := (K m false).2.1 true
    have bounded : (K m false).1 false ≤ 1 := by linarith
    simp [QualitativeFirstPassage.byTime_successor,QualitativeFirstPassage.byTime_zero]
    nlinarith [mul_nonneg (sub_nonneg.mpr bounded) nonnegative]
  have mixed := RectangularFirstPassage.expectation_mono prior per
  simp only [FiniteCredal.expectation,mul_add,Finset.sum_add_distrib] at mixed h
  linarith

end Controls

end Mettapedia.ProbabilityTheory.Hypercube.RectangularPathLaw
