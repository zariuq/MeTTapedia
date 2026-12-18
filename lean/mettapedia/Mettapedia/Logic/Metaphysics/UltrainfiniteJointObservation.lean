module

public import Mettapedia.Logic.Metaphysics.ObservableReports
public import Mettapedia.Topology.Quasicontinuity

/-!
# Joint observations of a stream

Individually, a report may preserve all possible replies under every
finite prefix without being decidable by a finite interaction. Requiring
this to remain true alongside every individually adequate Boolean
partner changes the class to exactly the finite decision trees.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Logic.Metaphysics.Ultrainfinite.JointObservation

open Mettapedia.Topology.Quasicontinuity Set TopologicalSpace

abbrev Tape := ℕ → Bool

section ReportTopology

variable {X W : Type*} (m : X → Tape)

def completeOn (D : Set X) :=
  ∀ n x, ∃ t ∈ D, depth n (m t) = depth n (m x)

def coversOn (f : X → W) (D : Set X) :=
  ∀ n x, ∃ t ∈ D, depth n (m t) = depth n (m x) ∧ f t = f x

def reliableOn (f : X → W) :=
  ∀ D : Set X, D.Countable → completeOn m D → coversOn m f D

abbrev complete := completeOn (X := Tape) id
abbrev covers (f : Tape → W) := coversOn id f
abbrev reliable (f : Tape → W) := reliableOn id f

theorem cylinder (n : ℕ) (x : Tape) : IsOpen {t | depth n t = depth n x} :=
  (isOpen_discrete {depth n x}).preimage (continuous_depth n)

abbrev reportTopology := TopologicalSpace.induced m inferInstance

theorem on_dense {D : Set X} : completeOn m D ↔ @Dense X (reportTopology m) D := by
  let _ : TopologicalSpace X := reportTopology m
  constructor
  · intro test
    apply dense_iff_inter_open.mpr
    rintro U hu ⟨x,hx⟩
    obtain ⟨V,hv,rfl⟩ := isOpen_induced_iff.mp hu
    obtain ⟨n,h⟩ := exists_depth_subset hv hx
    obtain ⟨t,mem,eq⟩ := test n x
    exact ⟨t,h _ eq,mem⟩
  intro dense n x
  exact dense.exists_mem_open ((cylinder n (m x)).preimage continuous_induced_dom) ⟨x,rfl⟩

variable [TopologicalSpace W] [DiscreteTopology W]

theorem on_captures {f : X → W} {D : Set X} :
    coversOn m f D ↔ @captures X W (reportTopology m) _ f D := by
  let _ : TopologicalSpace X := reportTopology m
  constructor
  · rintro test U hu V _ ⟨x,hx,hit⟩
    obtain ⟨P,hp,rfl⟩ := isOpen_induced_iff.mp hu
    obtain ⟨n,h⟩ := exists_depth_subset hp hx
    obtain ⟨t,mem,eq,same⟩ := test n x
    exact ⟨t,mem,h _ eq,by rwa [mem_preimage,same]⟩
  intro h n x
  exact h _ ((cylinder n (m x)).preimage continuous_induced_dom)
    _ (isOpen_discrete {f x}) ⟨x,rfl,rfl⟩

theorem on_quasi {f : X → W} :
    reliableOn m f ↔ @Quasicontinuous X W (reportTopology m) _ f := by
  let _ : TopologicalSpace X := reportTopology m
  let _ : SecondCountableTopology X := secondCountableTopology_induced X Tape m
  simp only [reliableOn,on_captures,on_dense,countable_samples]

end ReportTopology

variable {W : Type*}

theorem complete_iff {D : Set Tape} : complete D ↔ Dense D := by
  have e := on_dense (D := D) (id : Tape → Tape)
  rw [reportTopology,induced_id] at e
  exact e

section Discrete

variable [TopologicalSpace W] [DiscreteTopology W] {f : Tape → W}

private theorem regular : RegularSpace W :=
  RegularSpace.of_exists_mem_nhds_isClosed_subset fun _ U h =>
    ⟨U,h,isClosed_discrete _,Subset.rfl⟩

theorem covers_iff {D : Set Tape} : covers f D ↔ captures f D := by
  have e := on_captures (f := f) (D := D) id
  rw [reportTopology,induced_id] at e
  exact e

theorem reliable_iff : reliable f ↔ Quasicontinuous f := by
  have e := on_quasi id (f := f)
  rw [reportTopology,induced_id] at e
  exact e

/-- Joint evaluation uses one sample point for both answers.
No assumption of computability is made on the competing tests. -/
theorem finite_query_iff :
    (∀ g : Tape → Bool, reliable g → reliable (fun x => (f x,g x))) ↔
      ∃ t : DecisionTree W, t.run = f := by
  simp only [reliable_iff]
  let _ : RegularSpace W := regular
  exact (pairs_iff (f := f)).trans continuous_iff_exists_decisionTree

theorem fixed_iff {D : Set Tape} (enough : complete D) :
    (∀ g : Tape → Bool, covers g D → covers (fun x => (f x,g x)) D) ↔
      ∀ x ∉ D, ContinuousAt f x := by
  simp only [covers_iff]
  let _ : RegularSpace W := regular
  exact fixed_partner (f := f) (complete_iff.mp enough)

end Discrete

section General

variable {X W : Type*} [TopologicalSpace W] [DiscreteTopology W] {m : X → Tape} {f : X → W}

theorem pair_report_iff :
    (∀ g : X → Bool, reliableOn m g → reliableOn m (fun x => (f x,g x))) ↔
      @Continuous X W (reportTopology m) _ f := by
  simp only [on_quasi]
  let _ : TopologicalSpace X := reportTopology m
  let _ : RegularSpace W := regular
  exact pairs_iff

theorem same_report (hc : @Continuous X W (reportTopology m) _ f) {x y : X}
    (eq : m x = m y) : f x = f y := by
  let _ : TopologicalSpace X := reportTopology m
  have opened := (isOpen_discrete {f y}).preimage hc
  obtain ⟨U,_,e⟩ := isOpen_induced_iff.mp opened
  change x ∈ f ⁻¹' {f y}
  rw [← e,mem_preimage,eq,← mem_preimage,e]
  exact rfl

theorem realizable [TopologicalSpace X] [CompactSpace X] [Nonempty W] (hm : Continuous m) :
    (∀ g : X → Bool, reliableOn m g → reliableOn m (fun x => (f x,g x))) ↔
      ∃ d : DecisionTree W, ∀ x, d.run (m x) = f x := by
  rw [pair_report_iff]
  constructor
  · intro hc
    exact (Reports.realizable_iff hm f).mpr
      ⟨continuous_iff_le_induced.mpr ((continuous_iff_le_induced.mp hm).trans
        (continuous_iff_le_induced.mp hc)),fun _ _ => same_report hc⟩
  rintro ⟨d,h⟩
  have e : d.run ∘ m = f := funext h
  rw [← e]
  let _ : TopologicalSpace X := reportTopology m
  exact d.continuous_run.comp continuous_induced_dom

end General

/-- The first positive bit, if there is one. -/
def first (i : ℕ) (x : Tape) := x i = true ∧ ∀ j < i, x j = false

def silent : Tape := fun _ => false

def side (odd : Bool) : Set Tape :=
  {x | ∃ i, first i x ∧ i % 2 = odd.toNat}

theorem unique_first {i j : ℕ} {x : Tape} (p : first i x) (q : first j x) : i = j := by
  rcases lt_trichotomy i j with h|h|h
  · exact Bool.false_ne_true ((q.2 i h).symm.trans p.1) |>.elim
  · exact h
  · exact Bool.false_ne_true ((p.2 j h).symm.trans q.1) |>.elim

theorem apart : Disjoint (side false) (side true) := by
  rw [Set.disjoint_left]
  rintro x ⟨i,p,z⟩ ⟨j,q,o⟩
  have eq := unique_first p q
  exact Nat.zero_ne_one (z.symm.trans ((congrArg (· % 2) eq).trans o))

theorem open_side (odd : Bool) : IsOpen (side odd) := by
  apply isOpen_iff_forall_mem_open.mpr
  rintro x ⟨i,p,yes⟩
  refine ⟨_,?_,cylinder (i+1) x,rfl⟩
  intro t same
  have agree := depth_eq_depth_iff.mp same
  exact ⟨i,⟨(agree i (by omega)).trans p.1,
    fun j hj => (agree j (by omega)).trans (p.2 j hj)⟩,yes⟩

/-- Both parities can follow any amount of initial silence. -/
theorem limit_silent (odd : Bool) : silent ∈ closure (side odd) := by
  apply mem_closure_iff.mpr
  intro U hu hx
  obtain ⟨n,h⟩ := exists_depth_subset hu hx
  let i := 2*n + odd.toNat
  let f : Tape := fun j => decide (i = j)
  have before (j : ℕ) (lt : j < i) : f j = false := by simp [f,ne_of_gt lt]
  refine ⟨f,h _ (depth_eq_depth_iff.mpr (fun k hk => before k (by unfold i; omega))),
    i,⟨by simp [f],before⟩,?_⟩
  cases odd <;> simp [i]

theorem leaves_silence {x : Tape} (neq : x ≠ silent) :
    x ∈ side false ∨ x ∈ side true := by
  have yes : ∃ i, x i = true := by
    by_contra no
    apply neq
    funext j
    exact Bool.eq_false_iff.mpr fun h => no ⟨j,h⟩
  let i := Nat.find yes
  have best : first i x :=
    ⟨Nat.find_spec yes,fun j earlier => Bool.eq_false_iff.mpr (Nat.find_min yes earlier)⟩
  rcases Nat.mod_two_eq_zero_or_one i with h|h
  · exact .inl ⟨i,best,h⟩
  · exact .inr ⟨i,best,h⟩

/-- Report one parity of the first signal, accepting silence as a
boundary case. This is a set-theoretic predicate, not a terminating scan. -/
noncomputable def accepts (odd : Bool) : Tape → Bool := boundaryTest (side odd)

theorem individual (odd : Bool) : reliable (accepts odd) :=
  reliable_iff.mpr (boundary_quasi (open_side _))

theorem accepts_iff (b : Bool) (x : Tape) :
    accepts b x = true ↔ x ∈ side b ∨ x = silent := by
  rw [accepts,boundaryTest_iff]
  constructor
  · intro h
    by_cases zero : x = silent
    · exact .inr zero
    left
    have impossible (other : Bool) (opposite : Disjoint (side other) (side b))
        (member : x ∈ side other) : x ∈ side b := by
      obtain ⟨_,l,r⟩ := mem_closure_iff.mp h _ (open_side other) member
      exact (Set.disjoint_left.mp opposite l r).elim
    rcases leaves_silence zero with l|r <;> cases b
    · exact l
    · exact impossible false apart l
    · exact impossible true apart.symm r
    · exact r
  rintro (member|rfl)
  · exact subset_closure member
  · exact limit_silent _

theorem together (x : Tape) :
    (accepts false x, accepts true x) = (true,true) ↔ x = silent := by
  simp only [Prod.mk.injEq,accepts_iff]
  exact ⟨fun ⟨h,k⟩ => h.elim
    (fun l => k.resolve_left (Set.disjoint_left.mp apart l)) id, fun e => ⟨.inr e,.inr e⟩⟩

/-- Neither individual ability to observe a reply nor separate
prefix-completeness recovers this shared witness. -/
theorem incompatible : ¬ reliable (fun x => (accepts false x,accepts true x)) := by
  intro both
  obtain ⟨x,yes⟩ := reliable_iff.mp both silent univ isOpen_univ (mem_univ _)
    {(true,true)} (isOpen_discrete _) ((together silent).mpr rfl)
  have sub : univ ∩ (fun x => (accepts false x,accepts true x)) ⁻¹' {(true,true)}
      ⊆ {silent} := fun y h => (together y).mp h.2
  have one := interior_mono sub yes
  have eq : x = silent := interior_subset one
  subst x
  exact cantor_not_isOpen_singleton silent
    (interior_eq_iff_isOpen.mp (Subset.antisymm interior_subset (singleton_subset_iff.mpr one)))

theorem no_tree :
    ¬ ∃ t : DecisionTree Bool, t.run = accepts false :=
  fun h => incompatible ((finite_query_iff.mpr h) _ (individual true))

/-- The order-sensitive test for the very first bit is safe. -/
theorem first_bit : ∀ g : Tape → Bool, reliable g → reliable (fun x => (x 0,g x)) :=
  finite_query_iff.mpr ⟨_,run_query_zero⟩

theorem off_silence (b : Bool) {x : Tape} (nz : x ≠ silent) :
    ContinuousAt (accepts b) x := by
  obtain ⟨j,atX⟩ : ∃ j, x ∈ side j :=
    (leaves_silence nz).elim (fun h => ⟨false,h⟩) (fun h => ⟨true,h⟩)
  have read (z : Tape) (yes : z ∈ side j) : accepts b z = true ↔ b = j := by
    rw [accepts_iff]
    refine ⟨?_,fun eq => Or.inl (eq.symm ▸ yes)⟩
    rintro (⟨i,p,value⟩|rfl) <;> obtain ⟨k,q,other⟩ := yes
    · have eq := value.symm.trans ((congrArg (· % 2) (unique_first p q)).trans other)
      cases b <;> cases j <;> first | rfl | contradiction
    · exact (Bool.false_ne_true q.1).elim
  rw [continuousAt_def]
  intro V hv
  refine mem_nhds_iff.mpr ⟨_,?_,open_side j,atX⟩
  intro t ht
  change accepts b t ∈ V
  rw [Bool.eq_iff_iff.mpr ((read _ ht).trans (read _ atX).symm)]
  exact mem_of_mem_nhds hv

theorem include_silence {D : Set Tape} (enough : complete D) :
    covers (fun x => (accepts false x,accepts true x)) D ↔ silent ∈ D := by
  constructor
  · intro test
    obtain ⟨t,mem,_,e⟩ := test 0 silent
    dsimp only at e
    rw [(together _).mpr rfl] at e
    rwa [← (together t).mp e]
  intro included
  exact covers_iff.mpr (sample_pair
    (fun x absent => off_silence false (fun eq => absent (eq.symm ▸ included)))
    ((reliable_iff.mp (individual true)).sample (complete_iff.mp enough)))

theorem exceptional_case {D : Set Tape} (enough : complete D) :
    (∀ g : Tape → Bool, covers g D → covers (fun x => (accepts false x,g x)) D) ↔
      silent ∈ D := by
  refine ⟨fun h => (include_silence enough).mp
    (h _ (covers_iff.mpr ((reliable_iff.mp (individual true)).sample (complete_iff.mp enough)))),?_⟩
  intro included
  exact (fixed_iff enough).mpr fun x out => off_silence _ (fun h => out (h.symm ▸ included))

end Mettapedia.Logic.Metaphysics.Ultrainfinite.JointObservation
