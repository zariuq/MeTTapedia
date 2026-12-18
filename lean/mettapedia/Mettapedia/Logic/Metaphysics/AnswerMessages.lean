module

public import Mettapedia.Logic.Metaphysics.ObservableAnswers
public import Mettapedia.Order.FiniteChainPartition

/-!
# How many extra bits make witness extraction stable?

The publisher sees a stream of public reports and can check each answer
in a finite vocabulary. One message must suffice for all future finite
disjunctive requests, including those justified by later observations.
Its fixed-width cost is determined by the poset of accepted reply sets
in each public fibre. Encoding and decoding work are not counted as bits.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Logic.Metaphysics.Ultrainfinite.DisjunctiveReports.Messages

open Mettapedia.Logic.TheoryModel DisjunctiveAnswers CommitmentFrontier
open Mettapedia.Order.FiniteChainPartition
open Set

variable {X A : Type*} {m : X → Report} {sat : X → A → Prop} {d : ℕ}

abbrev Bits (d : ℕ) := Fin d → Bool

/-- Two worlds which keep the same public reports and get the same
message must have comparable sets of acceptable replies. -/
def separates (m : X → Report) (sat : X → A → Prop) (send : X → Bits d) :=
  ∀ x y, m x = m y → send x = send y →
    profile sat x ⊆ profile sat y ∨ profile sat y ⊆ profile sat x

def fits (m : X → Report) (sat : X → A → Prop) (d : ℕ) :=
  ∀ x, widthLe (profiles sat (fibre m x)) (2^d)

theorem necessary {send : X → Bits d} (ok : separates m sat send) : fits m sat d := by
  intro x
  have rep (p : profiles sat (fibre m x)) :
      ∃ w, m w = m x ∧ profile sat w = p.val := p.property
  choose world view correct using rep
  have code : partitions (fun p => send (world p)) := by
    intro p q eq
    have le := ok _ _ ((view p).trans (view q).symm) eq
    rw [correct,correct] at le
    exact le
  simpa only [Bits,Fintype.card_fun,Fintype.card_bool,Fintype.card_fin] using lower code

abbrev Table (A : Type*) (d : ℕ) := Set (Set A) × (Set A → Bits d)

def usable (t : Table A d) :=
  ∀ p ∈ t.1, ∀ q ∈ t.1, t.2 p = t.2 q → p ⊆ q ∨ q ⊆ p

theorem table (bound : fits m sat d) (x : X) (few : (profiles sat (fibre m x)).Finite) :
    ∃ t : Table A d, usable t ∧ ∀ y, m y = m x → profile sat y ∈ t.1 := by
  classical
  let P := profiles sat (fibre m x)
  have : Finite P := few
  obtain ⟨code,linear⟩ := (partition_iff P (Bits d)).mpr (by
    simp only [Bits,Fintype.card_fun,Fintype.card_bool,Fintype.card_fin]
    exact bound x)
  let f (s : Set A) := if h : s ∈ P then code ⟨s,h⟩ else fun _ => false
  refine ⟨(P,f),?_,fun y eq => ⟨y,eq,rfl⟩⟩
  intro p hp q hq same
  apply linear ⟨p,hp⟩ ⟨q,hq⟩
  change f p = f q at same
  change p ∈ P at hp
  change q ∈ P at hq
  simpa only [f,dite_eq_left hp,dite_eq_left hq] using same

variable [TopologicalSpace X]

theorem open_profile [Finite A] (test : ∀ a, IsClopen {w | sat w a}) (p : Set A) :
    IsOpen {w | profile sat w = p} := by
  have eq : {w | profile sat w = p} = ⋂ a, {w | sat w a ↔ a ∈ p} := by
    ext w
    rw [Set.mem_ofPred_eq,mem_iInter]
    exact Set.ext_iff
  rw [eq]
  apply isOpen_iInter_of_finite
  intro a
  by_cases member : a ∈ p
  · simpa only [member,iff_true] using (test a).isOpen
  simpa [member,compl_def] using (test a).isClosed.isOpen_compl

/-- Select a coding table by asking only public questions. It is
legitimate to return any table working across that whole fibre. -/
theorem plan [CompactSpace X] (hm : Continuous m)
    (pieces : ∀ p, IsOpen {w | profile sat w = p}) (bound : fits m sat d) :
    ∃ t : DecisionTree (Table A d), ∀ x, usable (t.run (m x)) ∧
        profile sat x ∈ (t.run (m x)).1 := by
  let R (x : X) (t : Table A d) := usable t ∧ profile sat x ∈ t.1
  have op (t : Table A d) : IsOpen {x | R x t} := by
    by_cases valid : usable t
    · have eq : {w | R w t} = ⋃ p ∈ t.1, {w | profile sat w = p} := by
        ext w
        simp [R,valid]
      rw [eq]
      exact isOpen_iUnion fun p => isOpen_iUnion fun _ => pieces p
    simp [R,valid]
  apply (Reports.selection_open_iff hm op).mpr
  intro x
  obtain ⟨palette,hit⟩ := isCompact_univ.elim_finite_subcover
    (fun p => {w | profile sat w = p}) pieces (fun _ _ => mem_iUnion.mpr ⟨_,rfl⟩)
  have finite : (profiles sat (fibre m x)).Finite := by
    refine palette.finite_toSet.subset ?_
    rintro _ ⟨w,_,rfl⟩
    obtain ⟨p,hp,e⟩ := mem_iUnion₂.mp (hit (mem_univ w))
    exact (show profile sat w = p from e).symm ▸ hp
  obtain ⟨t,valid,ok⟩ := table bound x finite
  exact ⟨t,fun y eq => ⟨valid,ok y eq⟩⟩

def encode (m : X → Report) (sat : X → A → Prop) (t : DecisionTree (Table A d))
    (x : X) := (t.run (m x)).2 (profile sat x)

omit [TopologicalSpace X] in
theorem encoded {t : DecisionTree (Table A d)}
    (valid : ∀ x, usable (t.run (m x)) ∧ profile sat x ∈ (t.run (m x)).1) :
    separates m sat (encode m sat t) := by
  intro x y he eq
  have hx := (valid x).2
  rw [he] at hx
  unfold encode at eq
  rw [he] at eq
  exact (valid y).1 _ hx _ (valid y).2 eq

theorem encode_continuous (hm : Continuous m)
    (pieces : ∀ p, IsOpen {w | profile sat w = p}) (t : DecisionTree (Table A d)) :
    Continuous (encode m sat t) := by
  apply continuous_discrete_rng.mpr
  intro a
  have eq : encode m sat t ⁻¹' {a} =
      ⋃ p : Set A, {w | profile sat w = p} ∩ {w | (t.run (m w)).2 p = a} := by
    ext x
    simp [encode]
  rw [eq]
  exact isOpen_iUnion fun p => (pieces p).inter
    (DecisionTree.open_test hm t (fun tab => tab.2 p = a))

def publish (m : X → Report) (send : X → Bits d) (x : X) := splice (send x) (m x)

theorem continuous_publish (hm : Continuous m) {send : X → Bits d} (hs : Continuous send) :
    Continuous (publish m send) := by
  apply continuous_pi
  intro i
  by_cases lt : i < d
  · simp only [publish,splice,dite_eq_left lt]
    exact (continuous_apply _).comp hs
  simp only [publish,splice,dite_eq_right lt]
  exact (continuous_apply _).comp hm

omit [TopologicalSpace X] in
theorem publish_eq {send : X → Bits d} {x y : X} :
    publish m send x = publish m send y ↔ m x = m y ∧ send x = send y := by
  constructor
  · intro eq
    refine ⟨funext (fun i => ?_),?_⟩
    · simpa only [publish,splice_add] using congrFun eq (i+d)
    simpa only [publish,depth_splice] using congrArg (depth d) eq
  rintro ⟨h,g⟩
  rw [publish,publish,h,g]

variable [CompactSpace X] [Nonempty A]

theorem publish_iff (hm : Continuous m) (test : ∀ a, IsClopen {w | sat w a})
    {send : X → Bits d} (hs : Continuous send) :
    robust (publish m send) sat ↔ separates m sat send := by
  rw [robust_iff (continuous_publish hm hs) test]
  constructor
  · intro all x y hm' e
    exact all y x (publish_eq.mpr ⟨hm',e⟩) y rfl
  intro ok x u hu v hv
  obtain ⟨views,msg⟩ := publish_eq.mp
    ((show publish m send u = publish m send x from hu).trans
      (show publish m send v = publish m send x from hv).symm)
  exact ok u v views msg

/-- Count fixed-width additional bits, not the work of testing replies
or selecting the table. The lower bound applies to any continuous sender;
the upper bound uses a finite dialogue on the original reports and a
lookup on the actual set of accepted replies. -/
theorem capacity_of_open_profiles (hm : Continuous m) (test : ∀ a, IsClopen {w | sat w a})
    (pieces : ∀ p, IsOpen {w | profile sat w = p}) :
    (∃ send : X → Bits d, Continuous send ∧ robust (publish m send) sat) ↔
      fits m sat d := by
  constructor
  · rintro ⟨_,hs,sound⟩
    exact necessary ((publish_iff hm test hs).mp sound)
  intro room
  obtain ⟨t,ok⟩ := plan hm pieces room
  have hc := encode_continuous hm pieces t
  exact ⟨_,hc,(publish_iff hm test hc).mpr (encoded ok)⟩

theorem capacity [Finite A] (hm : Continuous m) (test : ∀ a, IsClopen {w | sat w a}) :
    (∃ send : X → Bits d, Continuous send ∧ robust (publish m send) sat) ↔
      fits m sat d :=
  capacity_of_open_profiles hm test (open_profile test)

namespace Check

open Three

def flag (w : Fin 3) : Bits 1 := fun _ => decide (w = 2)

theorem one : separates blind accepts flag := by
  intro x y _ eq
  by_cases a : x = 0
  · subst x
    exact Or.inl (fun _ ok => Or.inl (ok.elim id id))
  by_cases b : y = 0
  · subst y
    exact Or.inr (fun _ ok => Or.inl (ok.elim id id))
  have same := congrFun eq 0
  have e : x = y := by
    fin_cases x <;> fin_cases y <;> first | rfl | contradiction
  subst y
  exact Or.inl Subset.rfl

theorem sharp :
    fits blind accepts 1 ∧ ¬ fits blind accepts 0 := by
  refine ⟨necessary one,?_⟩
  intro impossible
  have test (a) : IsClopen {w | accepts w a} := ⟨isClosed_discrete _,isOpen_discrete _⟩
  obtain ⟨f,continuous,works⟩ := (capacity_of_open_profiles continuous_of_discreteTopology
    test (fun _ => isOpen_discrete _)).mpr impossible
  have nested := (publish_iff continuous_of_discreteTopology test continuous).mp works
  have impossibleOrder := nested 1 2 rfl (funext fun i => Fin.elim0 i)
  rcases impossibleOrder with l|r
  · exact (by unfold accepts; decide : ¬ accepts 2 1)
      (l (show 1 ∈ profile accepts 1 from Or.inr rfl))
  exact (by unfold accepts; decide : ¬ accepts 1 2)
    (r (show 2 ∈ profile accepts 2 from Or.inr rfl))

end Check

end Mettapedia.Logic.Metaphysics.Ultrainfinite.DisjunctiveReports.Messages
