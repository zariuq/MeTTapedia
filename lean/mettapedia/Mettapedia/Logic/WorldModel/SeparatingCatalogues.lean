module

public import Mettapedia.Logic.WorldModel.Satisfaction
public import Mettapedia.Logic.TheoryModel.CommitmentFrontier
public import Mathlib.Order.Zorn

/-!
# One catalogue for changing bases and a specified language of questions

A model adequate for one base need not stay adequate after revision.
We characterize a fixed catalogue by its countermodels. Under closure
of realizable theories under nonempty chains, the necessary and sufficient
test reduces to the theories maximal while still refuting a query.
The test concerns consequence, not probabilities or decision algorithms.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Logic.WorldModel.SeparatingCatalogues

open Mettapedia.Logic.TheoryModel CommitmentFrontier
open Satisfaction Set

variable {M S : Type*} (sat : M → S → Prop) (base queries : Set S)

def decides (catalogue : Set M) :=
  ∀ Γ, base ⊆ Γ → ∀ q ∈ queries, CatalogSupports sat catalogue Γ q ↔ Entails sat Γ q

def counter (q : S) (m : M) := m ∈ models sat base ∧ ¬ sat m q

def adequate (catalogue : Set M) :=
  ∀ q ∈ queries, ∀ m, counter sat base q m →
    ∃ n ∈ catalogue, ¬ sat n q ∧ profile sat m ⊆ profile sat n

/-- A catalogue may ignore many refutations. It must retain one
    extending each refuting theory, still refuting the same query. -/
theorem decides_iff (catalogue : Set M) :
    decides sat base queries catalogue ↔ adequate sat base queries catalogue := by
  constructor
  · intro test q demand m bad
    by_contra! no
    have includes : base ⊆ profile sat m := fun _ h => bad.1 h
    apply bad.2
    have supports : CatalogSupports sat catalogue (profile sat m) q := by
      intro n member model
      by_contra rejects
      exact no n member rejects (fun _ h => model h)
    exact (test _ includes q demand).mp supports (m := m) (fun _ h => h)
  intro witnesses Γ sub q demand
  refine ⟨?_,catalog_sound sat catalogue⟩
  intro supported m model
  by_contra rejects
  obtain ⟨n,here,out,above⟩ := witnesses q demand m ⟨(fun _ h => model (sub h)),rejects⟩
  exact out (supported here (fun _ h => above (model h)))

def counterTheories (q : S) := profile sat '' {m | counter sat base q m}

def boundary :=
  {t | ∃ q ∈ queries, Maximal (· ∈ counterTheories sat base q) t}

def chainClosed :=
  ∀ C : Set (Set S), C ⊆ range (profile sat) → IsChain (· ⊆ ·) C →
    C.Nonempty → ⋃₀ C ∈ range (profile sat)

theorem required {catalogue : Set M} (h : decides sat base queries catalogue) :
    boundary sat base queries ⊆ profile sat '' catalogue := by
  rintro T ⟨q,demand,maximal⟩
  obtain ⟨m,bad,rfl⟩ := maximal.1
  obtain ⟨n,here,out,above⟩ := (decides_iff ..).mp h q demand m bad
  have bad' : counter sat base q n := ⟨fun _ h => above (bad.1 h),out⟩
  exact ⟨n,here,Set.Subset.antisymm (maximal.2 ⟨n,bad',rfl⟩ above) above⟩

theorem extend (closed : chainClosed sat) (q : S) {T : Set S}
    (h : T ∈ counterTheories sat base q) :
    ∃ U, T ⊆ U ∧ Maximal (· ∈ counterTheories sat base q) U := by
  apply zorn_subset_nonempty _ _ T h
  intro C sub chain nonempty
  have within : C ⊆ range (profile sat) := by
    intro V mem
    obtain ⟨m,_,rfl⟩ := sub mem
    exact ⟨m,rfl⟩
  obtain ⟨n,eq⟩ := closed C within chain nonempty
  refine ⟨⋃₀ C,⟨n,⟨?_,?_⟩,eq⟩,fun _ m => subset_sUnion_of_mem m⟩
  · intro l premise
    obtain ⟨V,mem⟩ := nonempty
    obtain ⟨m,bad,rfl⟩ := sub mem
    change l ∈ profile sat n
    rw [eq]
    exact mem_sUnion.mpr ⟨_,mem,bad.1 premise⟩
  intro yes
  have inSet : q ∈ profile sat n := yes
  rw [eq] at inSet
  obtain ⟨V,mem,held⟩ := mem_sUnion.mp inSet
  obtain ⟨m,bad,rfl⟩ := sub mem
  exact bad.2 held

theorem boundary_iff (closed : chainClosed sat) (catalogue : Set M) :
    decides sat base queries catalogue ↔
      boundary sat base queries ⊆ profile sat '' catalogue := by
  refine ⟨required sat base queries,?_⟩
  intro subset
  apply (decides_iff ..).mpr
  intro q demand m bad
  obtain ⟨U,above,top⟩ := extend sat base closed q (T := profile sat m) ⟨m,bad,rfl⟩
  obtain ⟨n,here,rfl⟩ := subset ⟨q,demand,top⟩
  refine ⟨n,here,?_,above⟩
  obtain ⟨p,no,same⟩ := top.1
  intro yes
  have e : q ∈ profile sat n := yes
  rw [← same] at e
  exact no.2 e

/-- Up to equality of theories nothing in the boundary can be
    discarded. For extensional structures the least catalogue is unique. -/
def essential := profile sat ⁻¹' boundary sat base queries

theorem essential_iff (closed : chainClosed sat) (extensional : Function.Injective (profile sat))
    (catalogue : Set M) :
    decides sat base queries catalogue ↔ essential sat base queries ⊆ catalogue := by
  rw [boundary_iff sat base queries closed]
  constructor
  · intro test m mem
    obtain ⟨n,here,e⟩ := test mem
    exact extensional e ▸ here
  intro sub T ht
  obtain ⟨q,demand,m⟩ := ht
  obtain ⟨n,_,rfl⟩ := m.1
  exact ⟨n,sub (show profile sat n ∈ boundary sat base queries from ⟨q,demand,m⟩),rfl⟩

/-- Stronger common assumptions can make a previously necessary
    witness irrelevant. -/
theorem strengthen {Γ : Set S} (inc : base ⊆ Γ) {catalogue : Set M}
    (exact : decides sat base queries catalogue) :
    decides sat Γ queries (catalogue ∩ models sat Γ) := by
  intro T above q interest
  rw [← exact T (inc.trans above) q interest]
  exact ⟨fun h _ m model => h ⟨m,fun _ h => model (above h)⟩ model,
    fun h _ m model => h m.1 model⟩

/-- Visibility of a union of question sets can be distributed
    across catalogues. No common model chosen by both is needed. -/
theorem combine {D : Type*} (questions : D → Set S) (shelf : D → Set M)
    (decide : ∀ i, decides sat base (questions i) (shelf i)) :
    decides sat base (⋃ i, questions i) (⋃ i, shelf i) := by
  intro Γ sub q demand
  obtain ⟨i,m⟩ := Set.mem_iUnion.mp demand
  refine ⟨fun h => (decide i Γ sub q m).mp ?_,catalog_sound sat _⟩
  exact fun n here model => h (mem_iUnion.mpr ⟨i,here⟩) model

/-- At fixed base and with all queries, equality of theories is
    equivalent to equality of the possible structures. -/
theorem all_answers (T U : Set S) :
    (∀ q, Entails sat T q ↔ Entails sat U q) ↔ models sat T = models sat U := by
  constructor
  · intro test
    have e : theoryOf sat (models sat T) = theoryOf sat (models sat U) :=
      Set.ext test
    exact (models_theoryOf_models (Sat := sat) T).symm.trans
      ((congrArg (models sat) e).trans (models_theoryOf_models (Sat := sat) U))
  intro e q
  exact Iff.of_eq (congrArg (fun A => q ∈ theoryOf sat A) e)

namespace Ladder

/-- Finite initial segments, each omitting zero. The union of the
    increasing chain is not realized. -/
def holds (m q : ℕ) := 0 < q ∧ q ≤ m

theorem no_boundary : boundary holds ∅ {0} = ∅ := by
  apply eq_empty_iff_forall_notMem.mpr
  rintro T ⟨q,hq,maximal⟩
  obtain rfl := mem_singleton_iff.mp hq
  obtain ⟨m,_,rfl⟩ := maximal.1
  have above : profile holds m ⊆ profile holds (m+1) :=
    fun _ h => ⟨h.1,Nat.le_succ_of_le h.2⟩
  have back : profile holds (m+1) ⊆ profile holds m :=
    maximal.2 ⟨m+1,⟨by simp,fun h => (lt_irrefl 0 h.1).elim⟩,rfl⟩ above
  exact Nat.not_succ_le_self m (back (show m+1 ∈ profile holds (m+1) from
    ⟨Nat.succ_pos _,le_rfl⟩)).2

theorem cofinal (C : Set ℕ) :
    decides holds ∅ {0} C ↔ ∀ m : ℕ, ∃ n ∈ C, m ≤ n := by
  rw [decides_iff]
  constructor
  · intro ok m
    obtain ⟨n,h,_,incl⟩ := ok 0 rfl m ⟨by simp,fun h => lt_irrefl 0 h.1⟩
    refine ⟨n,h,?_⟩
    cases m with
    | zero => exact Nat.zero_le _
    | succ k =>
      exact (incl (show k+1 ∈ profile holds (k+1) from ⟨Nat.succ_pos _,le_rfl⟩)).2
  rintro big q hq m _
  obtain rfl := mem_singleton_iff.mp hq
  obtain ⟨n,h,le⟩ := big m
  exact ⟨n,h,fun h => lt_irrefl 0 h.1,fun _ h => ⟨h.1,h.2.trans le⟩⟩

end Ladder

end Mettapedia.Logic.WorldModel.SeparatingCatalogues
