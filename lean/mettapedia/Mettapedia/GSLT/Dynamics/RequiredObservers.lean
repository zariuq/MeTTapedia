module

public import Mettapedia.GSLT.Dynamics.ObserverPolicies
public import Mathlib.Order.Zorn

/-!
# When do mandatory questions leave one most permissive language?

A question may test one specimen bit after observing a reusable
archive. The full Boolean algebra is part of the requirement:
individual implementability is not joint closure. The mandatory
questions may be infinite and are not assumed Boolean.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Dynamics.RequiredObservers

open Mettapedia.Logic.Metaphysics.Ultrainfinite DecisionTree
open ObserverAccess ObserverAccess.Archive ObserverPolicies

variable (F : Set Event)

def Covers (L : Theory) := ∀ A ∈ F, A ∈ L

def admissible (L : Theory) := Feasible L ∧ Covers F L

def active (x : Stream) := ∃ A ∈ F, Varies A x

def dense := ∀ k x, ∃ y, depth k y = depth k x ∧ active F y

def compatible := ∀ A ∈ F, ∀ B ∈ F, Once consume (A ∩ B)

theorem exists_iff :
    (∃ L, admissible F L) ↔ compatible F := by
  constructor
  · rintro ⟨L,ok,inc⟩ A a B b
    exact ok _ (BooleanSubalgebra.inf_mem (inc _ a) (inc _ b))
  intro ok
  obtain ⟨σ,h⟩ := pair_policy.mp ok
  exact ⟨_,feasible σ,h⟩

/-- Completeness of the maximal-language description, including
for infinitely many mandatory tests. No effective search is claimed. -/
theorem extend (L : Theory) (ok : Feasible L) :
    ∃ K, L ≤ K ∧ Maximal Feasible K := by
  refine zorn_le_nonempty₀ {K | Feasible K} ?_ L ok
  intro c inc chain _ _
  let events := {A : Event | ∃ K ∈ c, A ∈ K}
  have joint : compatible events := by
    rintro A ⟨K,k,a⟩ B ⟨N,n,b⟩
    rcases chain.total k n with le|le
    · exact inc n _ (BooleanSubalgebra.inf_mem (le a) b)
    exact inc k _ (BooleanSubalgebra.inf_mem a (le b))
  obtain ⟨U,good,contains⟩ := (exists_iff events).mpr joint
  exact ⟨U,good,fun V v A h => contains A ⟨V,v,h⟩⟩

theorem maximal_iff {L : Theory} :
    Maximal (admissible F) L ↔
      ∃ σ, Saturated σ ∧ L = language σ ∧ Covers F L := by
  constructor
  · rintro ⟨⟨good,covers⟩,maximal⟩
    have m : Maximal Feasible L :=
      ⟨good,fun _ ok le => maximal ⟨ok,fun A h => le (covers A h)⟩ le⟩
    obtain ⟨σ,s,e⟩ := maximal_classification.mp m
    exact ⟨σ,s,e,covers⟩
  rintro ⟨σ,s,rfl,covers⟩
  exact ⟨⟨feasible _,covers⟩,fun _ ok le =>
    (ObserverPolicies.maximal_iff.mpr s).2 ok.1 le⟩

variable {σ τ : Stream → ℕ}

theorem compatible_locally (a : Covers F (language σ)) (b : Covers F (language τ))
    {x : Stream} (used : active F x) : σ x = τ x := by
  obtain ⟨A,h,v⟩ := used
  exact Local.unique v ((a A h).2 x) ((b A h).2 x)

/-- A finite certificate of a rival choice would extend to a whole
region. Density forces that choice to agree wherever both are certified. -/
theorem largest_of_dense (rich : dense F) (a : Covers F (language σ)) (s : Saturated σ)
    (b : Covers F (language τ)) : language τ ≤ language σ := by
  apply inclusion_iff.mpr
  intro x i li
  obtain ⟨k,near⟩ := li.around
  apply s
  refine ⟨k,fun y eq j lj => ?_⟩
  obtain ⟨l,localAt⟩ := lj.around
  obtain ⟨z,same,used⟩ := rich (max k l) y
  have e : depth k z = depth k y := congrArg (truncate (le_max_left k l)) same
  have h : depth l z = depth l y := congrArg (truncate (le_max_right k l)) same
  exact (localAt z h).atPoint.symm.trans
    ((compatible_locally F a b used).trans (near z (e.trans eq)).atPoint)

theorem greatest (good : compatible F) (rich : dense F) :
    ∃ L, admissible F L ∧ ∀ K, admissible F K → K ≤ L := by
  obtain ⟨K,k,cov⟩ := (exists_iff F).mpr good
  obtain ⟨L,le,m⟩ := extend K k
  obtain ⟨σ,s,rfl⟩ := maximal_classification.mp m
  have a : Covers F (language σ) := fun A h => le (cov A h)
  refine ⟨_,⟨feasible _,a⟩,?_⟩
  rintro T ⟨ok,has⟩
  obtain ⟨τ,sub⟩ := classification.mp ok
  exact sub.trans (largest_of_dense F rich a s (fun A h => sub (has A h)))

/-- A missing neighbourhood gives a whole family of mutually
incompatible extensions, not just one failure. -/
theorem fill_gap {k : ℕ} {x : Stream} (gap : ∀ y, depth k y = depth k x → ¬ active F y)
    (base : Covers F (language σ)) (i : ℕ) :
    ∃ L, admissible F L ∧ test k x i ∈ L := by
  let τ : Stream → ℕ := fun y => if depth k y = depth k x then i else σ y
  refine ⟨language τ,⟨feasible _,?_⟩,test_mem (fun y e => by simp [τ,e])⟩
  intro A h
  refine ⟨(base A h).1,fun y => ?_⟩
  by_cases e : depth k y = depth k x
  · exact local_of_constant (fun varies => gap y e ⟨A,h,varies⟩) _
  simpa only [τ,ite_eq_right e] using (base A h).2 y

theorem determined :
    (∃ L, admissible F L ∧ ∀ K, admissible F K → K ≤ L) ↔
      compatible F ∧ dense F := by
  refine ⟨?_,fun h => greatest F h.1 h.2⟩
  rintro ⟨L,ok,big⟩
  have good := (exists_iff F).mp ⟨L,ok⟩
  obtain ⟨σ,covers⟩ := pair_policy.mp good
  refine ⟨good,fun k x => ?_⟩
  by_contra! gap
  have belongs (i : ℕ) : test k x i ∈ L := by
    obtain ⟨K,h,m⟩ := fill_gap F gap covers i
    exact big K h m
  obtain ⟨j,localAt⟩ := ok.1.common x
  have equal (i : ℕ) : i = j :=
    Local.unique (test_varies k x i) (fun y z e => by simp [test,e])
      (localAt _ (belongs i))
  exact Nat.zero_ne_one ((equal 0).trans (equal 1).symm)

/-- Require agreement on tests at a first signal. Only these
literal finite tests are mandatory, not their Boolean closure. -/
def signals : Set Event :=
  {A | ∃ x i, First x i ∧ A = test (i+1) x i}

theorem signals_covered (b : ℕ) : Covers signals (language (firstOr b)) := by
  rintro _ ⟨x,i,first,rfl⟩
  exact test_mem fun _ e => (first.agree e).value b

theorem signal_active {x : Stream} : active signals x ↔ x ≠ emptyTape := by
  constructor
  · intro h eq
    obtain ⟨A,member,v⟩ := h
    subst x
    exact silence_unlicensed _ _ (licensed_of_varies (signals_covered 0 A member) v)
  intro ne
  obtain ⟨i,first⟩ := (signal_cases x).resolve_left ne
  exact ⟨_,⟨x,i,first,rfl⟩,test_varies ..⟩

theorem dense_signals : dense signals := by
  intro k x
  by_cases e : x = emptyTape
  · subst x
    obtain ⟨y,h,first⟩ := late_signal (k := k) (i := k) le_rfl
    exact ⟨y,h,_,⟨y,k,first,rfl⟩,test_varies ..⟩
  exact ⟨x,rfl,signal_active.mpr e⟩

theorem unique_signal (b : ℕ) :
    IsGreatest {L | admissible signals L} (language (firstOr b)) := by
  refine ⟨⟨feasible _,signals_covered b⟩,?_⟩
  intro L ok
  obtain ⟨τ,sub⟩ := classification.mp ok.1
  exact sub.trans (largest_of_dense signals dense_signals (signals_covered b)
    (ObserverPolicies.maximal_iff.mp (signal_maximal b)) (fun A h => sub (ok.2 A h)))

/-- A finite family of single-run requirements has a common finite
horizon for the *use* of a specimen. -/
theorem horizon (few : F.Finite) (ok : compatible F) :
    ∃ k, ∀ x y, depth k x = depth k y → (active F x ↔ active F y) := by
  obtain ⟨σ,offers⟩ := pair_policy.mp ok
  have one {A : Event} (mem : A ∈ F) :
      ∃ k, ∀ x y, depth k x = depth k y → (Varies A x ↔ Varies A y) := by
    obtain ⟨k,same⟩ := finite_full.mp (offers A mem).1
    refine ⟨k,fun x y eq => ?_⟩
    exact exists_congr fun v => exists_congr fun w =>
      and_congr (same x v y v eq rfl) (not_congr (same x w y w eq rfl))
  suffices ∀ U : Set Event, U.Finite → U ⊆ F →
      ∃ k, ∀ x y, depth k x = depth k y → (active U x ↔ active U y) from
    this F few Set.Subset.rfl
  intro U small
  induction U,small using Set.Finite.induction_on with
  | empty => exact fun _ => ⟨0,fun _ _ _ => by simp [active]⟩
  | @insert A T _ _ ih =>
    intro inc
    obtain ⟨k,a⟩ := one (inc (Set.mem_insert A T))
    obtain ⟨l,t⟩ := ih ((Set.subset_insert A T).trans inc)
    refine ⟨max k l,fun x y eq => ?_⟩
    have reduce (z : Stream) : active (insert A T) z ↔ Varies A z ∨ active T z := by
      simp only [active,Set.mem_insert_iff]
      constructor
      · rintro ⟨B,rfl|h,v⟩
        · exact Or.inl v
        · exact Or.inr ⟨B,h,v⟩
      rintro (v|⟨B,h,v⟩)
      · exact ⟨_,Or.inl rfl,v⟩
      exact ⟨B,Or.inr h,v⟩
    rw [reduce,reduce,a x y (congrArg (truncate (le_max_left k l)) eq),
      t x y (congrArg (truncate (le_max_right k l)) eq)]

theorem finite_dense_iff (few : F.Finite) (ok : compatible F) :
    dense F ↔ ∀ x, active F x := by
  obtain ⟨k,same⟩ := horizon F few ok
  constructor
  · intro rich x
    obtain ⟨y,e,a⟩ := rich k x
    exact (same y x e).mp a
  exact fun h k x => ⟨x,rfl,h x⟩

/-- No finite battery of requirements from the winning language can
force this optimum, including non-canonical or redundant tests. -/
theorem finite_cannot_select_signal (b : ℕ) (few : F.Finite)
    (contained : Covers F (language (firstOr b))) :
    ¬ ∃ L, admissible F L ∧ ∀ K, admissible F K → K ≤ L := by
  intro best
  obtain ⟨ok,rich⟩ := (determined F).mp best
  obtain ⟨A,member,v⟩ := (finite_dense_iff F few ok).mp rich emptyTape
  exact silence_unlicensed _ _ (licensed_of_varies (contained A member) v)

theorem universal_test (i : ℕ) :
    IsGreatest {L | admissible {test 0 emptyTape i} L} (language (fun _ => i)) := by
  let tests : Set Event := {test 0 emptyTape i}
  have covers : Covers tests (language (fun _ => i)) := by
    rintro _ rfl
    exact test_mem fun _ _ => rfl
  have rich : dense tests := by
    intro k x
    refine ⟨x,rfl,_,Set.mem_singleton _,?_⟩
    have e : depth 0 x = depth 0 emptyTape := by
      funext a
      exact a.elim0
    exact ⟨(fun _ => true),(fun _ => false),⟨e,rfl⟩,fun h => Bool.false_ne_true h.2⟩
  obtain ⟨great,good,top⟩ := greatest tests ((exists_iff tests).mp ⟨_,feasible _,covers⟩) rich
  exact ⟨⟨feasible _,covers⟩,fun _ h =>
    (top _ h).trans ((constant_maximal i).2 good.1 (top _ ⟨feasible _,covers⟩))⟩

end Mettapedia.GSLT.Dynamics.RequiredObservers
