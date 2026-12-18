module

public import Mettapedia.Logic.WorldModel.Basic
public import Mathlib.Data.Set.Finite.Basic

/-!
# Withdrawal and overlapping routes

A column describes which routes report the same observation. A test is
a set of still active routes; it sees existence, not attribution. What
must a receiver remember if it can change that set? Finite and arbitrary
columns can have different answers, even for the same tests.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Logic.WorldModel.RouteWithdrawal

open Set

variable {R A : Type*}

abbrev Archive (R A : Type*) := Set (R × A)

def delivered (book : Archive R A) (live : Set R) : Set A :=
  {a | ∃ r ∈ live, (r,a) ∈ book}

theorem union_delivery (left right : Archive R A) (live : Set R) :
    delivered (left ∪ right) live = delivered left live ∪ delivered right live := by
  ext a
  change (∃ r ∈ live, (r,a) ∈ left ∨ (r,a) ∈ right) ↔
    (∃ r ∈ live, (r,a) ∈ left) ∨ ∃ r ∈ live, (r,a) ∈ right
  grind

@[instance_reducible]
def world (R A : Type*) : MonoidalWorldModel (Archive R A) (Set R) (Set A) where
  revise := (· ∪ ·)
  empty := ∅
  extract := delivered
  revise_assoc := union_assoc
  revise_empty_left := empty_union
  revise_empty_right := union_empty

def hits (tests : Set (Set R)) (column : Set R) : Set (Set R) :=
  {u | u ∈ tests ∧ ∃ r ∈ u, r ∈ column}

/-- The permitted edits can isolate one route from a competing support,
without necessarily isolating it from the entire population. -/
def Isolates (tests classOf : Set (Set R)) : Prop :=
  ∀ c ∈ classOf, ∀ r ∉ c, ∃ u ∈ tests, r ∈ u ∧ Disjoint u c

theorem recover_iff (tests classOf : Set (Set R))
    (extend : ∀ c ∈ classOf, ∀ r, insert r c ∈ classOf) :
    Set.InjOn (hits tests) classOf ↔ Isolates tests classOf := by
  constructor
  · intro inj c hc r hr
    by_contra impossible
    have same : hits tests (insert r c) = hits tests c := by
      ext u
      constructor
      · rintro ⟨hu,i,hi,mem⟩
        refine ⟨hu, ?_⟩
        rcases Set.mem_insert_iff.mp mem with rfl | m
        · by_contra no
          exact impossible ⟨u,hu,hi,Set.disjoint_left.mpr
            (fun {j} hj mj => no ⟨j,hj,mj⟩)⟩
        · exact ⟨i,hi,m⟩
      · rintro ⟨hu,i,hi,m⟩
        exact ⟨hu,i,hi,Set.mem_insert_of_mem _ m⟩
    exact hr ((inj (extend c hc r) hc same) ▸ Set.mem_insert r c)
  · intro isolate
    have incl : ∀ {s c}, c ∈ classOf → hits tests s = hits tests c → s ⊆ c := by
      intro s c hc e r hr
      by_contra h
      obtain ⟨u, test, ru, away⟩ := isolate c hc r h
      have present : u ∈ hits tests s := ⟨test,r,ru,hr⟩
      obtain ⟨_,i,ui,ci⟩ := show u ∈ hits tests c from e ▸ present
      exact Set.disjoint_left.mp away ui ci
    exact fun _ ha _ hb e => Set.Subset.antisymm (incl hb e) (incl ha e.symm)

theorem arbitrary_iff (tests : Set (Set R)) :
    Function.Injective (hits tests) ↔ ∀ r, {r} ∈ tests := by
  rw [← Set.injOn_univ, recover_iff tests univ (by simp)]
  constructor
  · intro h r
    obtain ⟨u,test,present,away⟩ := h {r}ᶜ (mem_univ _) r (by simp)
    have hu : u = {r} := Set.Subset.antisymm
      (fun i hi => by by_contra h; exact Set.disjoint_left.mp away hi h)
      (singleton_subset_iff.mpr present)
    exact hu ▸ test
  · intro h c _ r hr
    exact ⟨{r},h r,mem_singleton _,disjoint_singleton_left.mpr hr⟩

def column (book : Archive R A) (a : A) : Set R := {r | (r,a) ∈ book}

theorem exact (tests classOf : Set (Set R)) (h : Isolates tests classOf)
    (extend : ∀ c ∈ classOf, ∀ r, insert r c ∈ classOf)
    (left right : Archive R A)
    (l : ∀ a, column left a ∈ classOf) (r : ∀ a, column right a ∈ classOf)
    (same : ∀ live ∈ tests, delivered left live = delivered right live) : left = right := by
  ext ⟨i,a⟩
  have eq : column left a = column right a := by
    apply (recover_iff tests classOf extend).mpr h (l a) (r a)
    ext u
    change (u ∈ tests ∧ a ∈ delivered left u) ↔ (u ∈ tests ∧ a ∈ delivered right u)
    exact and_congr_right (fun test => (same u test) ▸ Iff.rfl)
  change i ∈ column left a ↔ i ∈ column right a
  rw [eq]

theorem finite_withdrawals :
    Set.InjOn (hits {u : Set R | uᶜ.Finite}) {s | s.Finite} := by
  refine (recover_iff _ _ (fun c hc r => Set.Finite.insert r hc)).mpr ?_
  intro c hc r hr
  exact ⟨cᶜ,by simpa using hc,hr,disjoint_compl_left⟩

/-- Finitely many withdrawals suffice for finite columns, not for
unrestricted ones over an infinite population. -/
theorem infinite_population [Infinite R] :
    ¬ Function.Injective (hits {u : Set R | uᶜ.Finite}) := by
  intro hi
  obtain ⟨i⟩ := (inferInstance : Nonempty R)
  have rest : ({i} : Set R)ᶜ.Finite := (arbitrary_iff _).mp hi i
  have all := (Set.finite_singleton i).union rest
  exact Set.infinite_univ (by simpa using all)

theorem same_report :
    let a : Archive Bool ℕ := {(false,7)}
    let b : Archive Bool ℕ := {(true,7)}
    delivered a univ = delivered b univ ∧ delivered a {true} ≠ delivered b {true} := by
  constructor
  · ext x
    simp [delivered]
  · intro h
    have m : 7 ∈ delivered {(true,7)} {true} := ⟨true,by simp,by simp⟩
    rw [← h] at m
    simp [delivered] at m

end Mettapedia.Logic.WorldModel.RouteWithdrawal
