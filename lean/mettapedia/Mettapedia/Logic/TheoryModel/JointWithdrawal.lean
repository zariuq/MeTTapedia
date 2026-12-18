module

public import Mettapedia.Logic.TheoryModel.Withdrawal

/-!
# Sharing a theory between observers

Each observer has its own models and a set of names it may withdraw.
First choose the observer once. Next allow different observers to edit
the same theory. A finite history uses finitely many sets of permissions,
even when the community is infinite.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Logic.TheoryModel.JointWithdrawal

open Withdrawal

variable {I Sent : Type*} {Str : I → Type*}
  (Sat : ∀ i, Str i → Sent → Prop) (K : I → Set Sent)

def separately (S T : Set Sent) := ∀ i, Same (Sat i) (K i) S T

/-- Each observer may have a different reason for hiding a sentence. -/
def shared (S : Set Sent) := {φ | ∀ i, φ ∈ hull (Sat i) (K i) S}

variable {S T : Set Sent}

theorem included : S ⊆ shared Sat K S := fun _ h _ => .inl h

theorem absorbed (i : I) :
    hull (Sat i) (K i) (shared Sat K S) = hull (Sat i) (K i) S :=
  Set.Subset.antisymm
    ((hull_mono _ (show shared Sat K S ⊆ hull (Sat i) (K i) S from
      fun _ h => h i)).trans (hull_idem ..).le)
    (hull_mono _ (included ..))

theorem shared_eq : separately Sat K S T ↔ shared Sat K S = shared Sat K T := by
  constructor
  · intro equiv
    ext x
    exact forall_congr' fun i => by
      rw [(hull_eq _).mp ((exact_iff _).mpr (equiv i))]
  · intro eq i
    rw [← exact_iff,hull_eq,← absorbed Sat K,eq,absorbed]

theorem greatest (eq : separately Sat K T S) : T ⊆ shared Sat K S :=
  (included Sat K).trans ((shared_eq ..).mp eq).le

theorem same_shared : separately Sat K (shared Sat K S) S := by
  intro i
  rw [← exact_iff,hull_eq,absorbed]

/-- A withdrawal is authorized by the observer making that edit. -/
inductive Edit where
  | add (A : Set Sent)
  | withdraw (i : I) (D : Set Sent) (legal : D ⊆ K i)

def run : List (Edit K) → Set Sent → Set Sent
  | [], S => S
  | .add A :: es, S => run es (S ∪ A)
  | .withdraw _ D _ :: es, S => run es (S \ D)

def together (S T : Set Sent) :=
  ∀ es : List (Edit K), ∀ i, models (Sat i) (run K es S) = models (Sat i) (run K es T)

def rights (F : List I) : Set Sent := {φ | ∃ i ∈ F, φ ∈ K i}

/-- Compile a batch cancellation to withdrawals with local authority. -/
theorem cancel (F : List I) (D : Set Sent) (ok : D ⊆ rights K F) :
    ∃ es : List (Edit K), ∀ S, run K es S = S \ D := by
  induction F generalizing D with
  | nil =>
    have empty : D = ∅ := by
      exact Set.eq_empty_of_forall_notMem fun φ h => by
        obtain ⟨_,bad,_⟩ := ok h
        exact List.not_mem_nil bad
    exact ⟨[],fun S => by simp [run,empty]⟩
  | cons i F ih =>
    have rest : D \ K i ⊆ rights K F := by
      rintro φ ⟨d,out⟩
      obtain ⟨j,hj,h⟩ := ok d
      rcases List.mem_cons.mp hj with rfl|old
      · exact (out h).elim
      exact ⟨j,old,h⟩
    obtain ⟨es,eq⟩ := ih _ rest
    refine ⟨.withdraw i (D ∩ K i) Set.inter_subset_right :: es,fun S => ?_⟩
    rw [run,eq]
    ext x
    simp only [Set.mem_sdiff,Set.mem_inter_iff]
    tauto

theorem histories :
    together Sat K S T ↔ ∀ (F : List I) i, Same (Sat i) (rights K F) S T := by
  constructor
  · intro test F i D ok
    obtain ⟨es,eq⟩ := cancel K F D ok
    rw [← eq,← eq]
    exact test es i
  intro h es i
  induction es generalizing S T with
  | nil =>
    simpa [run] using h [] i ∅ (Set.empty_subset _)
  | cons e es ih =>
    cases e with
    | add A =>
      rw [run,run]
      apply ih
      intro F j
      rw [← exact_iff,key_add,key_add,(exact_iff _).mpr (h F j)]
    | withdraw k D ok =>
      rw [run,run]
      apply ih
      intro F j A valid
      have merge (U : Set Sent) : (U \ D) \ A = U \ (D ∪ A) := by
        ext x
        simp only [Set.mem_sdiff,Set.mem_union]
        tauto
      rw [merge,merge]
      apply h (k::F) j
      rintro x (d|a)
      · exact ⟨k,List.mem_cons_self,ok d⟩
      obtain ⟨l,mem,hx⟩ := valid a
      exact ⟨l,List.mem_cons_of_mem k mem,hx⟩

def combined : Set Sent := {φ | ∃ i, φ ∈ K i}

theorem pooled_sound (h : separately Sat (fun _ => combined K) S T) :
    together Sat K S T := by
  rw [histories]
  intro F i D ok
  apply h i
  intro x hx
  obtain ⟨j,_,mem⟩ := ok hx
  exact ⟨j,mem⟩

theorem finite_cover (cover : ∃ F, combined K ⊆ rights K F) :
    together Sat K S T ↔ separately Sat (fun _ => combined K) S T := by
  obtain ⟨F,ok⟩ := cover
  exact ⟨fun h i D sub => (histories ..).mp h F i D (sub.trans ok),pooled_sound Sat K⟩

/-- The permission-only criterion is sharp. If it fails, *one bit*
already supplies a satisfaction relation separating the two protocols. -/
theorem cover_iff :
    (∃ F, combined K ⊆ rights K F) ↔
      ∀ (R : I → Bool → Sent → Prop) (S T : Set Sent),
        together R K S T → separately R (fun _ => combined K) S T := by
  constructor
  · intro h R _ _
    exact (finite_cover R K h).mp
  intro exactFor
  by_contra no
  have missed (F : List I) : ∃ x ∈ combined K, x ∉ rights K F := by
    by_contra! h
    exact no ⟨F,fun x hx => h x hx⟩
  obtain ⟨p,hp,_⟩ := missed []
  obtain ⟨i,hi⟩ := hp
  let R : I → Bool → Sent → Prop := fun _ b _ => b = true
  let T := combined K \ {p}
  have localEq : together R K (combined K) T := by
    rw [histories]
    intro F j D sub
    obtain ⟨x,hx,miss⟩ := missed (i::F)
    have ne : x ≠ p := by
      rintro rfl
      exact miss ⟨i,List.mem_cons_self,hi⟩
    have nd : x ∉ D := by
      intro hxD
      obtain ⟨a,ma,ok⟩ := sub hxD
      exact miss ⟨a,List.mem_cons_of_mem _ ma,ok⟩
    ext b
    exact ⟨fun h _ _ => h (b := x) ⟨hx,nd⟩,fun h _ _ => h (b := x) ⟨⟨hx,ne⟩,nd⟩⟩
  have eq := exactFor R _ _ localEq i T Set.sdiff_subset
  have m : false ∈ models (R i) (T \ T) := fun _ bad => (bad.2 bad.1).elim
  rw [← eq] at m
  have absurd : false = true := m (b := p) ⟨⟨i,hi⟩,fun bad => bad.2 rfl⟩
  cases absurd

namespace Controls

/-- Observer i can cancel premise i. All premises demand the same bit. -/
def one (i : ℕ) : Set ℕ := {i}
def bit (_ : ℕ) (b : Bool) (_ : ℕ) := b = true

private theorem outside (F : List ℕ) : ∃ n, n ≠ 0 ∧ n ∉ rights one F := by
  have large (l : List ℕ) : ∃ k, ∀ n ∈ l, n < k := by
    induction l with
    | nil => exact ⟨0,fun _ h => (List.not_mem_nil h).elim⟩
    | cons a l ih =>
      obtain ⟨k,h⟩ := ih
      refine ⟨k+a+1,fun n m => ?_⟩
      rcases List.mem_cons.mp m with rfl|old
      · omega
      specialize h n old
      omega
  obtain ⟨k,h⟩ := large (0::F)
  have pos := h 0 List.mem_cons_self
  refine ⟨k,by omega,?_⟩
  rintro ⟨i,hi,rfl⟩
  exact Nat.lt_irrefl _ (h _ (List.mem_cons_of_mem _ hi))

theorem all_finite_histories :
    together bit one Set.univ ({0}ᶜ : Set ℕ) := by
  rw [histories]
  intro F i D ok
  obtain ⟨k,hk,out⟩ := outside F
  have v : k ∉ D := fun h => out (ok h)
  ext b
  constructor
  · intro h _ _
    exact h (b := k) ⟨Set.mem_univ _,v⟩
  · intro h _ _
    exact h (b := k) ⟨hk,v⟩

theorem pooled_separates :
    ¬ separately bit (fun _ => combined one) Set.univ ({0}ᶜ : Set ℕ) := by
  intro h
  have eq := h 0 ({0}ᶜ : Set ℕ) (fun n _ => ⟨n,rfl⟩)
  have m : false ∈ models (bit 0) (({0}ᶜ : Set ℕ) \ {0}ᶜ) :=
    fun _ bad => (bad.2 bad.1).elim
  rw [← eq] at m
  have impossible : false = true := m (b := 0) ⟨Set.mem_univ _,fun bad => bad rfl⟩
  cases impossible

end Controls

end Mettapedia.Logic.TheoryModel.JointWithdrawal
