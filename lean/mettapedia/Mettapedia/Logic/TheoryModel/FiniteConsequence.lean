module

public import Mettapedia.Logic.TheoryModel.CommitmentFrontier
public import Mathlib.Data.Set.Finite.Lattice

/-!
# Finite witnesses and directed unions of possible theories

A generic model of a base realizes exactly its consequences.
Assuming such models, compactness of consequence is equivalent to
closure of realizable theories under nonempty directed unions.
Without that realization property one can still use the closed
theories themselves. No decidability of either relation is assumed.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Logic.TheoryModel.FiniteConsequence

open CommitmentFrontier Set

variable {M S : Type*} (sat : M → S → Prop)

def compact :=
  ∀ Γ : Set S, ∀ q, Entails sat Γ q → ∃ E ⊆ Γ, E.Finite ∧ Entails sat E q

def realizesClosures :=
  ∀ Γ, theoryOf sat (models sat Γ) ∈ range (profile sat)

def directedClosed :=
  ∀ C : Set (Set S), C ⊆ range (profile sat) → DirectedOn (· ⊆ ·) C →
    C.Nonempty → ⋃₀ C ∈ range (profile sat)

/-- Finitary consequence is exactly closure of the closed theories
    under nonempty directed unions. -/
def closedTheories := {T : Set S | theoryOf sat (models sat T) = T}

theorem compact_of_union (union : ∀ C ⊆ closedTheories sat,
    DirectedOn (· ⊆ ·) C → C.Nonempty → ⋃₀ C ∈ closedTheories sat) : compact sat := by
  intro Γ q yes
  let C := (fun T => theoryOf sat (models sat T)) '' {T : Set S | T ⊆ Γ ∧ T.Finite}
  have closed : C ⊆ closedTheories sat := by
    rintro _ ⟨T,_,rfl⟩
    exact theoryOf_models_theoryOf _
  have dir : DirectedOn (· ⊆ ·) C := by
    rintro _ ⟨T,⟨sub,fin⟩,rfl⟩ _ ⟨U,⟨more,few⟩,rfl⟩
    exact ⟨_,⟨T ∪ U,⟨union_subset sub more,fin.union few⟩,rfl⟩,
      theoryOf_anti (models_anti subset_union_left),
      theoryOf_anti (models_anti subset_union_right)⟩
  have B : theoryOf sat (models sat (⋃₀ C)) = ⋃₀ C :=
    union _ closed dir ⟨_,∅,⟨empty_subset _,finite_empty⟩,rfl⟩
  have size : Γ ⊆ ⋃₀ C := by
    intro p hp
    exact mem_sUnion.mpr ⟨_,⟨{p},⟨singleton_subset_iff.mpr hp,finite_singleton p⟩,rfl⟩,
      subset_theoryOf_models _ (mem_singleton _)⟩
  have covered : q ∈ ⋃₀ C :=
    B ▸ (show q ∈ theoryOf sat (models sat (⋃₀ C)) from theoryOf_anti (models_anti size) yes)
  obtain ⟨_,⟨T,⟨sub,fin⟩,rfl⟩,ok⟩ := mem_sUnion.mp covered
  exact ⟨T,sub,fin,ok⟩

theorem union_of_compact (comp : compact sat) {C : Set (Set S)}
    (closed : C ⊆ closedTheories sat) (dir : DirectedOn (· ⊆ ·) C)
    (used : C.Nonempty) : ⋃₀ C ∈ closedTheories sat := by
  refine Set.Subset.antisymm ?_ (subset_theoryOf_models _)
  intro q h
  obtain ⟨U,sub,fin,ok⟩ := comp _ q h
  obtain ⟨T,m,inc⟩ := dir.exists_mem_subset_of_finite_of_subset_sUnion used fin sub
  have eq : theoryOf sat (models sat T) = T := closed m
  exact mem_sUnion.mpr ⟨T,m,eq ▸ (show q ∈ theoryOf sat (models sat T)
    from theoryOf_anti (models_anti inc) ok)⟩

theorem range_eq (generic : realizesClosures sat) :
    range (profile sat) = closedTheories sat := by
  apply Set.Subset.antisymm
  · rintro _ ⟨m,rfl⟩
    exact Set.Subset.antisymm (fun _ valid => @valid m (fun _ h => h))
      (subset_theoryOf_models _)
  intro T eq
  change theoryOf sat (models sat T) = T at eq
  exact eq ▸ generic T

theorem compact_iff (generic : realizesClosures sat) :
    compact sat ↔ directedClosed sat := by
  unfold directedClosed
  rw [range_eq sat generic]
  exact ⟨fun h _ closed dir used => union_of_compact sat h closed dir used,
    compact_of_union sat⟩

/-- A difference detectable by adding an arbitrary set of premises
    is already detectable by adding finitely many of them. -/
theorem finite_test (comp : compact sat) (B C : Set S) (q : S) :
    (∀ E : Set S, E.Finite → (Entails sat (B ∪ E) q ↔ Entails sat (C ∪ E) q)) ↔
      (∀ E, Entails sat (B ∪ E) q ↔ Entails sat (C ∪ E) q) := by
  refine ⟨?_,fun all E _ => all E⟩
  have move (X Y : Set S) (h : ∀ F : Set S, F.Finite →
      Entails sat (X ∪ F) q → Entails sat (Y ∪ F) q) (E : Set S)
      (yes : Entails sat (X ∪ E) q) : Entails sat (Y ∪ E) q := by
    obtain ⟨T,sub,fin,small⟩ := comp _ q yes
    have le : T ⊆ X ∪ (T ∩ E) := by
      intro i m
      exact (sub m).elim Or.inl (fun e => Or.inr ⟨m,e⟩)
    have after := h (T ∩ E) (fin.inter_of_left _)
      (theoryOf_anti (models_anti le) small)
    exact theoryOf_anti (models_anti (union_subset_union_right _ inter_subset_right)) after
  intro small E
  exact ⟨move B C (fun F f => (small F f).mp) E,
    move C B (fun F f => (small F f).mpr) E⟩

namespace Controls

/-- Admitting marker 1 on an infinite base forces every sentence.
    On a finite base the marker does not force sentence 0. -/
abbrev Allowed := {T : Set ℕ // T.Finite ∨ 1 ∉ T ∨ T = Set.univ}

def holds (m : Allowed) (i : ℕ) := i ∈ m.val

theorem finite_verdict {T : Set ℕ} (f : T.Finite) (q : ℕ) :
    Entails holds T q ↔ q ∈ T :=
  ⟨fun h => h (m := ⟨T,Or.inl f⟩) (fun _ x => x),fun h _ m => m h⟩

theorem finite_only (T : Set ℕ) (f : T.Finite) :
    Entails holds (∅ ∪ T) 0 ↔ Entails holds ({1} ∪ T) 0 := by
  rw [empty_union,finite_verdict f,finite_verdict ((finite_singleton 1).union f)]
  simp

def tail := {n : ℕ | 2 ≤ n}

theorem infinite_difference :
    ¬ Entails holds (∅ ∪ tail) 0 ∧ Entails holds ({1} ∪ tail) 0 := by
  constructor
  · intro test
    rw [empty_union] at test
    exact (by decide : ¬ 2 ≤ (0 : ℕ))
      (test (m := ⟨tail,Or.inr (Or.inl (by change ¬ 2 ≤ (1 : ℕ); decide))⟩) (fun _ h => h))
  rintro ⟨U,fin|absent|rfl⟩ seen
  · obtain ⟨n,bound⟩ := fin.bddAbove
    have := bound (show n+2 ∈ U from seen (.inr (show n+2 ∈ tail from Nat.le_add_left _ _)))
    omega
  · exact (absent (seen (.inl rfl))).elim
  exact Set.mem_univ _

theorem necessary : ¬ compact holds :=
  fun h => infinite_difference.1 (((finite_test _ h ∅ {1} 0).mp finite_only tail).mpr
    infinite_difference.2)

end Controls

end Mettapedia.Logic.TheoryModel.FiniteConsequence
