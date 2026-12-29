module

public import Mettapedia.GSLT.Coordination.CoalitionLogic.Semitopology3Valued

/-!
# Fresh names and coalition judgments

When each voter can distinguish only finitely many names, a single
generic fresh name suffices to evaluate every vote of a finite group.
This permits the fresh quantifier to commute with the three-valued
coalition and contraquorum modalities. Neither arbitrary existential
choice nor an infinite family with unbounded joint support has this law.
-/

@[expose] public section
set_option autoImplicit false

namespace Mettapedia.GSLT.Coordination.CoalitionLogic.FreshNames

variable {N V A B : Type*}

/-- Evaluation at a generic fresh atom. Existence of an atom outside
any finite support is used below to obtain uniqueness. -/
def FreshValue (f : N → A) (a : A) : Prop :=
  ∃ support : Finset N, ∀ n ∉ support, f n = a

theorem unique [Infinite N] {f : N → A} {a b : A} (ha : FreshValue f a)
    (hb : FreshValue f b) : a = b := by
  classical
  obtain ⟨s, hs⟩ := ha
  obtain ⟨t, ht⟩ := hb
  obtain ⟨n, hn⟩ := Infinite.exists_notMem_finset (s ∪ t)
  simp only [Finset.mem_union, not_or] at hn
  exact (hs n hn.1).symm.trans (ht n hn.2)

/-- Every proposed fresh atom can be moved without changing any input
name. A deterministic representation needs extra structure, such as a
private supply, even though its generic truth value below is canonical. -/
theorem move_fresh [Infinite N] (s : Finset N) (a : N) (ha : a ∉ s) :
    ∃ π : Equiv.Perm N, (∀ x ∈ s, π x = x) ∧ π a ≠ a := by
  classical
  obtain ⟨b, hb⟩ := Infinite.exists_notMem_finset (insert a s)
  simp only [Finset.mem_insert, not_or] at hb
  refine ⟨Equiv.swap a b, ?_, by simpa using hb.1⟩
  intro x hx
  exact Equiv.swap_apply_of_ne_of_ne (by rintro rfl; contradiction)
    (by rintro rfl; exact hb.2 hx)

theorem no_equivariant_selection [Infinite N] (pick : Finset N → N) (s : Finset N)
    (outside : pick s ∉ s) :
    ¬ ∀ π : Equiv.Perm N, pick (s.map π.toEmbedding) = π (pick s) := by
  intro equivariant
  obtain ⟨π, fixes, moved⟩ := move_fresh s (pick s) outside
  have same : s.map π.toEmbedding = s := by
    ext x
    rw [Finset.mem_map]
    constructor
    · rintro ⟨y, hy, rfl⟩
      exact (fixes y hy).symm ▸ hy
    · exact fun hx => ⟨x, hx, fixes x hx⟩
  exact moved ((equivariant π).symm.trans (congrArg pick same))

/-- A finite support in the permutation sense determines the generic
value. It suffices to transpose two atoms outside the support. -/
theorem of_support [Infinite N] (f : N → A) (s : Finset N)
    (stable : ∀ π : Equiv.Perm N, (∀ x ∈ s, π x = x) → ∀ n, f (π n) = f n) :
    ∃! a, FreshValue f a := by
  classical
  obtain ⟨n, hn⟩ := Infinite.exists_notMem_finset s
  have fresh : FreshValue f (f n) := by
    refine ⟨s, fun m hm => ?_⟩
    have fixes : ∀ x ∈ s, Equiv.swap n m x = x := by
      intro x hx
      exact Equiv.swap_apply_of_ne_of_ne (by rintro rfl; contradiction) (by rintro rfl; contradiction)
    simpa using stable (Equiv.swap n m) fixes n
  exact ⟨f n, fresh, fun _ h => unique h fresh⟩

/-- All votes agree with their respective generic values simultaneously,
so even a nonmonotone observer of the finite vector can be used. -/
theorem aggregate [Finite V] (combine : (V → A) → B) {vote : V → N → A} {generic : V → A}
    (h : ∀ v, FreshValue (vote v) (generic v)) :
    FreshValue (fun n => combine fun v => vote v n) (combine generic) := by
  classical
  let _ := Fintype.ofFinite V
  choose s hs using h
  refine ⟨Finset.univ.biUnion s, fun n hn => congrArg combine (funext fun v => ?_)⟩
  exact hs v n fun hv => hn (Finset.mem_biUnion.mpr ⟨v, Finset.mem_univ _, hv⟩)

theorem coalition [Finite V] [Infinite N] (T : ArbitrarySemitopology V)
    {vote : V → N → ThreeVal} {generic : V → ThreeVal}
    (h : ∀ v, FreshValue (vote v) (generic v)) (r : ThreeVal) :
    FreshValue (fun n => E T fun v => vote v n) r ↔ r = E T generic := by
  have joint := aggregate (E T) h
  exact ⟨fun hr => unique hr joint, fun eq => eq.symm ▸ joint⟩

theorem contraquorum [Finite V] [Infinite N] (T : ArbitrarySemitopology V)
    {vote : V → N → ThreeVal} {generic : V → ThreeVal}
    (h : ∀ v, FreshValue (vote v) (generic v)) (r : ThreeVal) :
    FreshValue (fun n => D T fun v => vote v n) r ↔ r = D T generic := by
  have joint := aggregate (D T) h
  exact ⟨fun hr => unique hr joint, fun eq => eq.symm ▸ joint⟩

namespace Controls

/-- Unanimity is a coalition with just one nonempty actionable set. -/
def unanimous (V : Type*) : ArbitrarySemitopology V where
  actionable U := U = ∅ ∨ U = Set.univ
  actionable_empty := .inl rfl
  actionable_univ := .inr rfl
  actionable_sUnion F h := by
    rcases Set.eq_empty_or_nonempty (⋃₀ F) with e | ⟨x, hx⟩
    · exact .inl e
    obtain ⟨U, hU, inside⟩ := Set.mem_sUnion.mp hx
    rcases h U hU with rfl | rfl
    · exact False.elim inside
    exact .inr (Set.univ_subset_iff.mp (Set.subset_sUnion_of_mem hU))

theorem unanimous_true [Nonempty V] (f : V → ThreeVal) :
    E (unanimous V) f = .t ↔ ∀ v, f v = .t := by
  rw [E_eq_t_iff]
  constructor
  · rintro ⟨q, ⟨hne, e | e⟩, yes⟩ v
    · exact (hne.ne_empty e).elim
    · exact yes v (e.symm ▸ Set.mem_univ v)
  · exact fun h => ⟨Set.univ, ⟨Set.univ_nonempty, Or.inr rfl⟩, fun v _ => h v⟩

/-- Each voter accepts a particular name. No single name pleases both. -/
theorem existential_fails :
    E (unanimous Bool) (fun v => ThreeVal.ofProp (∃ n : Bool, v = n)) = .t ∧
    ¬ ∃ n : Bool, E (unanimous Bool) (fun v => ThreeVal.ofProp (v = n)) = .t := by
  simp only [unanimous_true, ThreeVal.ofProp_eq_t_iff]
  exact ⟨fun v => ⟨v, rfl⟩, fun ⟨_, h⟩ => Bool.false_ne_true ((h false).trans (h true).symm)⟩

/-- Each voter excludes its own number. No finite union of the supports
suffices to decide unanimity over all voters. -/
theorem infinite_fails :
    (∀ v : ℕ, FreshValue (fun n : ℕ => ThreeVal.ofProp (v ≠ n)) .t) ∧
    ¬ FreshValue (fun n : ℕ => E (unanimous ℕ) fun v => ThreeVal.ofProp (v ≠ n)) .t := by
  constructor
  · intro v
    exact ⟨{v}, fun n hn => (ThreeVal.ofProp_eq_t_iff _).mpr (Ne.symm (by simpa using hn))⟩
  · rintro ⟨s, h⟩
    obtain ⟨n, hn⟩ := Infinite.exists_notMem_finset s
    exact (ThreeVal.ofProp_eq_t_iff (n ≠ n)).mp ((unanimous_true _).mp (h n hn) n) rfl

end Controls
end Mettapedia.GSLT.Coordination.CoalitionLogic.FreshNames
