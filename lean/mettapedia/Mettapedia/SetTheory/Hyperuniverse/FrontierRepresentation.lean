module

public import Mettapedia.SetTheory.Hyperuniverse.Frontier
public import Mathlib.Data.Finset.Sort

/-!
# Every finite observation has a canonical shared presentation

At a set of roots take the union of the children just once. A sorted
list of references into this common frontier then represents each
root. No hypothesis about the source's sharing pattern is needed.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.SetTheory.Hyperuniverse.Frontier

open Set TopologicalSpace

variable {n : ℕ} {d : Diagram} {xs ys : List ℕ}

/-- A frontier names each of the observations in a set. -/
def Spans (n : ℕ) (d : Diagram) (xs : List ℕ) (s : Set (Stage n)) :=
  ∀ a, a ∈ s ↔ ∃ i ∈ xs, read n d i = a

theorem Canonical.rename_list (h : Canonical n xs d) (eq : ∀ i, i ∈ xs ↔ i ∈ ys) :
    Canonical n ys d := by
  cases n with
  | zero =>
    rw [Canonical] at h ⊢
    exact ⟨h.1,fun i hi => h.2 _ ((eq i).mpr hi)⟩
  | succ n =>
    rw [Canonical] at h ⊢
    exact ⟨h.1,h.2.1,h.2.2.1,fun i hi => h.2.2.2.1 _ ((eq i).mpr hi),
      fun i hi => (eq i).mp (h.2.2.2.2.1 _ hi),h.2.2.2.2.2⟩

theorem vacant (n : ℕ) : Canonical n [] [] := by
  induction n with
  | zero => simp [Canonical]
  | succ n ih => simp [Canonical,ordered,front,ih]

theorem ordered_rows (s : Set Row) (hs : s.Finite) :
    ∃ rs : Level, ordered rs ∧ ∀ r, r ∈ rs ↔ r ∈ s := by
  classical
  let keys := (hs.image key).toFinset
  let back := fun t : ℕ ×ₗ List ℕ => (ofLex t).2
  have law (r : Row) : back (key r) = r := rfl
  have used (t : ℕ ×ₗ List ℕ) : t ∈ keys.sort (· ≤ ·) ↔ ∃ r ∈ s, key r = t := by
    simp [keys]
  refine ⟨(keys.sort (· ≤ ·)).map back, ?_, ?_⟩
  · have eq : ((keys.sort (· ≤ ·)).map back).map key = keys.sort (· ≤ ·) := by
      rw [List.map_map]
      exact List.map_congr_left (fun t ht => by
        obtain ⟨r,_,rfl⟩ := (used _).mp ht
        exact congrArg key (law r)) |>.trans (List.map_id _)
    unfold ordered
    rw [eq]
    exact (Finset.sortedLT_sort keys).pairwise
  · intro r
    rw [List.mem_map]
    constructor
    · rintro ⟨t,ht,rfl⟩
      obtain ⟨a,ha,rfl⟩ := (used _).mp ht
      rwa [law]
    · exact fun hr => ⟨key r,(used _).mpr ⟨r,hr,rfl⟩,law r⟩

def children (n : ℕ) (s : Set (Stage (n+1))) : Set (Stage n) :=
  {a | ∃ b ∈ s, a ∈ (b : Set (Stage n))}

open scoped Classical in
noncomputable def refs (n : ℕ) (d : Diagram) (xs : List ℕ) (b : Stage (n+1)) : Row :=
  (xs.toFinset.filter (fun i => read n d i ∈ (b : Set (Stage n)))).sort (· ≤ ·)

theorem mem_refs {b : Stage (n+1)} {k : ℕ} :
    k ∈ refs n d xs b ↔ k ∈ xs ∧ read n d k ∈ (b : Set (Stage n)) := by
  simp [refs]

variable {s : Set (Stage (n+1))} {rs : Level}

theorem coverage (lower : Spans n d xs (children n s))
    (top : ∀ r, r ∈ rs ↔ r ∈ refs n d xs '' s) (i : ℕ) :
    i ∈ xs ↔ i ∈ rs.flatten := by
  rw [List.mem_flatten]
  constructor
  · intro hi
    obtain ⟨b,hb,hit⟩ := (lower _).mpr ⟨i,hi,rfl⟩
    exact ⟨_,(top _).mpr ⟨b,hb,rfl⟩,mem_refs.mpr ⟨hi,hit⟩⟩
  · rintro ⟨r,hr,h⟩
    obtain ⟨b,_,rfl⟩ := (top r).mp hr
    exact (mem_refs.mp h).1

theorem decode_refs (lower : Spans n d xs (children n s))
    {b : Stage (n+1)} (hb : b ∈ s) {i : ℕ} (eq : atRow (rs :: d) i = refs n d xs b) :
    read (n+1) (rs :: d) i = b := by
  apply Compacts.ext
  ext a
  rw [mem_read,eq]
  constructor
  · rintro ⟨k,hk,rfl⟩
    exact (mem_refs.mp hk).2
  · intro ha
    obtain ⟨k,hk,rfl⟩ := (lower a).mp ⟨b,hb,ha⟩
    exact ⟨k,mem_refs.mpr ⟨hk,ha⟩,rfl⟩

theorem span_next (hs : s.Nonempty) (legal : Canonical n xs d)
    (lower : Spans n d xs (children n s)) :
    ∃ ys e, Canonical (n+1) ys e ∧ Spans (n+1) e ys s := by
  obtain ⟨rows,sort,top⟩ := ordered_rows _ ((Set.toFinite s).image (refs n d xs))
  have ok : Canonical (n+1) (List.range rows.length) (rows :: d) := by
    rw [Canonical]
    refine ⟨?_,sort,?_,fun _ hi => List.mem_range.mp hi,fun _ h => h,
      legal.rename_list (coverage lower top)⟩
    · obtain ⟨b,hb⟩ := hs
      have inside := (top _).mpr ⟨b,hb,rfl⟩
      intro empty
      change rows = [] at empty
      simp [empty] at inside
    · intro r hr
      obtain ⟨b,_,rfl⟩ := (top r).mp hr
      exact (Finset.sortedLT_sort _).pairwise
  refine ⟨_,_,ok,?_⟩
  intro b
  constructor
  · intro hb
    obtain ⟨i,hi,e⟩ := (ok.rows _).mp ((top _).mpr ⟨b,hb,rfl⟩)
    exact ⟨i,hi,decode_refs lower hb e⟩
  · rintro ⟨i,hi,rfl⟩
    obtain ⟨z,hz,h⟩ := (top _).mp ((ok.rows _).mpr ⟨i,hi,rfl⟩)
    rwa [decode_refs lower hz h.symm]

theorem span (n : ℕ) (s : Set (Stage n)) :
    ∃ xs d, Canonical n xs d ∧ Spans n d xs s := by
  induction n with
  | zero =>
    rcases s.eq_empty_or_nonempty with rfl | ⟨p,hp⟩
    · exact ⟨[],[],vacant _,by simp [Spans]⟩
    · refine ⟨[0],[],by simp [Canonical],?_⟩
      intro q
      rw [Subsingleton.elim q p]
      exact ⟨fun _ => ⟨0,List.mem_cons_self,Subsingleton.elim _ _⟩,fun _ => hp⟩
  | succ n ih =>
    rcases s.eq_empty_or_nonempty with rfl | hs
    · exact ⟨[],[],vacant _,by simp [Spans]⟩
    obtain ⟨_,_,h,meaning⟩ := ih (children n s)
    exact span_next hs h meaning

theorem represents (n : ℕ) (s : Stage n) :
    ∃ d, Canonical n [0] d ∧ read n d 0 = s := by
  obtain ⟨xs,d,h,all⟩ := span n {s}
  obtain ⟨k,hk,_⟩ := (all s).mp rfl
  have zero : 0 ∈ xs := by
    cases n with
    | zero =>
      rw [Canonical] at h
      exact h.2 k hk ▸ hk
    | succ n => exact h.present.mpr (Nat.lt_of_le_of_lt (Nat.zero_le k) (h.present.mp hk))
  have same (i) (hi : i ∈ xs) : read n d i = s :=
    (all _).mpr ⟨i,hi,rfl⟩
  refine ⟨d,h.rename_list ?_,same 0 zero⟩
  intro i
  rw [List.mem_singleton]
  exact ⟨fun hi => h.separates hi zero ((same i hi).trans (same 0 zero).symm),
    fun e => e.symm ▸ zero⟩

abbrev Report (n : ℕ) := {d : Diagram // Canonical n [0] d}

noncomputable def representation (n : ℕ) : Report n ≃ Stage n :=
  Equiv.ofBijective (fun d => read n d.val 0)
    ⟨fun x y eq => Subtype.ext ((read_eq_iff x.property y.property).mp eq),
     fun s => by
       obtain ⟨d,h,e⟩ := represents n s
       exact ⟨⟨d,h⟩,e⟩⟩

end Mettapedia.SetTheory.Hyperuniverse.Frontier
