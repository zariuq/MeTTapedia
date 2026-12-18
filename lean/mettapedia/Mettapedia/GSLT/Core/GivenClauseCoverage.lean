module

public import Mettapedia.GSLT.Core.RankedGivenClause

/-!
# Coverage by the last activated premise

The clock can distinguish occurrences more finely than the inference
system does. Projecting an occurrence to its clause must not forget a
premise. Once every waiting occurrence receives a turn, every nonempty
finite family of clauses seen anywhere in the run has a first instant of
joint activation. This does not require the generator to be history-free,
or the clauses to be distinct.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Core.GivenClauseLoop.Timed

open Mettapedia.GSLT.Core WeightedOccurrenceControl

universe u v w
variable {N : Type u} {A : Type v} {C : Type w} {k : ℕ}

def active (view : N → C) (s : Snapshot N A k) : Set C :=
  {p | ∃ x ∈ s.processed, view x = p}

def pending (view : N → C) (s : Snapshot N A k) : Set C :=
  {p | ∃ x ∈ s.passive.live, view x = p}

def seen (view : N → C) (s : Snapshot N A k) : Set C := active view s ∪ pending view s

variable (view : N → C) [DecidableEq N]
variable {sys : System N A} {clock : ℕ → Fin k} {t : ℕ → Snapshot N A k}

theorem active_step (path : Follows sys clock t) {n : ℕ} {g : N}
    (h : pick clock t n = some g) :
    active view (t (n+1)) = insert (view g) (active view (t n)) := by
  ext p
  simp [active,(activates path h).1,or_comm,eq_comm]

theorem seen_step (path : Follows sys clock t) {n : ℕ} {g : N}
    (h : pick clock t n = some g) :
    seen view (t (n+1)) = seen view (t n) ∪
      {p | ∃ c ∈ sys.generate g (t n).processed, view c = p} := by
  have perm := List.perm_cons_erase (chosen h)
  ext p
  rw [seen,active_step view path h]
  simp only [seen,pending,Set.mem_union,Set.mem_insert_iff,Set.mem_ofPred_eq,
    (activates path h).2,List.mem_append,perm.mem_iff,List.mem_cons]
  grind

theorem seen_idle (path : Follows sys clock t) {n : ℕ} (h : pick clock t n = none) :
    seen view (t (n+1)) = seen view (t n) := by
  obtain ⟨e,g,f⟩ := idle path h
  simp [seen,pending,active,e,f,g]

theorem active_mono (path : Follows sys clock t) {i j : ℕ} (le : i ≤ j) :
    active view (t i) ⊆ active view (t j) := by
  rintro p ⟨x,hx,rfl⟩
  exact ⟨x,processed_mono path le hx,rfl⟩

theorem seen_mono (path : Follows sys clock t) {i j : ℕ} (le : i ≤ j) :
    seen view (t i) ⊆ seen view (t j) := by
  induction le with
  | refl => exact Set.Subset.rfl
  | @step n _ ih =>
    cases h : pick clock t n with
    | none => rwa [seen_idle view path h]
    | some g =>
      rw [seen_step view path h]
      exact ih.trans Set.subset_union_left

theorem eventually_active (path : Follows sys clock t) (service : Serves clock t)
    {i : ℕ} {p : C} (arrived : p ∈ seen view (t i)) :
    ∃ n, p ∈ active view (t n) := by
  rcases arrived with active|⟨g,live,rfl⟩
  · exact ⟨i,active⟩
  obtain ⟨j,_,picked⟩ := service _ _ live
  exact ⟨j+1,by rw [active_step view path picked]; exact Set.mem_insert _ _⟩

theorem jointly_active (path : Follows sys clock t) (service : Serves clock t)
    (ps : List C) (arrive : ∀ p ∈ ps, ∃ i, p ∈ seen view (t i)) :
    ∃ n, ∀ p ∈ ps, p ∈ active view (t n) := by
  induction ps with
  | nil => exact ⟨0,by simp⟩
  | cons p ps ih =>
    obtain ⟨_,ready⟩ := arrive p List.mem_cons_self
    obtain ⟨i,hi⟩ := eventually_active view path service ready
    obtain ⟨j,hj⟩ := ih (fun q h => arrive q (List.mem_cons_of_mem _ h))
    refine ⟨max i j,?_⟩
    intro q h
    rcases List.mem_cons.mp h with rfl|e
    · exact active_mono view path (le_max_left ..) hi
    exact active_mono view path (le_max_right ..) (hj _ e)

/-- An empty initial active set makes the first joint appearance a
genuine activation of a premise. The generator is called at that step
on the selected occurrence and the *previous* processed list. -/
theorem last_premise (path : Follows sys clock t) (service : Serves clock t)
    (start : (t 0).processed = []) {ps : List C} (used : ps ≠ [])
    (arrive : ∀ p ∈ ps, ∃ i, p ∈ seen view (t i)) :
    ∃ n g, pick clock t n = some g ∧ view g ∈ ps ∧
      ∀ p ∈ ps, p = view g ∨ p ∈ active view (t n) := by
  classical
  have whenReady := jointly_active view path service ps arrive
  have positive : Nat.find whenReady ≠ 0 := by
    intro hz
    obtain ⟨p,hp⟩ := List.exists_mem_of_ne_nil ps used
    have first := Nat.find_spec whenReady p hp
    rw [hz] at first
    simp [active,start] at first
  obtain ⟨n,eq⟩ := Nat.exists_eq_succ_of_ne_zero positive
  have before := Nat.find_min whenReady (show n < Nat.find whenReady by omega)
  have now := Nat.find_spec whenReady
  rw [eq] at now
  cases h : pick clock t n with
  | none =>
    exact (before (by simpa only [active,(idle path h).2.1] using now)).elim
  | some g =>
    simp only [active_step view path h,Set.mem_insert_iff] at now
    refine ⟨n,g,h,?_,now⟩
    by_contra absent
    exact before (fun p hp => (now p hp).resolve_left (by rintro rfl; exact absent hp))

/-- The version needed when old premises and newly activated clauses
also carry scores, occurrence stamps, or proof objects. -/
theorem covers_rule (path : Follows sys clock t) (service : Serves clock t)
    (start : (t 0).processed = []) {ps : List C} (used : ps ≠ [])
    (arrive : ∀ p ∈ ps, ∃ i, p ∈ seen view (t i))
    {Q : Set C → Prop} (localStep : ∀ g history, view g ∈ ps →
      (∀ p ∈ ps, p = view g ∨ ∃ h ∈ history, view h = p) →
      Q {c | ∃ x ∈ sys.generate g history, view x = c})
    (mono : ∀ {P R}, P ⊆ R → Q P → Q R) : ∃ i, Q (seen view (t i)) := by
  obtain ⟨n,g,h,mem,ready⟩ := last_premise view path service start used arrive
  refine ⟨n+1,?_⟩
  rw [seen_step view path h]
  exact mono Set.subset_union_right (localStep _ _ mem ready)

end Mettapedia.GSLT.Core.GivenClauseLoop.Timed
