module

public import Mettapedia.Machines.MatchReadPrefix

/-!
# Observing the first provider

The first nonempty bucket wins. Looking inside its first record can still
give a negative answer. That is different from continuing to the next
bucket. The observer may forget most of the record.

Buckets are independently replaceable and a probe returns one whole bucket.
A negative probe of an earlier bucket is as important as the winning probe
whenever two possible providers give different observations. Repeated
addresses on a path need only one probe.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Machines.PreparedQuery.FirstObservation

open ReadOnlyQuery

variable {K A R : Type} {s t : K → List A} {path seen : List K} {see : Option A → R}

/-- The list of earlier misses lives only until the first hit. -/
def scan [DecidableEq K] (see : Option A → R) :
    List K → List K → Program K (List A) R
  | _, [] => .pure (see none)
  | seen, k :: ks =>
      if k ∈ seen then scan see seen ks
      else .read k fun
        | [] => scan see (k :: seen) ks
        | a :: _ => .pure (see (some a))

theorem result [DecidableEq K] (empty : ∀ k ∈ seen, s k = []) :
    (run s (scan see seen path)).answer = see (path.flatMap s).head? := by
  induction path generalizing seen with
  | nil => rfl
  | cons k ks ih =>
    rw [scan, List.flatMap_cons]
    split
    · rename_i h
      rw [empty k h, List.nil_append, ih empty]
    · cases h : s k with
      | nil =>
        simp only [run, h, List.nil_append]
        exact ih (by simpa [h] using empty)
      | cons a xs => simp only [run, h, List.cons_append, List.head?_cons]

theorem footprint [DecidableEq K] (empty : ∀ k ∈ seen, s k = []) (q : K) :
    q ∈ probes s (scan see seen path) ↔ q ∈ required s path ∧ q ∉ seen := by
  induction path generalizing seen with
  | nil => simp [required, scan, probes, run]
  | cons k ks ih =>
    rw [scan, required]
    split
    · rename_i h
      rw [empty k h, ih empty]
      by_cases eq : q = k <;> simp [eq, h]
    · rename_i fresh
      cases h : s k with
      | nil =>
        have tail := ih (seen := k :: seen) (by simpa [h] using empty)
        simp only [probes, run, h, List.map_cons, List.mem_cons, List.isEmpty_nil,
          ↓reduceIte] at tail ⊢
        by_cases eq : q = k <;> simp [eq, fresh, tail]
      | cons a xs => by_cases eq : q = k <;> simp [probes, run, h, eq, fresh]

theorem once [DecidableEq K] (empty : ∀ k ∈ seen, s k = []) :
    (probes s (scan see seen path)).Nodup := by
  induction path generalizing seen with
  | nil => exact List.nodup_nil
  | cons k ks ih =>
    rw [scan]
    split
    · exact ih empty
    · cases h : s k with
      | nil =>
        have empty' : ∀ q ∈ k :: seen, s q = [] := by simpa [h] using empty
        have skip : k ∉ probes s (scan see (k :: seen) ks) := by
          rw [footprint empty']
          simp
        simp only [probes, run, h, List.map_cons, List.nodup_cons]
        exact ⟨skip, ih empty'⟩
      | cons a xs => simp [probes, run, h]

/-- At every probed key a replacement can become the first provider. -/
private theorem promoted [DecidableEq K] {q : K} (needed : q ∈ required s path) (a : A) :
    (path.flatMap (fun k => if k = q then [a] else s k)).head? = some a := by
  induction path with
  | nil => contradiction
  | cons k ks ih =>
    by_cases h : k = q
    · simp [h]
    · cases cell : s k with
      | nil =>
        have rest : q ∈ required s ks := by simpa [required, cell, Ne.symm h] using needed
        simpa [List.flatMap_cons, h, cell] using ih rest
      | cons v vs => simp [required, cell, Ne.symm h] at needed

/-- Two distinct observations of present providers suffice. In particular
the observer need not distinguish a present provider from every miss. -/
def Separates (see : Option A → R) : Prop :=
  ∃ a b, see (some a) ≠ see (some b)

/-- Exactly which keys a snapshot has to retain against arbitrary edits.
The snapshot can be any set of addresses and the search order can repeat. -/
theorem sufficient_iff [DecidableEq K] (sep : Separates see) (hold : K → Prop) :
    (∀ t : K → List A, (∀ k, hold k → t k = s k) →
      see (path.flatMap t).head? = see (path.flatMap s).head?) ↔
      ∀ k ∈ required s path, hold k := by
  constructor
  · intro reuse q need
    by_contra miss
    have same (a : A) : see (some a) = see (path.flatMap s).head? := by
      rw [← promoted need a]
      apply reuse
      intro k kept
      exact ite_eq_right (by intro eq; exact miss (eq ▸ kept))
    obtain ⟨a,b,ne⟩ := sep
    exact ne ((same a).trans (same b).symm)
  · intro keep t agree
    have eq := run_eq_of_agrees s t (scan see [] path) (by
      intro row found
      have reads : row.1 ∈ probes s (scan see [] path) := List.mem_map_of_mem found
      have needed := ((footprint (by simp) _).mp reads).1
      exact (agree _ (keep _ needed)).trans (run_agrees _ _ row found))
    simpa only [result (seen := []) (by simp)] using congrArg Observation.answer eq

theorem mandatory [DecidableEq K] (sep : Separates see)
    (p : Program K (List A) R) (ok : ∀ t, (run t p).answer = see (path.flatMap t).head?) :
    required s path ⊆ probes s p := by
  have keep := (sufficient_iff (s := s) (path := path) sep (· ∈ probes s p)).mp
  have stable : ∀ t : K → List A, (∀ k, k ∈ probes s p → t k = s k) →
      see (path.flatMap t).head? = see (path.flatMap s).head? := by
    intro t agree
    rw [← ok, ← ok, run_eq_of_agrees s t p]
    intro row found
    exact (agree _ (List.mem_map_of_mem found)).trans (run_agrees s p row found)
  exact fun _ h => keep stable _ h

theorem optimal [DecidableEq K] (sep : Separates see)
    (p : Program K (List A) R) (ok : ∀ t, (run t p).answer = see (path.flatMap t).head?) :
    (run s (scan see [] path)).reads.length ≤ (run s p).reads.length := by
  have subset : probes s (scan see [] path) ⊆ probes s p := by
    intro k hit
    exact mandatory sep p ok ((footprint (by simp) k).mp hit).1
  simpa only [probes, List.length_map] using
    (once (by simp)).length_le_of_subset subset

/-- If every present provider looks the same, proving existence can be
cheaper. On a two-key path the second hit alone then suffices. -/
theorem reversed [DecidableEq K] (collapse : ∀ a b, see (some a) = see (some b))
    (x y : K) :
    ∀ t : K → List A, (run t (scan see [] [y,x])).answer =
      see ([x,y].flatMap t).head? := by
  intro t
  rw [result (by simp)]
  cases tX : t x <;> cases tY : t y <;> simp [tX, tY]
  exact collapse _ _

/-- Every correct adaptive reader must inspect the prefix on all inputs
exactly when two available providers can be told apart. -/
theorem boundary [DecidableEq K] [Nonempty A] {x y : K} (different : x ≠ y) :
    (∀ (p : Program K (List A) R),
      (∀ t, (run t p).answer = see ([x,y].flatMap t).head?) →
      ∀ s, required s [x,y] ⊆ probes s p) ↔ Separates see := by
  constructor
  · intro h
    by_contra no
    have same : ∀ a b, see (some a) = see (some b) := by
      intro a b
      by_contra differs
      exact no ⟨a,b,differs⟩
    obtain ⟨a⟩ := ‹Nonempty A›
    have reads := h _ (reversed same x y) (fun _ => [a])
    have must := reads (a := x) (by simp [required])
    rw [footprint (by simp)] at must
    simp [required, different] at must
  · exact fun sep p ok _ => mandatory sep p ok

end Mettapedia.Machines.PreparedQuery.FirstObservation
