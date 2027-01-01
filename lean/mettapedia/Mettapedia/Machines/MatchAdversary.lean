module

public import Mettapedia.Machines.MatchReadThreshold
public import Mettapedia.Machines.ReadOnlyQueryRetiming

/-!
# Worst cases even when a short positive certificate exists

An adaptive search for any occurrence can be made to inspect every
key, on a positive input for which one probe would have sufficed.
The same separation holds for deciding that a match has several
occurrences. A repeated answer inside one bucket suffices for the
separation. No assumption is made about the reader's probe order.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Machines.PreparedQuery

open ReadOnlyQuery

variable {K A B : Type} [DecidableEq K] {keys : List K}

def uniqueAt (k : K) (xs : List A) : K → List A := fun j => if j = k then xs else []

theorem uniqueAt_answers (distinct : keys.Nodup) {k : K} (inside : k ∈ keys) (xs : List A) :
    keys.flatMap (uniqueAt k xs) = xs := by
  induction keys with
  | nil => contradiction
  | cons j ks ih =>
    obtain ⟨unused, tail⟩ := List.nodup_cons.mp distinct
    rcases List.mem_cons.mp inside with eq | later
    · subst j
      have empty : ks.flatMap (uniqueAt k xs) = [] := by
        apply List.flatMap_eq_nil_iff.mpr
        intro i mem
        have diff : i ≠ k := fun h => unused (h ▸ mem)
        exact ite_eq_right diff
      rw [List.flatMap_cons, empty, List.append_nil]
      exact ite_eq_left rfl
    · have diff : j ≠ k := fun h => unused (h.symm ▸ later)
      rw [List.flatMap_cons, ih tail later]
      simp [uniqueAt, diff]

/-- Change one key that has not been read in the first n-1 probes
on the empty input. Even a reader that revisits keys, or reads keys
outside its index, still has to find it. -/
theorem late_witness (distinct : keys.Nodup) (nonempty : keys ≠ [])
    (see : List A → B) (xs : List A) (changes : see xs ≠ see [])
    (p : Program K (List A) B) (ok : ∀ t, (run t p).answer = see (keys.flatMap t)) :
    ∃ k ∈ keys, keys.length ≤ (run (uniqueAt k xs) p).reads.length := by
  let blank : K → List A := fun _ => []
  have empty : keys.flatMap blank = [] := List.flatMap_eq_nil_iff.mpr fun _ _ => rfl
  have requiredAll : keys ⊆ probes blank p := by
    intro k hit
    apply must_read_changed (fun t => see (keys.flatMap t)) p ok blank k xs
    have same : Function.update blank k xs = uniqueAt k xs := by
      funext j
      by_cases hj : j = k <;> simp [Function.update, blank, uniqueAt, hj]
    rw [same, uniqueAt_answers distinct hit, empty]
    exact changes
  have cost := distinct.length_le_of_subset requiredAll
  simp only [probes, List.length_map] at cost
  let prior := (run blank p).reads.take (keys.length - 1)
  have length : prior.length = keys.length - 1 := by
    unfold prior
    rw [List.length_take, min_eq_left (by omega)]
  have missing : ∃ k ∈ keys, k ∉ prior.map Prod.fst := by
    by_contra! no
    have short := distinct.length_le_of_subset (show keys ⊆ prior.map Prod.fst from fun _ h => no _ h)
    rw [List.length_map, length] at short
    have := List.length_pos_of_ne_nil nonempty
    omega
  obtain ⟨k, hit, late⟩ := missing
  refine ⟨k, hit, ?_⟩
  have initial : prior <+: (run blank p).reads := List.take_prefix _ _
  have agree : Agrees (uniqueAt k xs) prior := by
    intro item h
    have diff : item.1 ≠ k := fun e => late (List.mem_map.mpr ⟨item, h, e⟩)
    rw [uniqueAt, ite_eq_right diff]
    exact run_agrees blank p item (initial.subset h)
  have before := agrees_prefix blank (uniqueAt k xs) p prior initial agree
  have n := before.length_le
  by_contra! short
  have eq := before.eq_of_length (by omega)
  have cover : Agrees blank (run (uniqueAt k xs) p).reads := by
    rw [← eq]
    exact fun item h => run_agrees blank p item (initial.subset h)
  have same := congrArg Observation.answer (run_eq_of_agrees _ _ p cover)
  rw [ok, ok, empty, uniqueAt_answers distinct hit] at same
  exact changes same.symm

theorem single_probe {k : K} (hit : k ∈ keys) (x : A) :
    2 ≤ (revealed (uniqueAt k [x, x]) [k] keys).length := by
  have sub : k ∈ keys.filter (· ∈ [k]) := by simp [hit]
  obtain ⟨left, right, eq⟩ := List.append_of_mem sub
  rw [revealed, eq, List.flatMap_append, List.flatMap_cons]
  simp [uniqueAt]
  omega

/-- No one search order attains the best certificate on every
input. Both examples are positive for the observation in question. -/
theorem presence_gap (distinct : keys.Nodup) (nonempty : keys ≠ []) (x : A)
    (p : Program K (List A) Bool) (ok : ∀ t, (run t p).answer = someHit (keys.flatMap t)) :
    ∃ k ∈ keys, keys.length ≤ (run (uniqueAt k [x,x]) p).reads.length ∧
      Attainable (uniqueAt k [x,x]) keys someHit [k] := by
  let : Nonempty A := ⟨x⟩
  obtain ⟨k, hit, bound⟩ := late_witness distinct nonempty someHit [x,x] (by intro h; cases h) p ok
  exact ⟨k, hit, bound, (presence_reads distinct).mpr
    (.inl (lt_of_lt_of_le (by decide : 0 < 2) (single_probe hit x)))⟩

theorem ambiguity_gap (distinct : keys.Nodup) (nonempty : keys ≠ []) (x : A)
    (p : Program K (List A) (Bucket A))
    (ok : ∀ t, (run t p).answer = summarize false (keys.flatMap t)) :
    ∃ k ∈ keys, keys.length ≤ (run (uniqueAt k [x,x]) p).reads.length ∧
      Attainable (uniqueAt k [x,x]) keys (summarize false) [k] := by
  let : Nonempty A := ⟨x⟩
  obtain ⟨k, hit, bound⟩ :=
    late_witness distinct nonempty (summarize false) [x,x] (by intro h; cases h) p ok
  exact ⟨k, hit, bound, (multiplicity_reads distinct).mpr (.inl (single_probe hit x))⟩

end Mettapedia.Machines.PreparedQuery
