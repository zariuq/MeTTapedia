module

public import Mettapedia.Machines.BarrierBatch

/-!
# Guided reservations in a frozen batch

A worker reserves an initial piece of the unassigned sequence. It asks
for half an equal share of the remaining jobs, rounded down, with a
minimum of one. A reported failure can shorten the available prefix
before another reservation succeeds. Competing reservations correspond
to their order of acquisition, independently of their completion order.

A worker can stop partway through its piece when an earlier occurrence
has failed. Retaining just the positions through any reported failure
is enough to recover the first failure and all its preceding answers.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Machines.GuidedClaims

open BarrierBatch
open SpeculativePublication (Issue)

def width (workers remaining : Nat) := max 1 (remaining / workers / 2)

/-- The upper end is representable whenever the observed exclusive
limit is. In particular there is no need to round the limit up. -/
theorem fits (p : Nat) {i limit : Nat} (work : i < limit) :
    i < i + width p (limit - i) ∧ i + width p (limit - i) ≤ limit := by
  have := Nat.div_le_self (limit - i) p
  unfold width
  omega

/-- While each worker could take at least two jobs, one reservation
per worker of the current width would consume at most half the work. -/
theorem leaves_half {p n : Nat} (enough : p * 2 ≤ n) : p * width p n * 2 ≤ n := by
  unfold width
  rw [Nat.div_div_eq_div_mul,Nat.mul_right_comm]
  rcases Nat.le_total 1 (n / (p * 2)) with large | small
  · rw [max_eq_right large]
    exact Nat.mul_div_le n _
  · rw [max_eq_left small,Nat.mul_one]
    exact enough

theorem tail (p n : Nat) (few : n < p * 2) : width p n = 1 := by
  simp [width,Nat.div_div_eq_div_mul,Nat.div_eq_of_lt few]

variable {α : Type*}

/-- The limit seen by a successful reservation can be any nonempty
prefix of what remains. An unsuccessful attempt takes no positions. -/
inductive Reserved (p : Nat) : List α → List (List α) → List α → Prop
  | stop (jobs : List α) : Reserved p jobs [] jobs
  | next {jobs pending : List α} {parts : List (List α)} {limit : Nat}
      (work : 0 < limit) (bounded : limit ≤ jobs.length)
      (rest : Reserved p (jobs.drop (width p limit)) parts pending) :
      Reserved p jobs (jobs.take (width p limit) :: parts) pending

variable {p : Nat} {xs rest : List α} {blocks : List (List α)}

theorem Reserved.partition (h : Reserved p xs blocks rest) :
    blocks.flatten ++ rest = xs := by
  induction h with
  | stop => rfl
  | next _ _ _ ih => rw [List.flatten_cons,List.append_assoc,ih,List.take_append_drop]

theorem Reserved.nonempty (h : Reserved p xs blocks rest) :
    ∀ b ∈ blocks, 0 < b.length := by
  induction h with
  | stop => simp
  | next positive bounded _ ih =>
    refine List.forall_mem_cons.mpr ⟨?_,ih⟩
    rw [List.length_take]
    unfold width
    omega

/-- With the full prefix available there is a complete reservation. -/
theorem complete (p : Nat) (xs : List α) : ∃ bs, Reserved p xs bs [] := by
  by_cases work : 0 < xs.length
  · have less : (xs.drop (width p xs.length)).length < xs.length := by
      rw [List.length_drop]
      unfold width
      omega
    obtain ⟨parts,rest⟩ := complete p (xs.drop (width p xs.length))
    exact ⟨_,.next work le_rfl rest⟩
  · have empty : xs = [] := List.length_eq_zero_iff.mp (by omega)
    subst xs
    exact ⟨[],.stop []⟩
termination_by xs.length
decreasing_by exact less

private theorem take_numbered (xs : List α) (n i : Nat) :
    (xs.zipIdx i).take n = (xs.take n).zipIdx i := by
  induction xs generalizing n i with
  | nil => simp
  | cons x xs ih => cases n <;> simp [List.zipIdx_cons,ih]

private theorem clip_numbered (xs : List α) (n i : Nat) :
    (xs.zipIdx i).filter (fun x => decide (x.2 < i + n)) = (xs.take n).zipIdx i := by
  induction n generalizing xs i with
  | zero =>
    simp only [Nat.add_zero,List.take_zero,List.zipIdx_nil]
    cases h : (xs.zipIdx i).filter (fun x => decide (x.2 < i)) with
    | nil => rfl
    | cons x more =>
      obtain ⟨here,small⟩ := List.mem_filter.mp (h.symm ▸ List.mem_cons_self (a := x) (l := more))
      exact absurd (of_decide_eq_true small) (Nat.not_lt_of_le (List.mem_zipIdx here).1)
  | succ n ih =>
    cases xs with
    | nil => simp
    | cons x more =>
      rw [List.zipIdx_cons,List.filter_cons,ite_eq_left (decide_eq_true (by simp))]
      simp only [List.take_succ_cons,List.zipIdx_cons,show i + n.succ = i + 1 + n by omega,ih]

variable {W V Q C O R : Type} {m : Session W V Q C O R}
  {jobs : List Q} {pending : List (Q × Nat)} {parts done : List (List (Q × Nat))}

theorem Reserved.numbered (claims : Reserved p jobs.zipIdx parts pending) :
    parts.flatten = (jobs.take parts.flatten.length).zipIdx := by
  rw [← take_numbered, ← claims.partition, List.take_left]

theorem Reserved.covered (claims : Reserved p jobs.zipIdx parts pending)
    {q : Q} {i : Nat} (found : (q,i) ∈ parts.flatten) : i < parts.flatten.length := by
  rw [claims.numbered] at found
  have hi := (List.mem_zipIdx found).2.1
  rw [List.length_take] at hi
  omega

/-- Only responses through the chosen cut are observable. The worker
order of completed pieces is arbitrary. -/
def prefixWave (claims : Reserved p jobs.zipIdx parts pending) (schedule : done.Perm parts)
    (n : Nat) (covered : n ≤ parts.flatten.length) : Wave Q where
  questions := jobs.take n
  parts := done.map (List.filter fun x => decide (x.2 < n))
  covers := by
    rw [← List.filter_flatten]
    apply (schedule.flatten.filter _).trans
    rw [claims.numbered]
    have clip := clip_numbered (jobs.take parts.flatten.length) n 0
    rw [Nat.zero_add,List.take_take,min_eq_left covered] at clip
    rw [clip]

/-- Every visible occurrence has its original answer, including two
equal questions completed by different workers. -/
theorem visible (laws : LocalLaws m) {worker start : W} (copy : m.view worker = m.view start)
    (claims : Reserved p jobs.zipIdx parts pending) (schedule : done.Perm parts)
    (n : Nat) (covered : n ≤ parts.flatten.length) :
    ordered m worker (prefixWave claims schedule n covered) =
      (jobs.take n).map (fun q => (m.ask start q).2) :=
  ordered_exact laws copy _

/-- A discovered failure can be later than a different one that is
still running. It is always safe to cut off everything after it. -/
private theorem serial_cut (laws : LocalLaws m) {worker start : W}
    (copy : m.view worker = m.view start) (i : Nat)
    (earlier later : List Q) (fault : Q) {reason : Issue R}
    (failed : (m.ask start fault).2 = .error reason) :
    serial m i worker ((earlier ++ [fault]).map Sum.inl) =
      serial m i worker ((earlier ++ fault :: later).map Sum.inl) := by
  induction earlier generalizing i worker with
  | nil =>
    have here := (laws.observable copy fault).trans failed
    cases h : m.ask worker fault
    rename_i w a
    rw [h] at here
    cases here
    simp [serial,h]
  | cons q earlier ih =>
    simp only [List.cons_append,List.map_cons,serial]
    cases h : m.ask worker q
    rename_i w a
    have same := (laws.stable worker q).trans copy
    rw [h] at same
    cases a with
    | error => rfl
    | ok output => exact congrArg (prepend output) (ih same (i+1))

/-- The coordinator can ignore later completed work and wait for every
claim through the reported occurrence. If an earlier question failed,
the result still reports that earlier failure in source order. -/
theorem first_error (laws : LocalLaws m) {worker start : W}
    (copy : m.view worker = m.view start) (i : Nat)
    (earlier later : List Q) (fault : Q) {reason : Issue R}
    (failed : (m.ask start fault).2 = .error reason)
    (claims : Reserved p (earlier ++ fault :: later).zipIdx parts pending)
    (schedule : done.Perm parts) (reported : (fault,earlier.length) ∈ parts.flatten) :
    parallel m i start worker [.reads (prefixWave claims schedule (earlier.length+1)
      (claims.covered reported))] =
      serial m i start ((earlier ++ fault :: later).map Sum.inl) := by
  rw [parallel_exact laws i copy rfl]
  simp only [stream,prefixWave,List.append_nil]
  have cut : (earlier ++ fault :: later).take (earlier.length + 1) = earlier ++ [fault] := by
    simpa [List.append_assoc] using (List.take_left (l₁ := earlier ++ [fault]) (l₂ := later))
  rw [cut]
  exact serial_cut laws rfl i earlier later fault failed

/-- A stale width added after a competing reservation can pass the
limit. Recompute from the current cursor before granting the interval. -/
theorem stale_width :
    63 + width 4 64 > 64 ∧ 63 + width 4 (64 - 63) = 64 := by decide

/-- Repeated questions have different positions. A shorter second
reservation may leave a suffix to a later worker. -/
theorem repeated :
    Reserved 2 [true,true,false,true].zipIdx [[(true,0)],[(true,1)]] [(false,2),(true,3)] := by
  refine .next (limit := 4) (by decide) (by decide) ?_
  refine .next (limit := 1) (by decide) (by decide) ?_
  exact .stop _

/-- Two jobs cannot both be assigned the same occurrence. -/
theorem repeated_index :
    ¬ Reserved 2 [true,true].zipIdx [[(true,0)],[(true,0)]] [] := by
  intro h
  have wrong := h.partition
  exact absurd wrong (by decide)

end Mettapedia.Machines.GuidedClaims

#print axioms Mettapedia.Machines.GuidedClaims.complete
#print axioms Mettapedia.Machines.GuidedClaims.first_error
