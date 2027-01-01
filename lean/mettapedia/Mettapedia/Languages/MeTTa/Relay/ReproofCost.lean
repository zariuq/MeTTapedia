module

public import Mettapedia.Languages.MeTTa.Relay.SelectiveReproof

/-!
# The cost of rebuilding a group of proofs

Record the checker calls in order, including failed attempts. Stop on
the first pass without progress. A retained declaration may make a
later attempt succeed sooner. It can also change the work inside an
unsuccessful call. The number of calls and their read costs are
therefore separate observations.
-/

@[expose] public section
set_option autoImplicit false

namespace Mettapedia.Languages.MeTTa.Relay.Reproof

open Mettapedia.Machines.ReadOnlyQuery

variable {N D : Type} [DecidableEq N]
variable {q : Check N D} {xs ys : List N} {base s t : Table N D}

omit [DecidableEq N] in
theorem Grows.compare (h : Grows xs s t) (back : Grows xs t s) : s = t := by
  funext n
  cases hs : s n with
  | some d => exact (h.keeps n d hs).symm
  | none =>
    cases ht : t n with
    | none => rfl
    | some d => rw [back.keeps n d ht] at hs; contradiction

/-- An attempt successful in the smaller table either has already
been installed in the larger table or succeeds on the same visit. -/
theorem Grows.pass (h : Grows xs s t) (ok : Positive q xs)
    (ready : Reached q xs base t) (scope : ys ⊆ xs) :
    Grows xs (ys.foldl (attempt q) s) (ys.foldl (attempt q) t) := by
  induction ys generalizing s t with
  | nil => exact h
  | cons n rest ih =>
    obtain ⟨here,sub⟩ := List.cons_subset.mp scope
    obtain ⟨next,more⟩ := ready.attempted here
    apply ih _ next sub
    have grow := h.trans more
    unfold attempt at *
    cases fresh : s n with
    | some => exact grow
    | none =>
      cases check : result q s n with
      | none => exact grow
      | some d =>
        constructor
        · intro a v e
          by_cases eq : a = n
          · subst a
            have same : d = v := by simpa [put] using e
            subst v
            exact ready.hit ok (ys := [n]) (by simpa) (by simp) (ok.stable h here check)
          · exact grow.keeps a v (by simpa [put,eq] using e)
        · intro a out
          exact (grow.fixed _ out).trans ((grows_put here fresh d).fixed a out).symm

def pending (xs : List N) (s : Table N D) := xs.filter fun n => (s n).isNone

omit [DecidableEq N] in
theorem Grows.pending_sub (h : Grows xs s t) (ys : List N) :
    (pending ys t).Sublist (pending ys s) := by
  induction ys with
  | nil => exact .slnil
  | cons n rest ih =>
    cases a : s n with
    | some d => simpa [pending,a,h.keeps n d a] using ih
    | none =>
      cases b : t n with
      | some => simpa [pending,a,b] using ih.cons n
      | none => simpa [pending,a,b] using ih.cons_cons n

theorem Grows.stopped (h : Grows xs s t)
    (size : (pending xs t).length = (pending xs s).length) : t = s := by
  have same := (h.pending_sub xs).eq_of_length size
  funext n
  by_cases here : n ∈ xs
  · cases a : s n with
    | some d => exact h.keeps n d a
    | none =>
      have mem : n ∈ pending xs t := by rw [same]; simp [pending,here,a]
      simpa [pending,here] using mem
  · exact h.fixed n here

/-- Once a reachable table stops, no other construction can
supply any additional declaration, even if the group is incomplete. -/
theorem Reached.stationary (ready : Reached q xs base s) (ok : Positive q xs)
    (stop : (pending xs (xs.foldl (attempt q) s)).length = (pending xs s).length)
    (other : Reached q xs base t) : Grows xs t s := by
  have fixed := (ready.sweep (List.Subset.refl xs)).2.stopped stop
  obtain ⟨k,⟨build⟩⟩ := other
  have stuck (j : Nat) : Reproof.resume q xs s j = s := by
    induction j with
    | zero => rfl
    | succ i ih => rw [Reproof.resume,ih,fixed]
  simpa only [stuck] using build.covered_from ok ready

namespace Visits

/-- Log one event per invocation, tagged with the reads it made. -/
def pass (q : Check N D) (s : Table N D) : List N → List (N × Nat)
  | [] => []
  | n :: ns =>
    let later := pass q (attempt q s n) ns
    if (s n).isNone then (n,(run s (q n)).reads.length) :: later else later

theorem names (q : Check N D) (s : Table N D) (distinct : xs.Nodup) :
    (pass q s xs).map Prod.fst = pending xs s := by
  induction xs generalizing s with
  | nil => rfl
  | cons n ns ih =>
    obtain ⟨fresh,rest⟩ := List.nodup_cons.mp distinct
    have tail : pending ns (attempt q s n) = pending ns s := by
      apply List.filter_congr
      intro a mem
      have ne : a ≠ n := fun e => fresh (e ▸ mem)
      cases hs : s n <;> cases res : result q s n <;> simp [attempt,hs,res,put,ne]
    rw [pass]
    split <;> rename_i h <;> simp only [List.map_cons,ih _ rest,tail] <;>
      simp [pending,h]

def log (q : Check N D) (xs : List N) (s : Table N D) : Nat → List (N × Nat)
  | 0 => []
  | k+1 =>
    let next := xs.foldl (attempt q) s
    pass q s xs ++
      if (pending xs next).length = (pending xs s).length then [] else log q xs next k

def calls (q : Check N D) (xs : List N) (s : Table N D) (k : Nat) :=
  (log q xs s k).map Prod.fst

theorem step (q : Check N D) (s : Table N D) (distinct : xs.Nodup) (k : Nat) :
    calls q xs s (k+1) =
      let next := xs.foldl (attempt q) s
      pending xs s ++
        if (pending xs next).length = (pending xs s).length then [] else calls q xs next k := by
  simp only [calls, log, List.map_append, names q s distinct]
  split <;> rfl

/-- Holding the order of the names fixed, every resumed attempt is
also made by the unassisted run, in order. The first pass of the
unassisted run includes even the names already saved. -/
theorem remaining {s t : Table N D} (ok : Positive q xs) (distinct : xs.Nodup)
    (first : Reached q xs base s) (second : Reached q xs base t)
    (h : Grows xs s t) (k : Nat) :
    ∃ a b, calls q xs t (k+1) = pending xs t ++ a ∧
      calls q xs s (k+1) = pending xs s ++ b ∧ a.Sublist b := by
  by_cases stop : (pending xs (xs.foldl (attempt q) s)).length = (pending xs s).length
  · have eq := h.compare (first.stationary ok stop second)
    subst t
    exact ⟨[],[], by simp [step q s distinct, stop], by simp [step q s distinct, stop], .slnil⟩
  rw [step q t distinct,step q s distinct]
  simp only [ite_eq_right stop]
  by_cases done : (pending xs (xs.foldl (attempt q) t)).length = (pending xs t).length
  · exact ⟨[],_, by simp [done], rfl, List.nil_sublist _⟩
  rw [ite_eq_right done]
  refine ⟨_,_,rfl,rfl,?_⟩
  cases k with
  | zero => exact .slnil
  | succ k =>
    have all := List.Subset.refl xs
    have grows := h.pass ok second all
    obtain ⟨a,b,ea,eb,sub⟩ := remaining ok distinct (first.sweep all).1
      (second.sweep all).1 grows k
    rw [ea,eb]
    exact (grows.pending_sub xs).append sub
termination_by k

def saved (xs : List N) (s : Table N D) := xs.filter fun n => (s n).isSome

omit [DecidableEq N] in
theorem sizes (xs : List N) (s : Table N D) :
    (pending xs s).length + (saved xs s).length = xs.length := by
  induction xs with
  | nil => rfl
  | cons n xs ih =>
    cases e : s n <;> simp [pending,saved,e] at * <;> omega

/-- In the same number of passes we get the same final table. Even
when some entries cannot be checked, each saved name avoids at least
one call. Inspection, confirmation and the cost per call are separate. -/
theorem saving (ok : Positive q xs) (distinct : xs.Nodup)
    (start : Reached q xs base s) :
    let quick := calls q xs s xs.length
    let full := calls q xs (erase base xs) xs.length
    resume q xs s xs.length = rounds q xs base xs.length ∧
    quick.Sublist full ∧ quick.length + (saved xs s).length ≤ full.length := by
  refine ⟨start.restart ok,?_⟩
  obtain ⟨m,⟨built⟩⟩ := start
  have first : Reached q xs base (erase base xs) := ⟨0,⟨.start⟩⟩
  have h := built.grows
  have cold : pending xs (erase base xs) = xs := by
    apply List.filter_eq_self.mpr
    intro n here
    simp [erase,here]
  have split := sizes xs s
  cases size : xs.length with
  | zero =>
    have empty := List.length_eq_zero_iff.mp size
    subst xs
    exact ⟨.slnil, Nat.le_refl 0⟩
  | succ k =>
    obtain ⟨a,b,ea,eb,sub⟩ := remaining ok distinct first ⟨m,⟨built⟩⟩ h k
    rw [ea,eb]
    refine ⟨(h.pending_sub xs).append sub,?_⟩
    rw [cold,List.length_append,List.length_append]
    have := sub.length_le
    omega

namespace Controls

/-- The first proof needs both later declarations. Once the second
prerequisite is present it consults two external facts before asking
for the first. An early failure saves those two lookups. -/
def review : Check Nat Nat
  | 0 => .read 2 fun r =>
    if r.isSome then .read 8 fun _ => .read 9 fun _ => .read 1 Program.pure
    else .pure none
  | n => .pure (some n)

theorem positive : Positive review [0,1,2] := by
  intro s n d here ok r mem inside
  simp at here
  rcases here with rfl | rfl | rfl
  · cases e : s 2 <;> cases f : s 1 <;> simp [result,review,run,e,f] at ok mem
    rcases mem with rfl | rfl | rfl | rfl <;> simp_all
  · simp [review,run] at mem
  · simp [review,run] at mem

def empty : Table Nat Nat := fun _ => none
def seed := put (erase empty [0,1,2]) 2 2

theorem ready : Reached review [0,1,2] empty seed :=
  ⟨1,⟨.add .start 2 2 (by decide) (by decide) (by decide)⟩⟩

/-- Fewer calls can mean more reads. The final successful calls are
the same. One failed attempt now reads four entries instead of one. -/
theorem more_reads :
    log review [0,1,2] (erase empty [0,1,2]) 3 = [(0,1),(1,0),(2,0),(0,4)] ∧
    log review [0,1,2] seed 3 = [(0,4),(1,0),(0,4)] ∧
    resume review [0,1,2] seed 3 = rounds review [0,1,2] empty 3 :=
  ⟨by decide,by decide,ready.restart positive⟩

end Controls

end Visits

end Mettapedia.Languages.MeTTa.Relay.Reproof
