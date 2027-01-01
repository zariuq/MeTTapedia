module

public import Mettapedia.Languages.MeTTa.Relay.PartialInterpretation
public import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# One piece of work on an unfinished interpretation tree

A serial visit replaces one pending leaf by a checked determination
or a fresh split. Any policy for choosing the leaf is permitted. A
well-founded measure counts the remaining questions and one final
decision separately at each possible completion. A single split can
increase the number of open leaves, even while this measure decreases.
-/

@[expose] public section
set_option autoImplicit false

namespace Mettapedia.Languages.MeTTa.Relay.PartialInterpretation.Study

open AllResults

variable {Q : Type} {R : Q → Type} [DecidableEq Q] {P : World R → Type}
  {w : Known R} {s t : Study P w}

section Depth
variable [Fintype Q]

def unfixed (w : Known R) : Finset Q :=
  Finset.univ.filter fun q => (w q).isNone

def remaining : {w : Known R} → Study P w → World R → ℕ
  | w, .pending, _ => (unfixed w).card + 1
  | _, .accept _, _ | _, .exclude _, _ => 0
  | _, .split q _ k, u => (k (u q)).remaining u

omit [DecidableEq Q] in
theorem unfixed_read (q : Q) : q ∈ unfixed w ↔ w q = none := by simp [unfixed]

theorem decreases {q : Q} (free : w q = none) (v : R q) :
    (unfixed (learn w q v)).card < (unfixed w).card := by
  apply Finset.card_lt_card
  constructor
  · intro j hj
    by_cases same : j = q
    · subst j
      simp [unfixed, learn] at hj
    · simpa [unfixed, learn, Function.update_of_ne same] using hj
  · intro sub
    have := sub ((unfixed_read q).mpr free)
    simp [unfixed,learn] at this

theorem pending_iff (t : Study P w) (u : World R) :
    0 < t.remaining u ↔ t.observe u = .waiting := by
  induction t with
  | split q _ _ ih => exact ih (u q)
  | _ => simp [remaining, observe]

theorem bound (t : Study P w) (u : World R) :
    t.remaining u ≤ (unfixed w).card + 1 := by
  induction t with
  | split q free _ ih =>
    exact (ih (u q)).trans (Nat.add_le_add_right (decreases free _).le _)
  | _ => simp [remaining]

theorem strict (proper : t ≠ .pending) (u : World R) :
    t.remaining u < (unfixed w).card + 1 := by
  cases t with
  | pending => contradiction
  | split q free k =>
    exact lt_of_le_of_lt ((k (u q)).bound u) (Nat.add_lt_add_right (decreases free _) _)
  | _ => simp [remaining]
end Depth

variable [∀ q, DecidableEq (R q)]

inductive Visit : {w : Known R} → Study P w → Study P w → Prop where
  | inspect {w : Known R} {next : Study P w} :
      next ≠ .pending → Visit .pending next
  | descend {w : Known R} {q : Q} {free : w q = none}
      {k : (r : R q) → Study P (learn w q r)} {r : R q} {next : Study P (learn w q r)} :
      Visit (k r) next → Visit (.split q free k) (.split q free (Function.update k r next))

theorem Visit.keeps (visit : Visit s t) (u : World R) (settled : s.observe u ≠ .waiting) :
    t.observe u = s.observe u := by
  induction visit with
  | inspect => exact (settled rfl).elim
  | @descend _ q free k r next _ ih =>
    by_cases eq : u q = r
    · subst r
      rw [observe,Function.update_self]
      exact ih settled
    · rw [observe,Function.update_of_ne eq,observe]

theorem Visit.was_open (visit : Visit s t) [∀ q, Nonempty (R q)] :
    ∃ u, Extends w u ∧ s.observe u = .waiting := by
  induction visit with
  | @inspect w next _ =>
    let u : World R := fun i => (w i).getD (Classical.choice inferInstance)
    exact ⟨u,fun i v h => by simp [u,h],rfl⟩
  | @descend w q free k r next _ ih =>
    obtain ⟨u,fixed,wait⟩ := ih
    obtain ⟨eq,ok⟩ := (fresh free r u).mp fixed
    exact ⟨u,ok,by rw [observe,eq]; exact wait⟩

theorem can_visit (available : ∀ v, ∃ job : Study P v, job ≠ .pending)
    (openAt : ∃ u, Extends w u ∧ s.observe u = .waiting) : ∃ t, Visit s t := by
  obtain ⟨u,ok,wait⟩ := openAt
  induction s with
  | pending =>
    obtain ⟨job,proper⟩ := available _
    exact ⟨job,.inspect proper⟩
  | split q free k ih =>
    obtain ⟨next,h⟩ := ih (u q) ((fresh free _ _).mpr ⟨rfl,ok⟩) wait
    exact ⟨_,.descend h⟩
  | _ => contradiction

variable [Fintype Q]

theorem Visit.monotone (visit : Visit s t) (u : World R) :
    t.remaining u ≤ s.remaining u := by
  induction visit with
  | inspect => exact bound _ _
  | @descend _ q free k r next _ ih =>
    by_cases eq : u q = r
    · subst r; rw [remaining, Function.update_self]; exact ih
    · rw [remaining, Function.update_of_ne eq, remaining]

theorem Visit.some_decrease (visit : Visit s t) [∀ q, Nonempty (R q)] :
    ∃ u, Extends w u ∧ t.remaining u < s.remaining u := by
  induction visit with
  | @inspect w next proper =>
    let u : World R := fun i => (w i).getD (Classical.choice inferInstance)
    exact ⟨u,fun i v h => by simp [u,h],strict proper _⟩
  | @descend w q free k r next _ ih =>
    obtain ⟨u,fixed,less⟩ := ih
    obtain ⟨eq,ok⟩ := (fresh free r u).mp fixed
    refine ⟨u,ok,?_⟩
    rw [remaining,remaining,eq,Function.update_self]
    exact less


variable [∀ q, Fintype (R q)]

/-- A proof measure. The worker itself need not enumerate extensions. -/
noncomputable def debt (t : Study P w) : ℕ := by
  classical
  exact ∑ u : Region w, t.remaining u.val

omit [∀ q, DecidableEq (R q)] in
theorem debt_bound (t : Study P w) :
    t.debt ≤ Nat.card (Region w) * ((unfixed w).card + 1) := by
  classical
  unfold debt
  calc
    _ ≤ ∑ _u : Region w, ((unfixed w).card + 1) :=
      Finset.sum_le_sum fun u _ => t.bound u.val
    _ = _ := by
      rw [Finset.sum_const,Finset.card_univ,Nat.card_eq_fintype_card]
      rfl

omit [∀ q, DecidableEq (R q)] in
theorem zero_iff (t : Study P w) : t.debt = 0 ↔ t.Finished := by
  classical
  unfold debt
  rw [Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => Nat.zero_le _)]
  constructor
  · intro nil u ok wait
    exact (Nat.ne_of_gt ((t.pending_iff u).mpr wait)) (nil ⟨u,ok⟩ (Finset.mem_univ _))
  · intro closed u _
    exact Nat.eq_zero_of_not_pos fun h => closed u.val u.property ((t.pending_iff u.val).mp h)

variable [∀ q, Nonempty (R q)]

theorem Visit.spends (visit : Visit s t) : t.debt < s.debt := by
  classical
  unfold debt
  apply Finset.sum_lt_sum (fun u _ => visit.monotone u.val)
  obtain ⟨u,ok,h⟩ := visit.some_decrease
  exact ⟨⟨u,ok⟩,Finset.mem_univ _,h⟩

inductive Visits : Study P w → ℕ → Study P w → Prop where
  | stop (s : Study P w) : Visits s 0 s
  | step {s u t : Study P w} {n : ℕ} : Visit s u → Visits u n t → Visits s (n+1) t

variable {i j : ℕ} {u : Study P w}

omit [Fintype Q] [∀ q, Fintype (R q)] [∀ q, Nonempty (R q)] in
theorem Visits.join (start : Visits s i u) (rest : Visits u j t) : Visits s (i+j) t := by
  induction start with
  | stop => simpa using rest
  | step first _ ih =>
    rw [Nat.succ_add]
    exact .step first (ih rest)

theorem Visits.bounded (run : Visits s i t) : i + t.debt ≤ s.debt := by
  induction run with
  | stop => simp
  | step first _ ih =>
    have h := first.spends
    omega

omit [Fintype Q] [∀ q, Fintype (R q)] [∀ q, Nonempty (R q)] in
theorem Visits.preserves (run : Visits s i t) (v : World R) (settled : s.observe v ≠ .waiting) :
    t.observe v = s.observe v := by
  induction run with
  | stop => rfl
  | step first _ ih =>
    have same := first.keeps v settled
    exact (ih (same ▸ settled)).trans same

/-- Until a tree is finished, a selected pending occurrence can always
be advanced. This proof allows any order among the siblings. -/
theorem finishable (available : ∀ v, ∃ job : Study P v, job ≠ .pending) (s : Study P w) :
    ∃ i t, Visits s i t ∧ t.Finished ∧ i ≤ s.debt := by
  classical
  suffices go : ∀ k, ∀ t : Study P w, t.debt ≤ k →
      ∃ i u, Visits t i u ∧ u.Finished ∧ i ≤ t.debt from go _ s (le_refl _)
  intro k
  induction k with
  | zero =>
    intro t h
    exact ⟨0,t,.stop _,t.zero_iff.mp (by omega),Nat.zero_le _⟩
  | succ k ih =>
    intro t h
    by_cases closed : t.Finished
    · exact ⟨0,t,.stop _,closed,Nat.zero_le _⟩
    unfold Finished at closed
    push Not at closed
    obtain ⟨u,first⟩ := can_visit available closed
    have progress := first.spends
    obtain ⟨n,v,later,done,limit⟩ := ih u (by omega)
    exact ⟨n+1,v,.step first later,done,by omega⟩

end Mettapedia.Languages.MeTTa.Relay.PartialInterpretation.Study
