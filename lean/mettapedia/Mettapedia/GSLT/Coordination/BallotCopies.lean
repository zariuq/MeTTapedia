module

public import Mettapedia.GSLT.Coordination.BallotDelivery
public import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# How many senders can a threshold of messages certify?

With at most `k` deliveries of each vote, counting `r` messages will only
force `⌈r/k⌉` distinct voters. This lower bound is attained simultaneously
at both observers, even when every honest voter signs at most one colour.
-/

@[expose] public section

namespace Mettapedia.GSLT.Coordination.BallotDelivery

variable {V : Type*} [DecidableEq V]

def Bounded (k : ℕ) (s : Mail V) : Prop :=
  ∀ (b : Bool) (v : V), (messages s b).count v ≤ k

/-- Least number of voters that can supply `r` copies when `r, k > 0`. -/
def needed (r k : ℕ) := (r - 1) / k + 1

theorem needed_le {r k n : ℕ} (hr : 0 < r) (hk : 0 < k) :
    needed r k ≤ n ↔ r ≤ n * k := by
  unfold needed
  rw [← Nat.lt_iff_add_one_le, Nat.div_lt_iff_lt_mul hk]
  omega

theorem messages_bound {s : Mail V} {k : ℕ} (b : Bool)
    (cap : ∀ v, (messages s b).count v ≤ k) :
    (messages s b).length ≤ (voters s b).card * k := by
  let m : Multiset V := messages s b
  have count := Finset.sum_le_card_nsmul m.toFinset (fun v => m.count v) k
    (fun v _ => by simpa [m] using cap v)
  rw [Multiset.toFinset_sum_count_eq, Nat.nsmul_eq_mul] at count
  exact count

theorem volume_to_quorum {s : Mail V} {r k : ℕ} {b : Bool}
    (hr : 0 < r) (hk : 0 < k) (cap : Bounded k s)
    (received : r ≤ (messages s b).length) : Accepted (needed r k) s b :=
  accepted_iff.mpr ((needed_le hr hk).mpr (received.trans (messages_bound b (cap b))))

/-- Repeat each batch using the original sender identities. -/
def repeatBatch (k : ℕ) (s : Mail V) := (List.replicate k s).flatten

omit [DecidableEq V] in
theorem messages_repeat (s : Mail V) (b : Bool) (k : ℕ) :
    messages (repeatBatch k s) b = (List.replicate k (messages s b)).flatten := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp [messages, repeatBatch, List.replicate_succ] at ih ⊢

omit [DecidableEq V] in
theorem volume_repeat (s : Mail V) (b : Bool) (k : ℕ) :
    (messages (repeatBatch k s) b).length = (messages s b).length * k := by
  rw [messages_repeat]
  induction k with
  | zero => simp
  | succ k ih => simp [List.replicate_succ, ih, Nat.mul_succ, Nat.add_comm]

theorem count_repeat (s : Mail V) (b : Bool) (k : ℕ) (v : V) :
    (messages (repeatBatch k s) b).count v = (messages s b).count v * k := by
  rw [messages_repeat]
  induction k with
  | zero => simp
  | succ k ih => simp [List.replicate_succ, ih, Nat.mul_succ, Nat.add_comm]

theorem voters_repeat (s : Mail V) (b : Bool) {k : ℕ} (hk : 0 < k) :
    voters (repeatBatch k s) b = voters s b := by
  ext v
  simp only [voters, List.mem_toFinset, ← List.count_pos_iff, count_repeat,
    Nat.mul_pos_iff_of_pos_right hk]

omit [DecidableEq V] in
theorem exhibit_messages (J K : Finset V) (b : Bool) :
    messages (exhibit J K) b = (if b then J else K).toList := by
  cases b <;> simp [messages, exhibit, List.filter_map, Function.comp_def]

theorem batch_bounded (J K : Finset V) (k : ℕ) :
    Bounded k (repeatBatch k (exhibit J K)) := by
  intro b v
  rw [count_repeat, exhibit_messages, List.nodup_iff_count_eq_ite.mp (Finset.nodup_toList _) v]
  split_ifs <;> simp_all

variable [Fintype V]

/-- Classify the bad observer, including the case in which a threshold
can never be met. No injectivity of receipt occurrences is assumed. -/
theorem counted_split_iff {r k f : ℕ} (hr : 0 < r) (hk : 0 < k) :
    (∃ (bad : Finset V) (s : Mail V), bad.card ≤ f ∧ Receivable bad s ∧ Bounded k s ∧
       r ≤ (messages s true).length ∧ r ≤ (messages s false).length) ↔
      needed r k ≤ Fintype.card V ∧ 2 * needed r k ≤ Fintype.card V + f := by
  constructor
  · rintro ⟨bad,s,bound,h,cap,a,b⟩
    have qa := volume_to_quorum hr hk cap a
    have qb := volume_to_quorum hr hk cap b
    have enough := (accepted_iff.mp qa).trans (Finset.card_le_univ _)
    exact ⟨enough, ((split_iff (limit := s.length) enough).mp
      ⟨bad,s,bound,h,qa,qb,le_rfl⟩).1⟩
  · rintro ⟨enough,split⟩
    obtain ⟨bad,s,bound,h,a,b,_⟩ := (split_iff (f := f) (limit := 2 * needed r k)
      enough).mpr ⟨split,le_rfl⟩
    let J := voters s true
    let K := voters s false
    refine ⟨bad, repeatBatch k (exhibit J K), bound, ?_, batch_bounded J K k, ?_, ?_⟩
    · simpa only [receivable_iff, voters_repeat _ _ hk, exhibit_true, exhibit_false, J, K] using h
    · rw [volume_repeat, exhibit_messages, ite_eq_left rfl, Finset.length_toList]
      exact (needed_le hr hk).mp (accepted_iff.mp a)
    · rw [volume_repeat, exhibit_messages, ite_eq_right (by decide), Finset.length_toList]
      exact (needed_le hr hk).mp (accepted_iff.mp b)

end Mettapedia.GSLT.Coordination.BallotDelivery
