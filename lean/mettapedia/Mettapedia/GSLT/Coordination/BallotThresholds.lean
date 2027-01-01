module

public import Mettapedia.GSLT.Coordination.BallotCopies

/-!
# When individually safe delivery edits interact

Retries need not affect every sender or every decision in the same way.
In particular, one route may retry and the other may be exactly-once.
We allow different caps on the two colours. Both observers use the same
threshold. There is no assumption of fair delivery or termination.
-/

@[expose] public section

namespace Mettapedia.GSLT.Coordination.BallotDelivery

variable {V : Type*} [DecidableEq V]

/-- At most `cap b` copies for each sender's vote for colour `b`. -/
def Delivery (cap : Bool → ℕ) (s : Mail V) : Prop :=
  ∀ (b : Bool) (v : V), (messages s b).count v ≤ cap b

inductive Measure where
  | signers
  | copies

def score (m : Measure) (s : Mail V) (b : Bool) : ℕ :=
  match m with
  | .signers => (voters s b).card
  | .copies => (messages s b).length

def required (m : Measure) (r k : ℕ) : ℕ :=
  match m with
  | .signers => r
  | .copies => needed r k

theorem sufficient_senders {s : Mail V} {cap : Bool → ℕ} {r : ℕ}
    (m : Measure) (b : Bool) (positive : 0 < r) (active : 0 < cap b)
    (bound : Delivery cap s) (h : r ≤ score m s b) :
    required m r (cap b) ≤ (voters s b).card := by
  cases m with
  | signers => exact h
  | copies =>
    apply (needed_le positive active).mpr
    exact h.trans (messages_bound b (bound b))

/-- Pack the votes of each colour up to its own cap. -/
noncomputable def flood (cap : Bool → ℕ) (J K : Finset V) : Mail V :=
  repeatBatch (cap true) (exhibit J ∅) ++ repeatBatch (cap false) (exhibit ∅ K)

omit [DecidableEq V] in
theorem messages_flood (cap : Bool → ℕ) (J K : Finset V) (b : Bool) :
    messages (flood cap J K) b =
      (List.replicate (cap b) (if b then J else K).toList).flatten := by
  have add (l r : Mail V) : messages (l ++ r) b = messages l b ++ messages r b := by
    simp [messages]
  rw [flood, add, messages_repeat, messages_repeat, exhibit_messages, exhibit_messages]
  cases b <;> simp

theorem flood_admitted (cap : Bool → ℕ) (J K : Finset V) :
    Delivery cap (flood cap J K) := by
  intro b v
  have := batch_bounded J K (cap b) b v
  rwa [messages_flood, ← exhibit_messages J K b, ← messages_repeat]

theorem flood_voters {cap : Bool → ℕ} (active : ∀ b, 0 < cap b) (J K : Finset V) (b : Bool) :
    voters (flood cap J K) b = if b then J else K := by
  have eq : messages (flood cap J K) b = messages (repeatBatch (cap b) (exhibit J K)) b := by
    rw [messages_flood, messages_repeat, exhibit_messages]
  change (messages _ _).toFinset = _
  rw [eq]
  change voters _ _ = _
  rw [voters_repeat _ _ (active b)]
  cases b <;> simp

theorem flood_score {cap : Bool → ℕ} {r : ℕ} (m : Measure) (positive : 0 < r)
    (active : ∀ b, 0 < cap b) (J K : Finset V) (b : Bool)
    (h : required m r (cap b) ≤ (if b then J else K).card) :
    r ≤ score m (flood cap J K) b := by
  cases m with
  | signers => simpa [score, required, flood_voters active] using h
  | copies =>
    rw [score, messages_flood, ← exhibit_messages J K b, ← messages_repeat,
      volume_repeat, exhibit_messages, Finset.length_toList]
    exact (needed_le positive (active b)).mp h

variable [Fintype V]

/-- Place as many voters as possible outside the first group. -/
theorem groups {a b f : ℕ} (left : a ≤ Fintype.card V) (right : b ≤ Fintype.card V)
    (overlap : a + b ≤ Fintype.card V + f) :
    ∃ J K : Finset V, J.card = a ∧ K.card = b ∧ (J ∩ K).card ≤ f := by
  have size := @Finset.card_univ V _
  obtain ⟨J,_,hJ⟩ := Finset.exists_subset_card_eq (show a ≤ (Finset.univ : Finset V).card by omega)
  let free := Finset.univ \ J
  have room : free.card = Fintype.card V - a := by
    rw [show free = Finset.univ \ J from rfl, Finset.card_sdiff_of_subset (Finset.subset_univ J),
      size,hJ]
  obtain ⟨P,hP,p⟩ := Finset.exists_subset_card_eq (min_le_right b free.card)
  obtain ⟨K,hK,_,k⟩ := Finset.exists_subsuperset_card_eq
    (Finset.subset_univ P) (show P.card ≤ b by omega) (by omega)
  have incl : J ∩ K ⊆ K \ P := by
    intro v h
    obtain ⟨j,t⟩ := Finset.mem_inter.mp h
    exact Finset.mem_sdiff.mpr ⟨t, fun u => (Finset.mem_sdiff.mp (hP u)).2 j⟩
  have less := Finset.card_le_card incl
  rw [Finset.card_sdiff_of_subset hK] at less
  exact ⟨J,K,hJ,k,by omega⟩

def Conflict (V : Type*) [DecidableEq V] (f : ℕ) (cap : Bool → ℕ)
    (m : Measure) (r : ℕ) : Prop :=
  ∃ (bad : Finset V) (s : Mail V), bad.card ≤ f ∧ Receivable bad s ∧ Delivery cap s ∧
    r ≤ score m s true ∧ r ≤ score m s false

theorem conflict_iff {cap : Bool → ℕ} {r f : ℕ} {m : Measure}
    (positive : 0 < r) (active : ∀ b, 0 < cap b) :
    Conflict V f cap m r ↔
      required m r (cap true) ≤ Fintype.card V ∧ required m r (cap false) ≤ Fintype.card V ∧
      required m r (cap true) + required m r (cap false) ≤ Fintype.card V + f := by
  constructor
  · rintro ⟨bad,s,bound,admit,limit,a,b⟩
    have x := sufficient_senders m true positive (active _) limit a
    have y := sufficient_senders m false positive (active _) limit b
    have inter := (Finset.card_le_card (receivable_iff.mp admit)).trans bound
    have sum := Finset.card_union_add_card_inter (voters s true) (voters s false)
    have pop := Finset.card_le_univ (voters s true ∪ voters s false)
    exact ⟨x.trans (Finset.card_le_univ _),y.trans (Finset.card_le_univ _),by omega⟩
  · rintro ⟨a,b,c⟩
    obtain ⟨J,K,left,right,common⟩ := groups a b c
    refine ⟨J ∩ K, flood cap J K, common, ?_, flood_admitted _ _ _, ?_, ?_⟩
    · simp [receivable_iff, flood_voters active]
    · apply flood_score _ positive active
      simp [left]
    · apply flood_score _ positive active
      simp [right]

end Mettapedia.GSLT.Coordination.BallotDelivery
