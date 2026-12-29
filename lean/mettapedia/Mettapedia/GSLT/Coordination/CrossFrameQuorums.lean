module

public import Mettapedia.GSLT.Coordination.Quorums

/-!
# Quorums for conflicts between name spaces

Local allocations in disjoint supplies require no agreement. A public
binding may be proposed in several frames. Each conflict edge specifies
which voters retain *one* decision across those frames. A voter present
in both frames with two separate decision records cannot witness safety.

We separate the outages a frame must tolerate from the equivocators
against which an intersection must be protected. The two availability
witnesses can come from different executions. This is the complement
construction for dissemination quorums (Malkhi and Reiter, 1998, §5)
with a shared set of decision records per edge. Related asymmetric quorum
systems use the B³ condition (Cachin and Tackmann).

The result concerns intersecting certificates. Eventual delivery,
validity of proposals and the choice of a proposal are separate questions.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Coordination.Quorums

variable {I V : Type*} [DecidableEq V]

/-- Include a self-edge wherever two local certificates can conflict. -/
structure Frames (I V : Type*) where
  voters : I → Finset V
  outage : I → Finset V → Prop
  conflict : I → I → Prop
  shared : I → I → Finset V
  faulty : I → I → Finset V → Prop

namespace Frames

variable (p : Frames I V)

/-- A quorum is local, nonempty, and remains sufficient with extra local voters. -/
structure Admissible (Q : I → Finset V → Prop) : Prop where
  localVoters : ∀ i q, Q i q → q ⊆ p.voters i
  nonempty : ∀ i q, Q i q → q.Nonempty
  enlarge : ∀ i q r, Q i q → q ⊆ r → r ⊆ p.voters i → Q i r
  available : ∀ i d, p.outage i d → ∃ q, Q i q ∧ Disjoint q d
  overlap : ∀ i j, p.conflict i j → ∀ f, p.faulty i j f →
    ∀ q r, Q i q → Q j r → ∃ v ∈ q, v ∈ r ∧ v ∈ p.shared i j ∧ v ∉ f

/-- All voters able to serve both frames through a single decision record. -/
def common (i j : I) := p.voters i ∩ p.voters j ∩ p.shared i j

def viable : Prop :=
  ∀ i d, p.outage i d → (p.voters i \ d).Nonempty

def uncovered : Prop :=
  ∀ i j, p.conflict i j → ∀ f, p.faulty i j f →
    ∀ a b, p.outage i a → p.outage j b → ¬ p.common i j ⊆ f ∪ a ∪ b

def survivors (i : I) (q : Finset V) : Prop :=
  q ⊆ p.voters i ∧ ∃ d, p.outage i d ∧ p.voters i \ d ⊆ q

theorem necessary {Q : I → Finset V → Prop} (h : p.Admissible Q) :
    p.viable ∧ p.uncovered := by
  constructor
  · intro i d hd
    obtain ⟨q, hq, dis⟩ := h.available i d hd
    obtain ⟨v, hv⟩ := h.nonempty i q hq
    exact ⟨v, Finset.mem_sdiff.mpr ⟨h.localVoters i q hq hv, Finset.disjoint_left.mp dis hv⟩⟩
  · intro i j ij f hf a b ha hb cover
    obtain ⟨q, hq, da⟩ := h.available i a ha
    obtain ⟨r, hr, db⟩ := h.available j b hb
    obtain ⟨v, vq, vr, shared, honest⟩ := h.overlap i j ij f hf q r hq hr
    have commonV : v ∈ p.common i j := Finset.mem_inter.mpr
      ⟨Finset.mem_inter.mpr ⟨h.localVoters i q hq vq, h.localVoters j r hr vr⟩, shared⟩
    have bad := cover commonV
    simp only [Finset.mem_union, honest, Finset.disjoint_left.mp da vq,
      Finset.disjoint_left.mp db vr, or_self] at bad

theorem sufficient (alive : p.viable) (safe : p.uncovered) : p.Admissible p.survivors where
  localVoters _ _ h := h.1
  nonempty i q h := by
    obtain ⟨_, d, hd, enough⟩ := h
    obtain ⟨v, hv⟩ := alive i d hd
    exact ⟨v, enough hv⟩
  enlarge i q r h sub localR := by
    obtain ⟨_, d, hd, enough⟩ := h
    exact ⟨localR, d, hd, fun _ hv => sub (enough hv)⟩
  available i d hd :=
    ⟨p.voters i \ d, ⟨Finset.sdiff_subset, d, hd, Finset.Subset.refl _⟩, Finset.sdiff_disjoint⟩
  overlap i j ij f hf q r first second := by
    obtain ⟨_, a, ha, qa⟩ := first
    obtain ⟨_, b, hb, rb⟩ := second
    obtain ⟨v, hv, outside⟩ := Finset.not_subset.mp (safe i j ij f hf a b ha hb)
    simp only [common, Finset.mem_inter] at hv
    simp only [Finset.mem_union, not_or] at outside
    exact ⟨v, qa (Finset.mem_sdiff.mpr ⟨hv.1.1, outside.1.2⟩),
      rb (Finset.mem_sdiff.mpr ⟨hv.1.2, outside.2⟩), hv.2, outside.1.1⟩

theorem exists_iff : (∃ Q, p.Admissible Q) ↔ p.viable ∧ p.uncovered := by
  constructor
  · rintro ⟨Q, h⟩
    exact p.necessary h
  · rintro ⟨alive, safe⟩
    exact ⟨p.survivors, p.sufficient alive safe⟩

/-- Independently bounded faults and losses. A complement quorum has
size at least the local population minus its own loss allowance. -/
def bounded (voters : I → Finset V) (shared : I → I → Finset V)
    (conflict : I → I → Prop) (fault : I → I → ℕ) (loss : I → ℕ) : Frames I V where
  voters := voters
  shared := shared
  conflict := conflict
  faulty i j f := f.card ≤ fault i j
  outage i a := a.card ≤ loss i

/-- Sharpness uses an actual partition of the common voters among the
three obstacles. A validator that belongs to only one frame cannot help. -/
theorem no_cover_iff (s : Finset V) (f m n : ℕ) :
    (∀ bad : Finset V, bad.card ≤ f → ∀ a b : Finset V,
      a.card ≤ m → b.card ≤ n → ¬ s ⊆ bad ∪ a ∪ b) ↔ f + m + n < s.card := by
  constructor
  · intro h
    by_contra small
    obtain ⟨bad, sub, hbad⟩ := Finset.exists_subset_card_eq (min_le_left s.card f)
    let rest := s \ bad
    obtain ⟨a, suba, ha⟩ := Finset.exists_subset_card_eq (min_le_left rest.card m)
    have hrest : rest.card = s.card - bad.card := Finset.card_sdiff_of_subset sub
    have hb : (rest \ a).card ≤ n := by
      rw [Finset.card_sdiff_of_subset suba]
      omega
    apply h bad (by omega) a (rest \ a) (by omega) hb
    intro v hv
    by_cases inBad : v ∈ bad
    · exact Finset.mem_union.mpr (.inl (Finset.mem_union.mpr (.inl inBad)))
    by_cases inA : v ∈ a
    · exact Finset.mem_union.mpr (.inl (Finset.mem_union.mpr (.inr inA)))
    exact Finset.mem_union.mpr (.inr (Finset.mem_sdiff.mpr ⟨Finset.mem_sdiff.mpr ⟨hv, inBad⟩, inA⟩))
  · intro enough bad hbad a b ha hb cover
    have := Finset.card_le_card cover
    have := Finset.card_union_le bad a
    have := Finset.card_union_le (bad ∪ a) b
    omega

theorem bounded_iff (voters : I → Finset V) (shared : I → I → Finset V)
    (conflict : I → I → Prop) (fault : I → I → ℕ) (loss : I → ℕ) :
    (∃ Q, (bounded voters shared conflict fault loss).Admissible Q) ↔
      (∀ i, loss i < (voters i).card) ∧
      ∀ i j, conflict i j → fault i j + loss i + loss j <
        (voters i ∩ voters j ∩ shared i j).card := by
  rw [exists_iff]
  apply and_congr
  · constructor
    · intro alive i
      by_contra h
      obtain ⟨v, hv⟩ := alive i (voters i) (Nat.le_of_not_gt h)
      exact (Finset.mem_sdiff.mp hv).2 (Finset.mem_sdiff.mp hv).1
    · intro enough i a ha
      change a.card ≤ loss i at ha
      by_contra empty
      have sub : voters i ⊆ a := by
        intro v hv
        by_contra outside
        exact empty ⟨v, Finset.mem_sdiff.mpr ⟨hv, outside⟩⟩
      exact Nat.not_lt_of_ge ((Finset.card_le_card sub).trans ha) (enough i)
  · unfold uncovered
    exact forall_congr' fun i => forall_congr' fun j =>
      forall_congr' fun _ => no_cover_iff _ _ _ _

/-- Equal bounds on both sides, with f equivocators and u additional
unavailable voters. All voters in the intersection must share a record
for the usual overlap count to apply to that entire intersection. -/
theorem edges_uniform (voters : I → Finset V) (shared : I → I → Finset V)
    (conflict : I → I → Prop) (f u : ℕ) :
    (∃ Q, (bounded voters shared conflict (fun _ _ => f) (fun _ => f + u)).Admissible Q) ↔
      (∀ i, f + u < (voters i).card) ∧
      ∀ i j, conflict i j → 3 * f + 2 * u + 1 ≤ (voters i ∩ voters j ∩ shared i j).card := by
  rw [bounded_iff]
  have sum : f + (f + u) + (f + u) + 1 = 3 * f + 2 * u + 1 := by omega
  simp only [← sum, Nat.add_one_le_iff]

omit [DecidableEq V] in
/-- Every pair of certificates comes with one honest voter who approved
both. Non-equivocation must hold across the frames in question. -/
theorem agreements {Q : I → Finset V → Prop} (hq : p.Admissible Q)
    {Value : Type*} (signed : I → V → Value → Prop)
    {i j : I} (ij : p.conflict i j) {f : Finset V} (hf : p.faulty i j f)
    (single : ∀ v ∈ p.shared i j, v ∉ f → ∀ x y, signed i v x → signed j v y → x = y)
    {q r : Finset V} (hq₁ : Q i q) (hq₂ : Q j r) {x y : Value}
    (left : ∀ v ∈ q, signed i v x) (right : ∀ v ∈ r, signed j v y) : x = y := by
  obtain ⟨v, vq, vr, commonV, honest⟩ := hq.overlap i j ij f hf q r hq₁ hq₂
  exact single v commonV honest x y (left v vq) (right v vr)

namespace Controls

/-- Two groups of four with exactly three common voters. -/
def groups : Bool → Finset (Fin 5)
  | false => {0, 1, 2, 3}
  | true => {0, 1, 2, 4}

def records (i j : Bool) := groups i ∩ groups j

/-- The two groups suffice for disjoint public namespaces. -/
theorem local_only :
    ∃ Q, (bounded groups records Eq (fun _ _ => 1) (fun _ => 1 + 0)).Admissible Q := by
  rw [edges_uniform groups records Eq 1 0]
  decide

/-- The same groups cannot give irrevocable, conflicting bindings for
one shared public namespace with these fault and availability bounds. -/
theorem shared_alias_impossible :
    ¬ ∃ Q, (bounded groups records (fun _ _ => True) (fun _ _ => 1) (fun _ => 1 + 0)).Admissible Q := by
  rw [edges_uniform groups records _ 1 0]
  decide

/-- An explicit pair of conflicting local majorities. Only voter 0
would need to approve both proposals. -/
theorem bad_pair :
    let a : Finset (Fin 5) := {0, 1, 3}
    let b : Finset (Fin 5) := {0, 2, 4}
    a ⊆ groups false ∧ b ⊆ groups true ∧ a.card = 3 ∧ b.card = 3 ∧ a ∩ b = {0} := by
  decide

end Controls

end Frames
end Mettapedia.GSLT.Coordination.Quorums
