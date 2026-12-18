module

public import Mettapedia.GSLT.Compilation.Correctness.DependentObjects

/-!
# Exact proposal and replay at every dependent object obligation

The proposal for a judgment slot depends on its instantiated type, the
ambient context and the value submitted at that slot. Reading a successful
proposal pointwise preserves the evidence at each position, including
repeated occurrences of the same request.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.DependentJudgments

open Mettapedia.OSLF.MeTTaIL.Syntax (Pattern)

variable {e : Entry} {fuel : Nat} {qs : List Check}

/-- A proposal returns this very dependent vector iff that is what
its component producers returned and every component replayed. -/
theorem propose_exact {proofs : Receipts qs} :
    propose e fuel qs = some proofs ↔
      (∀ i, Check.propose e fuel (qs.get i) = some (proofs i)) ∧
      (∀ i, Check.verify e (qs.get i) (proofs i) = true) := by
  constructor
  · intro ok
    simp only [propose] at ok
    split at ok
    · split at ok
      · next replayed =>
        cases ok
        exact ⟨fun i => (Option.some_get _).symm,
          fun i => List.all_eq_true.mp replayed i (List.mem_finRange i)⟩
      · contradiction
    · contradiction
  · rintro ⟨issued, valid⟩
    have all : ∀ i, (Check.propose e fuel (qs.get i)).isSome = true := by
      intro i
      rw [issued]
      rfl
    have same : (fun i => (Check.propose e fuel (qs.get i)).get (all i)) = proofs := by
      funext i
      exact Option.some.inj ((Option.some_get (all i)).trans (issued i))
    have replayed : replay e qs proofs = true := List.all_eq_true.mpr (fun i _ => valid i)
    simp only [propose, dite_eq_left all, same, replayed, ↓reduceIte]

/-- Rejecting any slot, or failing to produce evidence at that slot,
rejects the vector. This is only a fact about the chosen search bound. -/
theorem propose_pointwise :
    (propose e fuel qs).isSome =
      qs.all fun q => (Check.propose e fuel q).any (Check.verify e q) := by
  apply Bool.eq_iff_iff.mpr
  rw [Option.isSome_iff_exists, List.all_eq_true]
  constructor
  · rintro ⟨proofs, accepted⟩ q member
    obtain ⟨i, rfl⟩ := List.mem_iff_get.mp member
    obtain ⟨issued, valid⟩ := propose_exact.mp accepted
    rw [issued i]
    exact valid i
  · intro valid
    have issued : ∀ i, (Check.propose e fuel (qs.get i)).isSome = true := by
      intro i
      have atSlot := valid _ (List.get_mem qs i)
      cases eq : Check.propose e fuel (qs.get i) with
      | none => rw [eq] at atSlot; contradiction
      | some _ => rfl
    let proofs : Receipts qs := fun i => (Check.propose e fuel (qs.get i)).get (issued i)
    refine ⟨proofs, propose_exact.mpr ⟨fun i => (Option.some_get _).symm, ?_⟩⟩
    intro i
    have atSlot := valid _ (List.get_mem qs i)
    rw [← Option.some_get (issued i)] at atSlot
    exact atSlot

namespace Objects

variable {n : Nat} {Γ : Context n} {p : Pattern} {a : Term n}

/-- Once the data of a formed object are fixed, exact agreement with
the actual producers at its slots characterizes issuance of that object. -/
theorem admit_exact (x : Formed e Γ p a) :
    admitWith e Γ p a (propose e fuel) = some x ↔
      ∀ i, Check.propose e fuel ((requirements Γ a x.value x.fields).get i) =
        some (x.evidence i) := by
  obtain ⟨v, fs, scope, readAt, evidence, replayed⟩ := x
  unfold admitWith
  rw [dite_eq_left scope]
  split
  · next eq => rw [readAt] at eq; contradiction
  · next eq =>
    cases Option.some.inj (readAt.symm.trans eq)
    constructor
    · intro answer
      simp only [bind, Option.bind_eq_some_iff] at answer
      obtain ⟨proofs, proposed, answer⟩ := answer
      split at answer
      · cases answer
        exact (propose_exact.mp proposed).1
      · contradiction
    · intro issued
      have ok : propose e fuel (requirements Γ a v fs) = some evidence :=
        propose_exact.mpr ⟨issued, fun i => List.all_eq_true.mp replayed i (List.mem_finRange i)⟩
      simp only [ok, bind, Option.bind_some, dite_eq_left replayed]

/-- The groundness, typed readout and every replay are jointly necessary
and sufficient for success. The empty field list still leaves the endpoint
formation and typing checks. -/
theorem admit_pointwise :
    (admitWith e Γ p a (propose e fuel)).isSome =
      (p.isGroundAt n && (read e Γ p a).any fun r =>
        (requirements Γ a r.1 r.2).all fun q =>
          (Check.propose e fuel q).any (Check.verify e q)) := by
  unfold admitWith
  split
  · next scope =>
    rw [scope, Bool.true_and]
    split
    · next eq => rw [eq]; rfl
    · next v fs eq =>
      conv_rhs => rw [eq]
      change _ = (requirements Γ a v fs).all (fun q => (Check.propose e fuel q).any (Check.verify e q))
      rw [← propose_pointwise]
      cases ok : propose e fuel (requirements Γ a v fs) with
      | none => rfl
      | some proof =>
        have checked : replay e _ proof = true := List.all_eq_true.mpr
          fun i _ => (propose_exact.mp ok).2 i
        simp only [bind, Option.bind_some, dite_eq_left checked, Option.isSome_some]
  · next bad => simp [Bool.eq_false_iff.mpr bad]

end Objects
end Mettapedia.GSLT.Compilation.Correctness.DependentJudgments
