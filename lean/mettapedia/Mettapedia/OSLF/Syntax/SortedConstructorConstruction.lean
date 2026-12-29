module

public import Mettapedia.OSLF.Syntax.SortedConstructorSaturation
public import Mathlib.Data.Fintype.Pi

/-!
# Constructing a closed family by finite rounds

A candidate consists of a constructor and a dependent tuple of already
retained children. The frontier discards old terms and full buckets.
Choice is only among this finite frontier. The bound and correctness
are independent of which enabled tuple is chosen.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.OSLF.SortedConstructors.Sampling

universe u v w

variable {S : Signature.{u,v}} {A : Algebra.{u,v,w} S} {k j : ℕ}

variable {T : Table A} {s : S.Srt} {p q : Term S s}

section Frontier

variable [Fintype S.Constructor] [∀ s, Fintype (A.Carrier s)]

noncomputable def candidates (T : Table A) : Finset (Proposal S) :=
  Finset.univ.sigma fun c => Fintype.piFinset fun r => sample T (S.input c r)

theorem Valid.candidates_iff (valid : Valid T) (z : Proposal S) :
    z ∈ candidates T ↔ ∀ r, Kept T (z.2 r) := by
  simp only [candidates,Finset.mem_sigma,Finset.mem_univ,true_and,Fintype.mem_piFinset,
    valid.mem_sample]

noncomputable def frontier (T : Table A) (k : ℕ) : Finset (Proposal S) := by
  classical
  exact (candidates T).filter fun z =>
    ¬ Kept T (node z) ∧ (T (key A (node z))).card < k

theorem Valid.frontier_iff (valid : Valid T) (z : Proposal S) :
    z ∈ frontier T k ↔ Enabled T k z := by
  classical
  rw [frontier,Finset.mem_filter,valid.candidates_iff]
  rfl

theorem Valid.closed_iff (valid : Valid T) :
    Closed T k ↔ ¬ (frontier T k).Nonempty := by
  rw [closed_iff_no_enabled]
  exact ⟨fun h ⟨z,m⟩ => h z ((valid.frontier_iff _).mp m),
    fun h z e => h ⟨z,(valid.frontier_iff z).mpr e⟩⟩

noncomputable def advance (T : Table A) (k : ℕ) : Table A :=
  if enabled : (frontier T k).Nonempty then add T (node enabled.choose) else T

theorem Run.advance {n : ℕ} (h : Run A k n T) : Run A k (n+1) (Sampling.advance T k) := by
  have valid := h.invariant.1
  unfold Sampling.advance
  split
  · rename_i enabled
    exact .insert h ((valid.frontier_iff _).mp enabled.choose_spec)
  · rename_i none
    exact .idle h (valid.closed_iff.mpr none)

noncomputable def rounds (A : Algebra.{u,v,w} S) [∀ s, Fintype (A.Carrier s)]
    (k : ℕ) : ℕ → Table A
  | 0 => fun _ => ∅
  | n+1 => advance (rounds A k n) k

theorem rounds_run (n : ℕ) : Run A k n (rounds A k n) := by
  induction n with
  | zero => exact .start
  | succ n ih => exact ih.advance

end Frontier

section Global

variable [Fintype S.Constructor] [Fintype S.Srt] [∀ s, Fintype (A.Carrier s)]

noncomputable def build (A : Algebra.{u,v,w} S) [∀ s, Fintype (A.Carrier s)] (k : ℕ) : Table A :=
  rounds A k (capacity A k)

theorem construction :
    Valid (build A k) ∧ Bounded (build A k) k ∧ Closed (build A k) k ∧
      Height (build A k) (capacity A k) := by
  have h : Run A k (capacity A k) (build A k) := rounds_run _
  obtain ⟨valid,bounded,height⟩ := h.invariant
  exact ⟨valid,bounded,h.closed le_rfl,height⟩

/-- Above this height, no invariant query can acquire any additional
witnesses up to the prescribed threshold. -/
theorem height_cutoff {P : Term S s → Prop} (positive : 0 < k)
    (stable : Invariant A P) (limit : j ≤ k) :
    AtLeast j P ↔ AtLeast j (fun t => Shallow (capacity A k) t ∧ P t) := by
  obtain ⟨valid,_,closed,height⟩ := construction (A := A) (k := k)
  constructor
  · intro h
    obtain ⟨ws,enough,good⟩ := (valid.threshold_iff closed positive stable limit).mp h
    exact ⟨ws,enough,fun x m => ⟨height _ _ (good x m).1,(good x m).2⟩⟩
  · exact fun ⟨ws,enough,good⟩ => ⟨ws,enough,fun x m => (good x m).2⟩

theorem bounded_test {P : Term S s → Prop} (positive : 0 < k)
    (stable : Invariant A P) (limit : j ≤ k) [DecidablePred P] :
    AtLeast j P ↔ j ≤ ((sample (build A k) s).filter P).card := by
  obtain ⟨valid,_,closed,_⟩ := construction (A := A) (k := k)
  exact valid.sample_count closed positive stable limit

end Global

end Mettapedia.OSLF.SortedConstructors.Sampling

