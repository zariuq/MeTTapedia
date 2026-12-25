module

public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.Step.SuperpositionCompleteness

/-!
# The candidate model below a term

The candidate rewrite system of a set `N` of ground clauses is built clause by clause, from smaller
to larger. Its rules with a left side at or below a term `m` are produced by clauses all of whose
terms lie at or below `m`, and their production depends only on smaller clauses. So:

* `below_cut`, `candidate_cut_iff`: below `m`, the clauses of `N` with terms at or below `m` produce
  the same rules as `N`;
* `joins_cut_iff`: two terms at or below `m` are equal in the candidate model of `N` iff they are
  equal in that of this finite part.

If an order has only finitely many terms below each term, as a Knuth–Bendix order with positive
weights has, then the candidate model on the terms below `m` is determined by finitely many ground
clauses of `N`.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.Superposition

open Mettapedia.Logic.LP

variable {sig : LPSignature}

variable [LinearOrder (GroundTerm sig)]

/-- The clauses of `N` all of whose terms lie at or below `m`. -/
def cut (N : Set (Clause (GroundTerm sig))) (m : GroundTerm sig) : Set (Clause (GroundTerm sig)) :=
  {D | D ∈ N ∧ ∀ M ∈ D, M.lhs ≤ m}

/-- A smaller clause has its terms below those of the larger one. -/
theorem lhs_le_of_clauseLT {C D : Clause (GroundTerm sig)} (lt : ClauseLT D C) {m : GroundTerm sig}
    (hC : ∀ M ∈ C, M.lhs ≤ m) : ∀ M ∈ D, M.lhs ≤ m := by
  intro M member
  obtain ⟨M', inC, le⟩ := dm_le lt member
  exact (Lit.lhs_le_of_le le).trans (hC M' inC)

variable [WellFoundedLT (GroundTerm sig)]

/-- **Below a clause with small terms, the small clauses produce the same rules.** -/
theorem below_cut (N : Set (Clause (GroundTerm sig))) (m : GroundTerm sig) :
    ∀ C : Clause (GroundTerm sig), (∀ M ∈ C, M.lhs ≤ m) → below (cut N m) C = below N C := by
  intro C
  refine (clauseLT_wf (T := GroundTerm sig)).induction
    (C := fun C => (∀ M ∈ C, M.lhs ≤ m) → below (cut N m) C = below N C) C ?_
  intro C ih hC
  funext l r
  apply propext
  rw [below_iff, below_iff]
  constructor
  · rintro ⟨D, ⟨member, _⟩, lt, p⟩
    rw [ih D lt (lhs_le_of_clauseLT lt hC)] at p
    exact ⟨D, member, lt, p⟩
  · rintro ⟨D, member, lt, p⟩
    have hD := lhs_le_of_clauseLT lt hC
    rw [← ih D lt hD] at p
    exact ⟨D, ⟨member, hD⟩, lt, p⟩

/-- Every rule of the cut has its left side at or below `m`. -/
theorem lhs_le_of_candidate_cut {N : Set (Clause (GroundTerm sig))} {m : GroundTerm sig}
    {l r : GroundTerm sig} (rule : candidate (cut N m) l r) : l ≤ m := by
  obtain ⟨D, ⟨_, hD⟩, p⟩ := rule
  exact hD _ p.mem

/-- **Below `m`, the cut and `N` have the same candidate rules.** -/
theorem candidate_cut_iff (N : Set (Clause (GroundTerm sig))) {m l r : GroundTerm sig} (hl : l ≤ m) :
    candidate (cut N m) l r ↔ candidate N l r := by
  constructor
  · rintro ⟨D, ⟨member, hD⟩, p⟩
    rw [below_cut N m D hD] at p
    exact ⟨D, member, p⟩
  · rintro ⟨D, member, p⟩
    have hD : ∀ M ∈ D, M.lhs ≤ m := fun M inD => (p.lhs_le inD).trans hl
    rw [← below_cut N m D hD] at p
    exact ⟨D, ⟨member, hD⟩, p⟩

theorem candidate_of_cut {N : Set (Clause (GroundTerm sig))} {m l r : GroundTerm sig}
    (rule : candidate (cut N m) l r) : candidate N l r :=
  (candidate_cut_iff N (lhs_le_of_candidate_cut rule)).mp rule

variable [GroundSimplification sig]

/-- **Locality of the candidate model**: two terms at or below `m` are equal in the candidate model
of `N` iff they are equal in the candidate model of the clauses with terms at or below `m`. -/
theorem joins_cut_iff (N : Set (Clause (GroundTerm sig))) {m u v : GroundTerm sig} (hu : u ≤ m)
    (hv : v ≤ m) : Joins (candidate (cut N m)) u v ↔ Joins (candidate N) u v := by
  constructor
  · exact Joins.mono fun l r rule => candidate_of_cut rule
  · refine joins_restrict (fun l r rule => candidate_decreasing rule) (fun l r rule out => ?_) hu hv
    by_contra small
    exact out ((candidate_cut_iff N (not_lt.mp small)).mpr rule)

/-! ## The rule at one left side

Which rule, if any, the candidate system has at a left side `s` depends only on its rules with
smaller left sides: it is `s → r` for the least `r` such that some clause produces `s → r` over
those rules (`candidate_iff_least`). The clause order is not needed for this: a clause whose
maximal literal is smaller is itself smaller, and two clauses with the same maximal literal give the
same rule. This makes the candidate system computable from below, one left side at a time. -/

/-- The candidate rules with a left side below `s`. -/
def candidateBelow (N : Set (Clause (GroundTerm sig))) (s : GroundTerm sig) (l r : GroundTerm sig) :
    Prop :=
  candidate N l r ∧ l < s

/-- Some clause of `N` produces `s → r` over the candidate rules below `s`. -/
def ProducesAt (N : Set (Clause (GroundTerm sig))) (s r : GroundTerm sig) : Prop :=
  ∃ D ∈ N, Produces (candidateBelow N s) D s r

omit [WellFoundedLT (GroundTerm sig)] [GroundSimplification sig] in
/-- A clause all of whose literals lie below a literal of another clause is smaller. -/
theorem clauseLT_of_lt_mem {D' D : Clause (GroundTerm sig)} {L : Lit (GroundTerm sig)} (hL : L ∈ D)
    (h : ∀ M ∈ D', M < L) : ClauseLT D' D := by
  have step := dm_intro 0 D' D (fun zero => Multiset.notMem_zero L (zero ▸ hL)) fun y hy => ⟨L, hL, h y hy⟩
  rw [zero_add, zero_add] at step
  exact step

omit [WellFoundedLT (GroundTerm sig)] [GroundSimplification sig] in
theorem pos_lt_pos {s r r' : GroundTerm sig} (h : r' < r) (h' : r' ≤ s) (hr : r ≤ s) :
    Lit.pos s r' h' < Lit.pos s r hr :=
  Lit.lt_iff.mpr (Or.inr ⟨rfl, Or.inr ⟨rfl, h⟩⟩)

omit [GroundSimplification sig] in
/-- Below a clause whose maximal literal is `s ≈ r`: the candidate rules below `s`, and rules at `s`
produced by smaller clauses. -/
theorem below_iff_at {N : Set (Clause (GroundTerm sig))} {D : Clause (GroundTerm sig)}
    {s r : GroundTerm sig} (h : r < s) (mem : Lit.pos s r h.le ∈ D)
    (max : ∀ M ∈ D, M ≤ Lit.pos s r h.le) (l r' : GroundTerm sig) :
    below N D l r' ↔ candidateBelow N s l r' ∨
      (l = s ∧ ∃ D' ∈ N, ClauseLT D' D ∧ Produces (below N D') D' s r') := by
  rw [below_iff]
  constructor
  · rintro ⟨D', member, lt, p⟩
    have hl : l ≤ s := by
      obtain ⟨M', inD, le⟩ := dm_le lt p.mem
      exact (Lit.lhs_le_of_le le).trans (Lit.lhs_le_of_le (max M' inD))
    rcases hl.lt_or_eq with hl | rfl
    · exact Or.inl ⟨⟨D', member, p⟩, hl⟩
    · exact Or.inr ⟨rfl, D', member, lt, p⟩
  · rintro (⟨⟨D', member, p⟩, hl⟩ | ⟨rfl, D', member, lt, p⟩)
    · exact ⟨D', member, clauseLT_of_lt_mem mem fun M inD =>
        (p.max M inD).trans_lt (Lit.lt_of_lhs_lt hl), p⟩
    · exact ⟨D', member, lt, p⟩

omit [GroundSimplification sig] in
/-- A clause with maximal literal `s ≈ r` produces over the rules below it iff it produces over the
candidate rules below `s` and no smaller clause produces a rule at `s`. -/
theorem produces_below_iff {N : Set (Clause (GroundTerm sig))} {D : Clause (GroundTerm sig)}
    {s r : GroundTerm sig} (h : r < s) (mem : Lit.pos s r h.le ∈ D)
    (max : ∀ M ∈ D, M ≤ Lit.pos s r h.le) :
    Produces (below N D) D s r ↔ Produces (candidateBelow N s) D s r ∧
      ¬ ∃ D' ∈ N, ClauseLT D' D ∧ ∃ r'', Produces (below N D') D' s r'' := by
  have same : (¬ ∃ D' ∈ N, ClauseLT D' D ∧ ∃ r'', Produces (below N D') D' s r'') →
      below N D = candidateBelow N s := by
    intro noX
    funext l r'
    apply propext
    rw [below_iff_at h mem max]
    constructor
    · rintro (c | ⟨rfl, D', member, lt, p'⟩)
      · exact c
      · exact absurd ⟨D', member, lt, r', p'⟩ noX
    · exact Or.inl
  constructor
  · intro p
    have noX : ¬ ∃ D' ∈ N, ClauseLT D' D ∧ ∃ r'', Produces (below N D') D' s r'' := by
      rintro ⟨D', member, lt, r'', p'⟩
      exact p.irreducible r'' (Rw.root ((below_iff_at h mem max s r'').mpr
        (Or.inr ⟨rfl, D', member, lt, p'⟩)))
    rw [same noX] at p
    exact ⟨p, noX⟩
  · rintro ⟨p, noX⟩
    rw [same noX]
    exact p

omit [GroundSimplification sig] in
/-- **The candidate rule at `s`** is `s → r` for the least `r` produced at `s` over the candidate
rules below `s`. -/
theorem candidate_iff_least (N : Set (Clause (GroundTerm sig))) (s r : GroundTerm sig) :
    candidate N s r ↔ ProducesAt N s r ∧ ∀ r', r' < r → ¬ ProducesAt N s r' := by
  constructor
  · rintro ⟨D, member, p⟩
    obtain ⟨q, noX⟩ := (produces_below_iff p.decreasing p.mem p.max).mp p
    refine ⟨⟨D, member, q⟩, fun r' lt ⟨D', member', q'⟩ => noX ?_⟩
    have lt' : ClauseLT D' D := clauseLT_of_lt_mem p.mem fun M inD =>
      (q'.max M inD).trans_lt (pos_lt_pos lt q'.decreasing.le p.decreasing.le)
    refine ⟨D', member', lt', r', (produces_below_iff q'.decreasing q'.mem q'.max).mpr ⟨q', ?_⟩⟩
    rintro ⟨D'', member'', lt'', r'', p''⟩
    exact noX ⟨D'', member'', clauseLT_trans lt'' lt', r'', p''⟩
  · rintro ⟨⟨D, member, q⟩, least⟩
    obtain ⟨D0, ⟨member0, q0⟩, minimal⟩ := clauseLT_wf.has_min
      {D | D ∈ N ∧ Produces (candidateBelow N s) D s r} ⟨D, member, q⟩
    refine ⟨D0, member0, (produces_below_iff q0.decreasing q0.mem q0.max).mpr ⟨q0, ?_⟩⟩
    rintro ⟨D', member', lt, r'', p'⟩
    obtain ⟨q', -⟩ := (produces_below_iff p'.decreasing p'.mem p'.max).mp p'
    rcases lt_trichotomy r'' r with h | rfl | h
    · exact least r'' h ⟨D', member', q'⟩
    · exact minimal D' ⟨member', q'⟩ lt
    · have : ClauseLT D0 D' := clauseLT_of_lt_mem p'.mem fun M inD =>
        (q0.max M inD).trans_lt (pos_lt_pos h q0.decreasing.le p'.decreasing.le)
      exact clauseLT_irrefl _ (clauseLT_trans this lt)

end Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.Superposition

#print axioms Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.Superposition.joins_cut_iff
#print axioms Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.Superposition.candidate_iff_least
