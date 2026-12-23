module

public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.Step.SuperpositionCompleteness
public import Mettapedia.Logic.SaturatedModels.TermOrders

/-!
# Local equality queries and clock-indexed Horn models

For ground equational clauses, a query needs only the truncation at its
largest term. The evaluator takes the sorted, covering enumeration as
input. It does not construct an enumerator for arbitrary clause languages.

For the machine encoding we distinguish the clock-first order from a
positive unit-weight order with finite, enumerable initial segments.
Both yield the same least model on the step clauses. The halting
equivalences are parameterized by a machine, not a formal universality
or completeness theorem for a fixed program or a production ATP.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Logic.SaturatedModels.EffectiveBoundaries

open Mettapedia.Logic.LP
open Mettapedia.Logic.SaturatedModels
open Mettapedia.Logic.SaturatedModels.TermOrders
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting
open _root_.Relation (ReflTransGen Join)

/-! ==========================================================================
    PART 1: CANDIDATE EQUALITY FROM A COVERING ENUMERATION
    ========================================================================== -/

section OmegaOrderCandidate

/-- Every admissible KBO without a weight-0 unary symbol linearly bounds ground term size
    by twice the term weight: `groundTermSize t + 1 ≤ 2 * spec.groundWeight t`. -/
theorem kbo_groundSize_le_two_weight {σ : LPSignature} (spec : KBOSpec σ)
    (hNoZeroUnary : ∀ f : σ.functionSymbols, σ.functionArity f = 1 → 0 < spec.symWeight (.inr f))
    (t : GroundTerm σ) :
    groundTermSize t + 1 ≤ 2 * spec.groundWeight t := by
  induction t with
  | const c =>
      have hw : spec.w0 ≤ spec.symWeight (.inl c) := spec.const_weight c
      have hw0 : 0 < spec.w0 := spec.hw0
      simp only [groundTermSize, KBOSpec.groundWeight]
      omega
  | app f args ih =>
      simp only [groundTermSize, KBOSpec.groundWeight]
      by_cases h0 : σ.functionArity f = 0
      · have hwf : spec.w0 ≤ spec.symWeight (.inr f) := spec.nullary_weight f h0
        have hw0 : 0 < spec.w0 := spec.hw0
        have hemp : IsEmpty (Fin (σ.functionArity f)) := ⟨fun i => absurd i.2 (by omega)⟩
        have hsum : (∑ i : Fin (σ.functionArity f), groundTermSize (args i)) = 0 :=
          Finset.sum_eq_zero (fun i _ => (hemp.false i).elim)
        have hsumW : (∑ i : Fin (σ.functionArity f), spec.groundWeight (args i)) = 0 :=
          Finset.sum_eq_zero (fun i _ => (hemp.false i).elim)
        rw [hsum, hsumW]; omega
      · by_cases h1 : σ.functionArity f = 1
        · have hwf : 0 < spec.symWeight (.inr f) := hNoZeroUnary f h1
          let i0 : Fin (σ.functionArity f) := ⟨0, by omega⟩
          have huniq : ∀ i : Fin (σ.functionArity f), i = i0 := fun i => Fin.ext (by omega)
          have hsumS : (∑ i : Fin (σ.functionArity f), groundTermSize (args i)) =
              groundTermSize (args i0) := by
            rw [Finset.sum_eq_single i0]
            · intro j _ hj; exact absurd (huniq j) hj
            · intro h; exact absurd (Finset.mem_univ i0) h
          have hsumW : (∑ i : Fin (σ.functionArity f), spec.groundWeight (args i)) =
              spec.groundWeight (args i0) := by
            rw [Finset.sum_eq_single i0]
            · intro j _ hj; exact absurd (huniq j) hj
            · intro h; exact absurd (Finset.mem_univ i0) h
          have hih := ih i0
          omega
        · have hge2 : 2 ≤ σ.functionArity f := by omega
          have hsum_ih : ∑ i : Fin (σ.functionArity f), (groundTermSize (args i) + 1) ≤
              ∑ i : Fin (σ.functionArity f), 2 * spec.groundWeight (args i) :=
            Finset.sum_le_sum (fun i _ => ih i)
          rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
              smul_eq_mul, mul_one, ← Finset.mul_sum] at hsum_ih
          omega

/-- Truncate a ground clause set `N` to clauses whose literals all have `lhs ≤ m`. -/
def truncClauses {sig : LPSignature} [LinearOrder (GroundTerm sig)]
    (N : Set (Superposition.Clause (GroundTerm sig))) (m : GroundTerm sig) :
    Set (Superposition.Clause (GroundTerm sig)) :=
  { C | C ∈ N ∧ ∀ L ∈ C, L.lhs ≤ m }

section Truncation

variable {sig : LPSignature} [LinearOrder (GroundTerm sig)]
  [WellFoundedLT (GroundTerm sig)] [Superposition.GroundSimplification sig]

omit [Superposition.GroundSimplification sig] in
/-- **Well-founded truncation invariance**: for any clause `C` whose literals all have `lhs ≤ m`,
    every rule produced below `C` in `N` coincides with the rules produced below `C` in
    `truncClauses N m`. -/
theorem below_trunc_eq (N : Set (Superposition.Clause (GroundTerm sig))) (m : GroundTerm sig) :
    ∀ C : Superposition.Clause (GroundTerm sig),
      (∀ L ∈ C, L.lhs ≤ m) →
      Superposition.below N C = Superposition.below (truncClauses N m) C := by
  intro C
  refine Superposition.clauseLT_wf.induction
    (C := fun C => (∀ L ∈ C, L.lhs ≤ m) → Superposition.below N C = Superposition.below (truncClauses N m) C) C ?_
  intro C ih hCm
  funext l r
  apply propext
  rw [Superposition.below_iff, Superposition.below_iff]
  have hDm : ∀ D, Superposition.ClauseLT D C → ∀ L ∈ D, L.lhs ≤ m := by
    intro D hlt L hLD
    obtain ⟨M, hMC, hLM⟩ := Superposition.dm_le hlt hLD
    exact (Superposition.Lit.lhs_le_of_le hLM).trans (hCm M hMC)
  constructor
  · rintro ⟨D, hDN, hlt, hprod⟩
    have hDle := hDm D hlt
    refine ⟨D, ⟨hDN, hDle⟩, hlt, ?_⟩
    rwa [← ih D hlt hDle]
  · rintro ⟨D, ⟨hDN, hDle⟩, hlt, hprod⟩
    refine ⟨D, hDN, hlt, ?_⟩
    rwa [ih D hlt hDle]

omit [Superposition.GroundSimplification sig] in
/-- **Candidate rule truncation**: every rule `l → r` with `l ≤ m` in `candidate N`
    belongs to `candidate (truncClauses N m)` and conversely. -/
theorem candidate_trunc_iff (N : Set (Superposition.Clause (GroundTerm sig))) (m : GroundTerm sig)
    {l r : GroundTerm sig} (hl : l ≤ m) :
    Superposition.candidate N l r ↔ Superposition.candidate (truncClauses N m) l r := by
  constructor
  · rintro ⟨D, hDN, hprod⟩
    have hDle : ∀ M ∈ D, M.lhs ≤ m := fun M hMD => (hprod.lhs_le hMD).trans hl
    refine ⟨D, ⟨hDN, hDle⟩, ?_⟩
    rwa [← below_trunc_eq N m D hDle]
  · rintro ⟨D, ⟨hDN, hDle⟩, hprod⟩
    refine ⟨D, hDN, ?_⟩
    rwa [below_trunc_eq N m D hDle]

omit [Superposition.GroundSimplification sig] in
theorem candidate_trunc_sub (N : Set (Superposition.Clause (GroundTerm sig))) (m : GroundTerm sig)
    {l r : GroundTerm sig} (h : Superposition.candidate (truncClauses N m) l r) :
    Superposition.candidate N l r := by
  obtain ⟨D, ⟨hDN, hDle⟩, hprod⟩ := h
  refine ⟨D, hDN, ?_⟩
  rwa [below_trunc_eq N m D hDle]

/-- **Main Truncation Theorem (`candidateModel_trunc_eq`)**:
    For ANY ground clause set `N` (unit or non-unit, Horn or disjunctive, saturated or not)
    and any ground terms `s, t ≤ m`, equality in the full Bachmair–Ganzinger candidate model
    `candidateModel N` coincides with equality in `candidateModel (truncClauses N m)`. -/
theorem candidateModel_trunc_eq (N : Set (Superposition.Clause (GroundTerm sig))) (m : GroundTerm sig)
    {s t : GroundTerm sig} (hs : s ≤ m) (ht : t ≤ m) :
    (Superposition.candidateModel N).rel s t ↔
      (Superposition.candidateModel (truncClauses N m)).rel s t := by
  rw [Superposition.candidateModel_rel, Superposition.candidateModel_rel]
  constructor
  · intro hjoin
    refine Superposition.joins_restrict
      (fun _ _ rule => Superposition.candidate_decreasing (N := N) rule)
      (fun l r rule hout => ?_) hs ht hjoin
    by_contra hle
    exact hout ((candidate_trunc_iff N m (not_lt.mp hle)).mp rule)
  · intro hjoin
    exact hjoin.mono (fun _ _ rule => candidate_trunc_sub N m rule)

end Truncation

section ExecutableCandidateBuilder

variable {sig : LPSignature} [LinearOrder (GroundTerm sig)]
  [WellFoundedLT (GroundTerm sig)] [Superposition.GroundSimplification sig]

/-- Convert a finite list of rules `(l, r)` into its binary predicate. -/
def rulePred (rs : List (GroundTerm sig × GroundTerm sig)) (l r : GroundTerm sig) : Prop :=
  (l, r) ∈ rs

/-- Auxiliary bounded search over arguments `0 .. k-1` of a function application. -/
def findChildArg {sig : LPSignature} (rs : List (GroundTerm sig × GroundTerm sig))
    (f : sig.functionSymbols) (args : Fin (sig.functionArity f) → GroundTerm sig)
    (stepArg : ∀ i : Fin (sig.functionArity f),
      Option { v : GroundTerm sig // Superposition.Rw (rulePred rs) (args i) v }) :
    (k : ℕ) → (hk : k ≤ sig.functionArity f) →
    Option { v : GroundTerm sig // Superposition.Rw (rulePred rs) (.app f args) v }
  | 0, _ => none
  | k + 1, hk =>
      let i : Fin (sig.functionArity f) := ⟨k, hk⟩
      match stepArg i with
      | some ⟨v', hv'⟩ =>
          have hstep : Superposition.Rw (rulePred rs)
              (.app f args) (.app f (Function.update args i v')) := by
            have hfill : (Superposition.Ctx.app f args i .hole).fill (args i) =
                .app f args := by
              simp only [Superposition.Ctx.fill, Function.update_eq_self]
            rw [← hfill]
            exact hv'.ctx (.app f args i .hole)
          some ⟨.app f (Function.update args i v'), hstep⟩
      | none => findChildArg rs f args stepArg k (Nat.le_of_succ_le hk)

/-- Decidable single-step rewrite search in a finite rule list: returns `some v` with
    `Rw (rulePred rs) u v` if `u` is reducible, or `none` if `u` is irreducible. -/
def stepOneRules (rs : List (GroundTerm sig × GroundTerm sig)) :
    (u : GroundTerm sig) →
      Option { v : GroundTerm sig // Superposition.Rw (rulePred rs) u v }
  | .const c =>
      match rs.find? (fun p => decide (p.1 = .const c)) with
      | none => none
      | some p =>
          if h : p.1 = .const c ∧ p ∈ rs then
            some ⟨p.2, .hole, p.1, p.2, h.2, h.1.symm, rfl⟩
          else none
  | .app f args =>
      match rs.find? (fun p => decide (p.1 = .app f args)) with
      | some p =>
          if h : p.1 = .app f args ∧ p ∈ rs then
            some ⟨p.2, .hole, p.1, p.2, h.2, h.1.symm, rfl⟩
          else none
      | none =>
          findChildArg rs f args (fun i => stepOneRules rs (args i)) (sig.functionArity f) le_rfl

omit [LinearOrder (GroundTerm sig)] [WellFoundedLT (GroundTerm sig)]
  [Superposition.GroundSimplification sig] in
private theorem findChildArg_none_imp {rs : List (GroundTerm sig × GroundTerm sig)}
    (f : sig.functionSymbols) (args : Fin (sig.functionArity f) → GroundTerm sig)
    (stepArg : ∀ i : Fin (sig.functionArity f),
      Option { v : GroundTerm sig // Superposition.Rw (rulePred rs) (args i) v })
    (k : ℕ) (hk : k ≤ sig.functionArity f)
    (hnone : findChildArg rs f args stepArg k hk = none) :
    ∀ (i : Fin (sig.functionArity f)), i.1 < k → stepArg i = none := by
  induction k with
  | zero => intro i hi; omega
  | succ k ih =>
      simp only [findChildArg] at hnone
      cases hstep : stepArg ⟨k, hk⟩ with
      | some v => simp [hstep] at hnone
      | none =>
          simp only [hstep] at hnone
          intro i hi
          by_cases hik : i.1 = k
          · have : i = ⟨k, hk⟩ := Fin.ext hik
            rw [this]; exact hstep
          · exact ih (Nat.le_of_succ_le hk) hnone i (by omega)

omit [WellFoundedLT (GroundTerm sig)] [Superposition.GroundSimplification sig] in
/-- Completeness of `stepOneRules`: returning `none` certifies full irreducibility. -/
theorem stepOneRules_none_irreducible (rs : List (GroundTerm sig × GroundTerm sig)) :
    ∀ u : GroundTerm sig, stepOneRules rs u = none →
      ∀ v, ¬ Superposition.Rw (rulePred rs) u v := by
  intro u
  induction u with
  | const c =>
      intro hnone v ⟨ctx, l, r, hmem, hfill, _⟩
      cases ctx with
      | hole =>
          simp only [Superposition.Ctx.fill] at hfill
          unfold stepOneRules at hnone
          cases hfind : rs.find? (fun p => decide (p.1 = .const c)) with
          | none =>
              have hnot := List.find?_eq_none.mp hfind (l, r) hmem
              simp [hfill.symm] at hnot
          | some p =>
              have hp_mem := List.mem_of_find?_eq_some hfind
              have hp_dec := List.find?_some hfind
              have hp_eq : p.1 = .const c := of_decide_eq_true hp_dec
              simp [hfind, hp_eq, hp_mem] at hnone
      | app _ _ _ _ => simp [Superposition.Ctx.fill] at hfill
  | app f args ih =>
      intro hnone v ⟨ctx, l, r, hmem, hfill, _⟩
      cases ctx with
      | hole =>
          simp only [Superposition.Ctx.fill] at hfill
          unfold stepOneRules at hnone
          cases hfind : rs.find? (fun p => decide (p.1 = .app f args)) with
          | none =>
              have hnot := List.find?_eq_none.mp hfind (l, r) hmem
              simp [hfill.symm] at hnot
          | some p =>
              have hp_mem := List.mem_of_find?_eq_some hfind
              have hp_dec := List.find?_some hfind
              have hp_eq : p.1 = .app f args := of_decide_eq_true hp_dec
              simp [hfind, hp_eq, hp_mem] at hnone
      | app g gargs pos inner =>
          simp only [Superposition.Ctx.fill] at hfill
          obtain ⟨rfl, hargs⟩ := GroundTerm.app.inj hfill
          have heq := eq_of_heq hargs
          have hpos : args pos = inner.fill l := by
            have := congrFun heq pos
            simpa [Function.update_self] using this
          unfold stepOneRules at hnone
          cases hfind : rs.find? (fun p => decide (p.1 = .app f args)) with
          | some p =>
              have hp_mem := List.mem_of_find?_eq_some hfind
              have hp_dec := List.find?_some hfind
              have hp_eq : p.1 = .app f args := of_decide_eq_true hp_dec
              simp [hfind, hp_eq, hp_mem] at hnone
          | none =>
              simp only [hfind] at hnone
              have hchild_none := findChildArg_none_imp f args (fun i => stepOneRules rs (args i))
                (sig.functionArity f) le_rfl hnone pos pos.2
              exact ih pos hchild_none (inner.fill r) ⟨inner, l, r, hmem, hpos, rfl⟩

/-- Computable normalization to normal form under a decreasing finite rule list `rs`. -/
def nfRules (rs : List (GroundTerm sig × GroundTerm sig))
    (hdec : ∀ l r, rulePred rs l r → r < l) (u : GroundTerm sig) :
    { w : GroundTerm sig // ReflTransGen (Superposition.Rw (rulePred rs)) u w ∧
        ∀ v, ¬ Superposition.Rw (rulePred rs) w v } :=
  wellFounded_lt.fix
    (C := fun x => { w : GroundTerm sig // ReflTransGen (Superposition.Rw (rulePred rs)) x w ∧
        ∀ v, ¬ Superposition.Rw (rulePred rs) w v })
    (fun x rec =>
      match h : stepOneRules rs x with
      | none => ⟨x, .refl, stepOneRules_none_irreducible rs x h⟩
      | some ⟨y, hxy⟩ =>
          let ⟨w, hyw, hirr⟩ := rec y (hxy.lt hdec)
          ⟨w, .head hxy hyw, hirr⟩)
    u

/-- Exact decidability of `Joins (rulePred rs) s t` for any left-reduced, decreasing
    finite rule list `rs`. -/
theorem joins_rulePred_iff_nf_eq (rs : List (GroundTerm sig × GroundTerm sig))
    (hlr : Superposition.LeftReduced (rulePred rs))
    (hdec : ∀ l r, rulePred rs l r → r < l) (s t : GroundTerm sig) :
    Superposition.Joins (rulePred rs) s t ↔ (nfRules rs hdec s).1 = (nfRules rs hdec t).1 := by
  have hconf := Superposition.confluent hlr hdec
  have hnf_s := (nfRules rs hdec s).2
  have hnf_t := (nfRules rs hdec t).2
  constructor
  · intro ⟨w, hsw, htw⟩
    obtain ⟨z₁, h1, h2⟩ := hconf s w _ hsw hnf_s.1
    have hnf1 : (nfRules rs hdec s).1 = z₁ := by
      rcases h2.cases_head with heq | ⟨v, hv, _⟩
      · exact heq
      · exact (hnf_s.2 v hv).elim
    subst hnf1
    obtain ⟨z₂, h3, h4⟩ := hconf t _ _ (htw.trans h1) hnf_t.1
    have hz1 : (nfRules rs hdec s).1 = z₂ := by
      rcases h3.cases_head with heq | ⟨v, hv, _⟩
      · exact heq
      · exact (hnf_s.2 v hv).elim
    have hz2 : (nfRules rs hdec t).1 = z₂ := by
      rcases h4.cases_head with heq | ⟨v, hv, _⟩
      · exact heq
      · exact (hnf_t.2 v hv).elim
    exact hz1.trans hz2.symm
  · intro heq
    exact ⟨(nfRules rs hdec s).1, hnf_s.1, heq ▸ hnf_t.1⟩

/-- Computable truth test for a single ground literal in `Joins (rulePred rs)`. -/
def litHoldsDec (rs : List (GroundTerm sig × GroundTerm sig))
    (hdec : ∀ l r, rulePred rs l r → r < l) (L : Superposition.Lit (GroundTerm sig)) : Bool :=
  let eq := decide ((nfRules rs hdec L.lhs).1 = (nfRules rs hdec L.rhs).1)
  if L.negative then !eq else eq

theorem litHoldsDec_iff (rs : List (GroundTerm sig × GroundTerm sig))
    (hlr : Superposition.LeftReduced (rulePred rs))
    (hdec : ∀ l r, rulePred rs l r → r < l) (L : Superposition.Lit (GroundTerm sig)) :
    litHoldsDec rs hdec L = true ↔ L.Holds (Superposition.Joins (rulePred rs)) := by
  unfold litHoldsDec Superposition.Lit.Holds
  rw [joins_rulePred_iff_nf_eq rs hlr hdec]
  cases L.negative <;> simp

/-- Computable truth test for a ground clause (as a list of literals) in `Joins (rulePred rs)`. -/
def clauseHoldsDec (rs : List (GroundTerm sig × GroundTerm sig))
    (hdec : ∀ l r, rulePred rs l r → r < l) (C : List (Superposition.Lit (GroundTerm sig))) : Bool :=
  C.any (litHoldsDec rs hdec)

theorem clauseHoldsDec_iff (rs : List (GroundTerm sig × GroundTerm sig))
    (hlr : Superposition.LeftReduced (rulePred rs))
    (hdec : ∀ l r, rulePred rs l r → r < l) (C : List (Superposition.Lit (GroundTerm sig))) :
    clauseHoldsDec rs hdec C = true ↔
      Superposition.Models (Superposition.Joins (rulePred rs)) (C : Multiset _) := by
  simp only [clauseHoldsDec, List.any_eq_true, Superposition.Models, Multiset.mem_coe]
  constructor
  · rintro ⟨L, hL, hdecL⟩
    exact ⟨L, hL, (litHoldsDec_iff rs hlr hdec L).mp hdecL⟩
  · rintro ⟨L, hL, hholdL⟩
    exact ⟨L, hL, (litHoldsDec_iff rs hlr hdec L).mpr hholdL⟩

/-- Check whether `C` has a strictly maximal positive decreasing literal `s ≈ t` (`t < s`),
    and if so return `some (L, rest)` with `L = Lit.pos s t` and `rest = C.erase L`. -/
def strictMaxPosLit (C : List (Superposition.Lit (GroundTerm sig))) :
    Option (Superposition.Lit (GroundTerm sig) × List (Superposition.Lit (GroundTerm sig))) :=
  match C with
  | [] => none
  | hd :: tl =>
      let m := tl.foldl max hd
      let rest := C.erase m
      if !m.negative && decide (m.rhs < m.lhs) && rest.all (fun M => decide (M < m)) then
        some (m, rest)
      else
        none

private theorem foldl_max_mem {α : Type*} [LinearOrder α] (hd : α) (tl : List α) :
    tl.foldl max hd ∈ hd :: tl := by
  induction tl generalizing hd with
  | nil => simp
  | cons a rest ih =>
      simp only [List.foldl_cons]
      have h := ih (max hd a)
      rcases List.mem_cons.mp h with heq | hmem
      · rw [heq]
        rcases le_total hd a with hle | hle
        · rw [max_eq_right hle]; exact List.mem_cons_of_mem _ List.mem_cons_self
        · rw [max_eq_left hle]; exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hmem)

private theorem foldl_max_ge {α : Type*} [LinearOrder α] (hd : α) (tl : List α) :
    ∀ x ∈ hd :: tl, x ≤ tl.foldl max hd := by
  induction tl generalizing hd with
  | nil => intro x hx; simp at hx; subst hx; exact le_rfl
  | cons a rest ih =>
      intro x hx
      simp only [List.foldl_cons]
      rcases List.mem_cons.mp hx with hxhd | hx'
      · subst hxhd
        exact (le_max_left x a).trans (ih (max x a) (max x a) List.mem_cons_self)
      · rcases List.mem_cons.mp hx' with hxa | hx''
        · subst hxa
          exact (le_max_right hd x).trans (ih (max hd x) (max hd x) List.mem_cons_self)
        · exact ih (max hd a) x (List.mem_cons_of_mem _ hx'')

omit [WellFoundedLT (GroundTerm sig)] [Superposition.GroundSimplification sig] in
theorem strictMaxPosLit_some_spec {C : List (Superposition.Lit (GroundTerm sig))}
    {m : Superposition.Lit (GroundTerm sig)} {rest : List (Superposition.Lit (GroundTerm sig))}
    (h : strictMaxPosLit C = some (m, rest)) :
    m ∈ C ∧ rest = C.erase m ∧ m.negative = false ∧ m.rhs < m.lhs ∧
      ∀ M ∈ (Multiset.ofList C).erase m, M < m := by
  cases C with
  | nil => simp [strictMaxPosLit] at h
  | cons hd tl =>
      simp only [strictMaxPosLit] at h
      split at h
      · rename_i hcond
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj h)
        simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq, List.all_eq_true] at hcond
        refine ⟨foldl_max_mem hd tl, rfl, hcond.1.1, hcond.1.2, ?_⟩
        intro M hM
        have hM' : M ∈ (hd :: tl).erase (tl.foldl max hd) := by
          simpa [Multiset.coe_erase] using hM
        exact hcond.2 M hM'
      · cases h

omit [WellFoundedLT (GroundTerm sig)] [Superposition.GroundSimplification sig] in
theorem strictMaxPosLit_none_of_produces {R : GroundTerm sig → GroundTerm sig → Prop}
    {C : List (Superposition.Lit (GroundTerm sig))} {s t : GroundTerm sig}
    (hp : Superposition.Produces R (Multiset.ofList C) s t) :
    strictMaxPosLit C = some (Superposition.Lit.pos s t hp.decreasing.le,
      C.erase (Superposition.Lit.pos s t hp.decreasing.le)) := by
  cases C with
  | nil =>
      have hmem := hp.mem
      exact absurd hmem (by simp)
  | cons hd tl =>
      set L := Superposition.Lit.pos s t hp.decreasing.le
      have hLmem : L ∈ hd :: tl := Multiset.mem_coe.mp hp.mem
      have hmax_le : (tl.foldl max hd) ≤ L := hp.max _ (Multiset.mem_coe.mpr (foldl_max_mem hd tl))
      have hle_max : L ≤ tl.foldl max hd := foldl_max_ge hd tl L hLmem
      have heq : tl.foldl max hd = L := le_antisymm hmax_le hle_max
      have hall : ∀ M ∈ (hd :: tl).erase L, M < L := by
        intro M hM
        exact hp.strict M (by simpa [Multiset.coe_erase] using hM)
      simp only [strictMaxPosLit, heq, L, Superposition.Lit.pos]
      have hcond : (!false && decide (t < s) &&
          ((hd :: tl).erase ⟨s, false, t, hp.decreasing.le⟩).all
            (fun M => decide (M < ⟨s, false, t, hp.decreasing.le⟩))) = true := by
        simp only [Bool.not_false, Bool.true_and, Bool.and_eq_true, decide_eq_true_eq,
          List.all_eq_true]
        exact ⟨hp.decreasing, hall⟩
      simp only [hcond, ↓reduceIte]

/-- State carried across the sorted clause fold of `buildCandidateRules`. -/
structure CandidateBuildState (sig : LPSignature) [LinearOrder (GroundTerm sig)]
    [WellFoundedLT (GroundTerm sig)] [Superposition.GroundSimplification sig]
    (pref : List (List (Superposition.Lit (GroundTerm sig)))) where
  rs : List (GroundTerm sig × GroundTerm sig)
  spec : ∀ l r, rulePred rs l r ↔
    Superposition.candidate {D | D ∈ pref.map Multiset.ofList} l r

def clauseSetOf (cs : List (List (Superposition.Lit (GroundTerm sig)))) :
    Set (Superposition.Clause (GroundTerm sig)) :=
  {D | D ∈ cs.map Multiset.ofList}

/-- Extending a `ClauseLT`-ordered prefix `pref` by one strictly larger clause `C` preserves
    all rules produced by clauses in `pref` and decides in finite time whether `C` produces a rule! -/
def stepCandidateState
    (pref : List (List (Superposition.Lit (GroundTerm sig))))
    (st : CandidateBuildState sig pref)
    (C : List (Superposition.Lit (GroundTerm sig)))
    (hgt : ∀ D ∈ pref, Superposition.ClauseLT (Multiset.ofList D) (Multiset.ofList C)) :
    CandidateBuildState sig (pref ++ [C]) := by
  let Npref : Set (Superposition.Clause (GroundTerm sig)) := {D | D ∈ pref.map Multiset.ofList}
  let Nnext : Set (Superposition.Clause (GroundTerm sig)) := {D | D ∈ (pref ++ [C]).map Multiset.ofList}
  have hpref_sub : ∀ D, D ∈ Npref → D ∈ Nnext := by
    intro D hD
    change D ∈ (pref ++ [C]).map Multiset.ofList
    rw [List.map_append, List.mem_append]
    exact Or.inl hD
  have hC_in_next : Multiset.ofList C ∈ Nnext := by
    change Multiset.ofList C ∈ (pref ++ [C]).map Multiset.ofList
    rw [List.map_append, List.mem_append]
    exact Or.inr (by simp)
  have hnext_cases : ∀ D, D ∈ Nnext → D ∈ Npref ∨ D = Multiset.ofList C := by
    intro D hD
    change D ∈ (pref ++ [C]).map Multiset.ofList at hD
    rw [List.map_append, List.mem_append] at hD
    rcases hD with h1 | h2
    · exact Or.inl h1
    · simp only [List.map_cons, List.map_nil, List.mem_singleton] at h2
      exact Or.inr h2
  have hpref_lt : ∀ D, D ∈ Npref → Superposition.ClauseLT D (Multiset.ofList C) := by
    intro D hD
    change D ∈ pref.map Multiset.ofList at hD
    obtain ⟨D', hD'm, rfl⟩ := List.mem_map.mp hD
    exact hgt D' hD'm
  have hdec : ∀ l r, rulePred st.rs l r → r < l := fun l r h =>
    Superposition.candidate_decreasing ((st.spec l r).mp h)
  have hlr : Superposition.LeftReduced (rulePred st.rs) := by
    have heq : rulePred st.rs = Superposition.candidate Npref :=
      funext fun l => funext fun r => propext (st.spec l r)
    rw [heq]; exact Superposition.candidate_leftReduced
  have hbelow_le : ∀ E : Superposition.Clause (GroundTerm sig),
      (E = Multiset.ofList C ∨ Superposition.ClauseLT E (Multiset.ofList C)) →
      Superposition.below {D | D ∈ (pref ++ [C]).map Multiset.ofList} E =
      Superposition.below {D | D ∈ pref.map Multiset.ofList} E := by
    intro E
    refine Superposition.clauseLT_wf.induction
      (C := fun E => (E = Multiset.ofList C ∨ Superposition.ClauseLT E (Multiset.ofList C)) →
        Superposition.below {D | D ∈ (pref ++ [C]).map Multiset.ofList} E =
        Superposition.below {D | D ∈ pref.map Multiset.ofList} E) E ?_
    intro E ih hEC
    funext l r; apply propext
    rw [Superposition.below_iff, Superposition.below_iff]
    constructor
    · rintro ⟨D, hDN, hlt, hp⟩
      have hD_lt_C : Superposition.ClauseLT D (Multiset.ofList C) := by
        rcases hEC with rfl | hltE
        · exact hlt
        · exact Superposition.clauseLT_trans hlt hltE
      have hD_pref : D ∈ Npref := by
        rcases hnext_cases D hDN with h1 | rfl
        · exact h1
        · exact absurd hD_lt_C (Superposition.clauseLT_irrefl _)
      refine ⟨D, hD_pref, hlt, ?_⟩
      rwa [← ih D hlt (Or.inr hD_lt_C)]
    · rintro ⟨D, hDN, hlt, hp⟩
      have hD_lt_C : Superposition.ClauseLT D (Multiset.ofList C) := by
        rcases hEC with rfl | hltE
        · exact hlt
        · exact Superposition.clauseLT_trans hlt hltE
      refine ⟨D, hpref_sub D hDN, hlt, ?_⟩
      rwa [ih D hlt (Or.inr hD_lt_C)]
  have hbelow_C : Superposition.below {D | D ∈ (pref ++ [C]).map Multiset.ofList} (Multiset.ofList C) =
      rulePred st.rs := by
    rw [hbelow_le (Multiset.ofList C) (Or.inl rfl)]
    funext l r; apply propext
    rw [st.spec l r, Superposition.below_iff]
    constructor
    · rintro ⟨D, hD, _, hp⟩; exact ⟨D, hD, hp⟩
    · rintro ⟨D, hD, hp⟩; exact ⟨D, hD, hpref_lt D hD, hp⟩
  have hkeep : (∀ l r, ¬ Superposition.Produces (rulePred st.rs) (Multiset.ofList C) l r) →
      CandidateBuildState sig (pref ++ [C]) := by
    intro hnoProd
    refine ⟨st.rs, fun l r => ?_⟩
    rw [st.spec l r]
    constructor
    · rintro ⟨D, hD, hp⟩
      exact ⟨D, hpref_sub D hD, by rwa [hbelow_le D (Or.inr (hpref_lt D hD))]⟩
    · rintro ⟨D, hD, hp⟩
      rcases hnext_cases D hD with hDp | rfl
      · exact ⟨D, hDp, by rwa [← hbelow_le D (Or.inr (hpref_lt D hDp))]⟩
      · rw [hbelow_C] at hp
        exact absurd hp (hnoProd l r)
  match hmax : strictMaxPosLit C with
  | none =>
      exact hkeep fun l r hp => by
        have hsome := strictMaxPosLit_none_of_produces hp
        rw [hmax] at hsome; cases hsome
  | some (m, rest) =>
      have hspecM := strictMaxPosLit_some_spec hmax
      have hm_eq : m = Superposition.Lit.pos m.lhs m.rhs hspecM.2.2.2.1.le :=
        Superposition.Lit.ext rfl hspecM.2.2.1 rfl
      by_cases hfalse : clauseHoldsDec st.rs hdec C = false
      · cases hstep : stepOneRules st.rs m.lhs with
        | some pair =>
            exact hkeep fun l r hp => by
              have hsome := strictMaxPosLit_none_of_produces hp
              rw [hmax] at hsome
              have hlhs : m.lhs = l := congrArg (fun p => p.1.lhs) (Option.some.inj hsome)
              exact absurd (hlhs ▸ pair.2) (hp.irreducible pair.1)
        | none =>
            have hirr : ∀ v, ¬ Superposition.Rw (rulePred st.rs) m.lhs v :=
              stepOneRules_none_irreducible st.rs m.lhs hstep
            let rs' := (m.lhs, m.rhs) :: st.rs
            have hdec' : ∀ l r, rulePred rs' l r → r < l := by
              intro l r h
              rcases List.mem_cons.mp h with heq | hmem
              · obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq; exact hspecM.2.2.2.1
              · exact hdec l r hmem
            have hlr' : Superposition.LeftReduced (rulePred rs') := by
              have hlt_old : ∀ l' r', rulePred st.rs l' r' → l' < m.lhs := by
                intro l' r' hmem
                obtain ⟨D, hD, hpD⟩ := (st.spec l' r').mp hmem
                have hDlt := hpref_lt D hD
                obtain ⟨M, hMC, hLM⟩ := Superposition.dm_le hDlt hpD.mem
                have hMle : M ≤ m := by
                  by_cases hMeq : M = m
                  · exact hMeq.le
                  · exact (hspecM.2.2.2.2 M ((Multiset.mem_erase_of_ne hMeq).mpr hMC)).le
                have hle : l' ≤ m.lhs := Superposition.Lit.lhs_le_of_le (hLM.trans hMle)
                refine lt_of_le_of_ne hle fun heq => ?_
                subst heq
                exact hirr r' (Superposition.Rw.root hmem)
              refine ⟨?_, ?_⟩
              · intro l r r' h1 h2
                rcases List.mem_cons.mp h1 with h1 | h1 <;>
                rcases List.mem_cons.mp h2 with h2 | h2
                · exact (Prod.mk.inj h1).2.trans (Prod.mk.inj h2).2.symm
                · obtain ⟨rfl, _⟩ := Prod.mk.inj h1
                  exact absurd (hlt_old _ _ h2) (lt_irrefl _)
                · obtain ⟨rfl, _⟩ := Prod.mk.inj h2
                  exact absurd (hlt_old _ _ h1) (lt_irrefl _)
                · exact hlr.unique l r r' h1 h2
              · intro l r l' r' c h1 h2 hfill
                rcases List.mem_cons.mp h1 with h1 | h1 <;>
                rcases List.mem_cons.mp h2 with h2 | h2
                · obtain ⟨rfl, _⟩ := Prod.mk.inj h1
                  obtain ⟨rfl, _⟩ := Prod.mk.inj h2
                  exact c.eq_hole_of_fill_eq hfill
                · obtain ⟨rfl, _⟩ := Prod.mk.inj h1
                  exact absurd ⟨c, l', r', h2, hfill.symm, rfl⟩ (hirr (c.fill r'))
                · obtain ⟨rfl, _⟩ := Prod.mk.inj h2
                  by_contra hprop
                  have hlt1 : m.lhs < l := hfill ▸ c.lt_fill hprop m.lhs
                  exact absurd (hlt_old l r h1) (not_lt.mpr hlt1.le)
                · exact hlr.inner l r l' r' c h1 h2 hfill
            have hpred_eq : rulePred rs' = fun a b => rulePred st.rs a b ∨ (a = m.lhs ∧ b = m.rhs) := by
              funext a b; apply propext
              simp only [rulePred, rs', List.mem_cons, Prod.mk.injEq, or_comm]
            by_cases hrest : clauseHoldsDec rs' hdec' rest = false
            · have hprodC : Superposition.Produces (rulePred st.rs) (Multiset.ofList C) m.lhs m.rhs := by
                refine ⟨hspecM.2.2.2.1, ?_, ?_, ?_, hirr, ?_⟩
                · rw [← hm_eq]; exact Multiset.mem_coe.mpr hspecM.1
                · intro M hM
                  rw [← hm_eq] at hM ⊢
                  exact hspecM.2.2.2.2 M hM
                · intro hmod
                  have ht := (clauseHoldsDec_iff st.rs hlr hdec C).mpr hmod
                  rw [hfalse] at ht; cases ht
                · intro hmod
                  rw [← hpred_eq] at hmod
                  have hrest_eq : Multiset.ofList rest = (Multiset.ofList C).erase
                      (Superposition.Lit.pos m.lhs m.rhs hspecM.2.2.2.1.le) := by
                    rw [← hm_eq]
                    exact (congrArg Multiset.ofList hspecM.2.1).trans (Multiset.coe_erase C m)
                  rw [← hrest_eq] at hmod
                  have ht := (clauseHoldsDec_iff rs' hlr' hdec' rest).mpr hmod
                  rw [hrest] at ht; cases ht
              refine ⟨rs', fun l r => ?_⟩
              constructor
              · intro hmem
                rcases List.mem_cons.mp hmem with heq | hmem
                · obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq
                  exact ⟨Multiset.ofList C, hC_in_next, by rwa [hbelow_C]⟩
                · obtain ⟨D, hD, hpD⟩ := (st.spec l r).mp hmem
                  exact ⟨D, hpref_sub D hD, by rwa [hbelow_le D (Or.inr (hpref_lt D hD))]⟩
              · rintro ⟨D, hD, hpD⟩
                rcases hnext_cases D hD with hDp | rfl
                · exact List.mem_cons_of_mem _ ((st.spec l r).mpr
                    ⟨D, hDp, by rwa [← hbelow_le D (Or.inr (hpref_lt D hDp))]⟩)
                · rw [hbelow_C] at hpD
                  obtain ⟨rfl, rfl⟩ := hpD.unique hprodC
                  exact List.mem_cons_self
            · exact hkeep fun l r hpD => by
                have hsome := strictMaxPosLit_none_of_produces hpD
                rw [hmax] at hsome
                have hml : m = Superposition.Lit.pos l r hpD.decreasing.le :=
                  (Prod.mk.inj (Option.some.inj hsome)).1
                have hl_eq : m.lhs = l := congrArg Superposition.Lit.lhs hml
                have hr_eq : m.rhs = r := congrArg Superposition.Lit.rhs hml
                subst hl_eq; subst hr_eq
                have hrest_true : clauseHoldsDec rs' hdec' rest = true :=
                  Bool.eq_true_of_not_eq_false hrest
                have hmod := (clauseHoldsDec_iff rs' hlr' hdec' rest).mp hrest_true
                have hrest_eq : Multiset.ofList rest = (Multiset.ofList C).erase
                    (Superposition.Lit.pos m.lhs m.rhs hpD.decreasing.le) := by
                  rw [hspecM.2.1, ← hml]; exact Multiset.coe_erase C m
                rw [hpred_eq, hrest_eq] at hmod
                exact absurd hmod hpD.rest
      · exact hkeep fun l r hpD => by
          have htrue : clauseHoldsDec st.rs hdec C = true :=
            Bool.eq_true_of_not_eq_false hfalse
          exact absurd ((clauseHoldsDec_iff st.rs hlr hdec C).mp htrue) hpD.falseIn

/-- Strictly increasing clause list predicate under `Superposition.ClauseLT`. -/
def StrictlySortedClauses (cs : List (List (Superposition.Lit (GroundTerm sig)))) : Prop :=
  cs.Pairwise (fun C D => Superposition.ClauseLT (Multiset.ofList C) (Multiset.ofList D))

def buildCandidateAux
    (pref : List (List (Superposition.Lit (GroundTerm sig))))
    (st : CandidateBuildState sig pref) :
    (rem : List (List (Superposition.Lit (GroundTerm sig)))) →
    (∀ D ∈ pref, ∀ C ∈ rem, Superposition.ClauseLT (Multiset.ofList D) (Multiset.ofList C)) →
    StrictlySortedClauses rem →
    CandidateBuildState sig (pref ++ rem)
  | [], _, _ => by simpa using st
  | C :: rest, hcross, hsort => by
      have hgt : ∀ D ∈ pref, Superposition.ClauseLT (Multiset.ofList D) (Multiset.ofList C) :=
        fun D hD => hcross D hD C List.mem_cons_self
      let st' := stepCandidateState pref st C hgt
      have hC_rest : ∀ E ∈ rest, Superposition.ClauseLT (Multiset.ofList C) (Multiset.ofList E) :=
        (List.pairwise_cons.mp hsort).1
      have hsort_rest : StrictlySortedClauses rest :=
        (List.pairwise_cons.mp hsort).2
      have hcross' : ∀ D ∈ pref ++ [C], ∀ E ∈ rest,
          Superposition.ClauseLT (Multiset.ofList D) (Multiset.ofList E) := by
        intro D hD E hE
        rcases List.mem_append.mp hD with hDp | hDC
        · exact hcross D hDp E (List.mem_cons_of_mem _ hE)
        · simp only [List.mem_singleton] at hDC; subst hDC
          exact hC_rest E hE
      have heq : (pref ++ [C]) ++ rest = pref ++ (C :: rest) := by simp
      rw [← heq]
      exact buildCandidateAux (pref ++ [C]) st' rest hcross' hsort_rest

/-- **Executable Candidate-Rule Builder** on any `ClauseLT`-strictly-sorted finite list of ground clauses. -/
def buildCandidateRules (cs : List (List (Superposition.Lit (GroundTerm sig))))
    (hsort : StrictlySortedClauses cs) : CandidateBuildState sig cs :=
  buildCandidateAux [] ⟨[], fun _ _ => ⟨by simp [rulePred], by rintro ⟨_, h, _⟩; simp at h⟩⟩
    cs (fun _ h => by simp at h) hsort

/-- **Executable Evaluator for Truncated Canonical Candidate Models**:
    Given any ground clause set `N`, ground query `s, t`, and a computable finite sorted list
    `cs` enumerating `truncClauses N (max s t)`, `evalCandidateTrunc` decides
    `(Superposition.candidateModel N).rel s t`! -/
def evalCandidateTrunc (cs : List (List (Superposition.Lit (GroundTerm sig))))
    (hsort : StrictlySortedClauses cs) (s t : GroundTerm sig) : Bool :=
  let st := buildCandidateRules cs hsort
  let hdec : ∀ l r, rulePred st.rs l r → r < l := fun l r h =>
    Superposition.candidate_decreasing ((st.spec l r).mp h)
  decide ((nfRules st.rs hdec s).1 = (nfRules st.rs hdec t).1)

/-- **Sharp Positive Converse Theorem (`evalCandidateTrunc_iff`)**:
    Whenever `cs` is a `ClauseLT`-sorted finite list enumerating `truncClauses N (max s t)`,
    the executable procedure `evalCandidateTrunc cs hsort s t` decides the full
    Bachmair–Ganzinger canonical candidate model `(Superposition.candidateModel N).rel s t`! -/
theorem evalCandidateTrunc_iff (N : Set (Superposition.Clause (GroundTerm sig)))
    (s t : GroundTerm sig) (cs : List (List (Superposition.Lit (GroundTerm sig))))
    (hsort : StrictlySortedClauses cs)
    (hcov : ∀ C, C ∈ truncClauses N (max s t) ↔ C ∈ cs.map Multiset.ofList) :
    evalCandidateTrunc cs hsort s t = true ↔ (Superposition.candidateModel N).rel s t := by
  have hset_eq : truncClauses N (max s t) = {D | D ∈ cs.map Multiset.ofList} :=
    Set.ext hcov
  rw [candidateModel_trunc_eq N (max s t) (le_max_left s t) (le_max_right s t), hset_eq,
      Superposition.candidateModel_rel]
  unfold evalCandidateTrunc
  dsimp only
  set st := buildCandidateRules cs hsort
  have hdec : ∀ l r, rulePred st.rs l r → r < l := fun l r h =>
    Superposition.candidate_decreasing ((st.spec l r).mp h)
  have hpred : rulePred st.rs = Superposition.candidate {D | D ∈ cs.map Multiset.ofList} :=
    funext fun l => funext fun r => propext (st.spec l r)
  have hlr : Superposition.LeftReduced (rulePred st.rs) := by
    rw [hpred]; exact Superposition.candidate_leftReduced
  rw [decide_eq_true_eq, ← joins_rulePred_iff_nf_eq st.rs hlr hdec s t, hpred]

/-- A supplied covering enumeration suffices to compute equality in
the candidate. Saturation and absence of the empty clause give a model. -/
theorem saturated_model_of_truncated_enumeration
    (N : Set (Superposition.Clause (GroundTerm sig)))
    (hsat : Superposition.Saturated N) (hnoEmpty : (0 : Superposition.Clause (GroundTerm sig)) ∉ N)
    (enum : GroundTerm sig → List (List (Superposition.Lit (GroundTerm sig))))
    (hsort : ∀ m, StrictlySortedClauses (enum m))
    (hcov : ∀ m C, C ∈ truncClauses N m ↔ C ∈ (enum m).map Multiset.ofList) :
    let eval : GroundTerm sig → GroundTerm sig → Bool :=
      fun s t => evalCandidateTrunc (enum (max s t)) (hsort (max s t)) s t
    (∀ s t, eval s t = true ↔ (Superposition.candidateModel N).rel s t) ∧
    (∀ C ∈ N, Superposition.Models (fun s t => eval s t = true) C) := by
  intro eval
  have heq : ∀ s t, eval s t = true ↔ (Superposition.candidateModel N).rel s t := fun s t =>
    evalCandidateTrunc_iff N s t (enum (max s t)) (hsort (max s t)) (hcov (max s t))
  refine ⟨heq, fun C hCN => ?_⟩
  have hmod := Superposition.candidate_models hsat hnoEmpty C hCN
  have hrel : (fun s t => eval s t = true) = Superposition.Joins (Superposition.candidate N) :=
    funext fun s => funext fun t => propext (heq s t)
  rwa [hrel]

end ExecutableCandidateBuilder

end OmegaOrderCandidate

/-! ==========================================================================
    PART 2: ORDERED RESOLUTION ON GROUND MACHINE CLAUSES
    ========================================================================== -/

section MinskyOrderedResolutionImpossibility

/-! ### 2.1. Two-Counter Minsky Machines -/

/-- Instruction set of a deterministic 2-counter Minsky register machine with `numStates` states. -/
inductive MinskyInst (numStates : ℕ) where
  | halt : MinskyInst numStates
  | inc1 (next : Fin numStates) : MinskyInst numStates
  | inc2 (next : Fin numStates) : MinskyInst numStates
  | dec1 (nonzeroNext zeroNext : Fin numStates) : MinskyInst numStates
  | dec2 (nonzeroNext zeroNext : Fin numStates) : MinskyInst numStates

/-- A finite 2-counter Minsky machine. -/
structure MinskyMachine where
  numStates : ℕ
  prog : Fin numStates → MinskyInst numStates

/-- A machine configuration `(q, r1, r2)`. -/
abbrev MinskyConfig (M : MinskyMachine) := Fin M.numStates × ℕ × ℕ

/-- One deterministic transition step of a Minsky machine. -/
inductive MinskyStep (M : MinskyMachine) : MinskyConfig M → MinskyConfig M → Prop where
  | inc1 {q q' r1 r2} : M.prog q = .inc1 q' → MinskyStep M (q, r1, r2) (q', r1 + 1, r2)
  | inc2 {q q' r1 r2} : M.prog q = .inc2 q' → MinskyStep M (q, r1, r2) (q', r1, r2 + 1)
  | dec1_pos {q q' qz r1 r2} : M.prog q = .dec1 q' qz → MinskyStep M (q, r1 + 1, r2) (q', r1, r2)
  | dec1_zero {q q' qz r2} : M.prog q = .dec1 q' qz → MinskyStep M (q, 0, r2) (qz, 0, r2)
  | dec2_pos {q q' qz r1 r2} : M.prog q = .dec2 q' qz → MinskyStep M (q, r1, r2 + 1) (q', r1, r2)
  | dec2_zero {q q' qz r1} : M.prog q = .dec2 q' qz → MinskyStep M (q, r1, 0) (qz, r1, 0)

/-- `MinskyHaltsIn k M cfg` holds iff `M` reaches a `.halt` state from `cfg` in `k` steps. -/
def MinskyHaltsIn (M : MinskyMachine) : ℕ → MinskyConfig M → Prop
  | 0, (q, _, _) => M.prog q = .halt
  | k + 1, cfg => ∃ cfg', MinskyStep M cfg cfg' ∧ MinskyHaltsIn M k cfg'

/-- `MinskyHalts M cfg` holds iff `M` halts from `cfg` in some finite number of steps. -/
def MinskyHalts (M : MinskyMachine) (cfg : MinskyConfig M) : Prop :=
  ∃ k, MinskyHaltsIn M k cfg

/-! ### 2.2. Ground Ordered Resolution & Its Bachmair–Ganzinger Candidate Model -/

/-- A ground literal over an ordered atom type `Atom` (strictly separating `Term` from `Atom`,
    as in standard first-order ordered resolution). -/
structure ResLit (Atom : Type*) where
  atom : Atom
  neg : Bool
  deriving DecidableEq

/-- Literal order: compare atoms first; on equal atoms, positive `<` negative. -/
def ResLit.lt {Atom : Type*} [LinearOrder Atom] (L K : ResLit Atom) : Prop :=
  L.atom < K.atom ∨ (L.atom = K.atom ∧ L.neg = false ∧ K.neg = true)

/-- A ground clause is a list of literals. -/
abbrev ResClause (Atom : Type*) := List (ResLit Atom)

/-- Truth of a ground literal in a Herbrand interpretation `I : Set Atom`. -/
def ResLit.holds {Atom : Type*} (I : Set Atom) (L : ResLit Atom) : Prop :=
  if L.neg then L.atom ∉ I else L.atom ∈ I

/-- Truth of a ground clause in `I`. -/
def ResClause.holds {Atom : Type*} (I : Set Atom) (C : ResClause Atom) : Prop :=
  ∃ L ∈ C, L.holds I

/-- A clause `C` has strictly maximal positive literal `A`:
    `⟨A, false⟩ ∈ C` and every other literal in `C` has atom strictly smaller than `A`. -/
def HasStrictMaxPos {Atom : Type*} [LinearOrder Atom] (C : ResClause Atom) (A : Atom) : Prop :=
  ⟨A, false⟩ ∈ C ∧ ∀ L ∈ C, L ≠ ⟨A, false⟩ → L.atom < A

/-- A clause set `N` is **strictly head-maximal Horn** if every clause in `N` has no duplicate
    literals, has a unique positive literal which is strictly maximal in the atom order, and
    every other literal is negative with strictly smaller atom. Under ordered resolution with
    no negative selection, zero resolution and zero factoring inferences are enabled! -/
def StrictlyHeadMaximalHorn {Atom : Type*} [LinearOrder Atom] (N : Set (ResClause Atom)) : Prop :=
  ∀ C ∈ N, C.Nodup ∧ ∃ A : Atom,
    HasStrictMaxPos C A ∧ ∀ L ∈ C, L ≠ ⟨A, false⟩ → L.neg = true

/-- **Bachmair–Ganzinger Ground Ordered Resolution Saturation** (no negative selection):
    every ordered resolution between a strictly maximal positive literal and a maximal negative
    literal has a redundant conclusion, and no clause has a duplicate maximal positive literal
    requiring factoring. -/
def OrdResSaturated {Atom : Type*} [LinearOrder Atom] [DecidableEq Atom]
    (N : Set (ResClause Atom)) : Prop :=
  (∀ C ∈ N, ∀ D ∈ N, ∀ A,
    HasStrictMaxPos C A →
    (⟨A, true⟩ ∈ D ∧ ∀ L ∈ D, L.atom ≤ A) →
    ∃ R ∈ N, ∀ I : Set Atom, ResClause.holds I R →
      ResClause.holds I (C.filter (· ≠ ⟨A, false⟩) ++ D.filter (· ≠ ⟨A, true⟩))) ∧
  (∀ C ∈ N, ∀ A, ⟨A, false⟩ ∈ C → (∀ L ∈ C, L.atom ≤ A) →
    (C.count ⟨A, false⟩ ≥ 2) → False)

/-- **Unconditional Saturation Theorem**: Every strictly head-maximal Horn clause set is
    saturated under ordered resolution (vacuously: zero maximal negative literals and
    no duplicate positive literal per clause). -/
theorem ordResSaturated_of_strictlyHeadMaximalHorn {Atom : Type*} [LinearOrder Atom]
    [DecidableEq Atom] {N : Set (ResClause Atom)} (h : StrictlyHeadMaximalHorn N) :
    OrdResSaturated N := by
  constructor
  · intro C _ D hDN A _ ⟨hneg, hmaxD⟩
    obtain ⟨_, B, ⟨hBmem, hBstrict⟩, _⟩ := h D hDN
    have hBle : B ≤ A := hmaxD ⟨B, false⟩ hBmem
    have hAne : (⟨A, true⟩ : ResLit Atom) ≠ ⟨B, false⟩ := by intro heq; cases heq
    have hAlt : A < B := hBstrict ⟨A, true⟩ hneg hAne
    exact absurd (lt_of_lt_of_le hAlt hBle) (lt_irrefl A)
  · intro C hCN A _ _ hcnt
    obtain ⟨hnodup, _⟩ := h C hCN
    have hle : C.count ⟨A, false⟩ ≤ 1 := List.nodup_iff_count_le_one.mp hnodup ⟨A, false⟩
    omega

/-- **Bachmair–Ganzinger Candidate Model** for ground ordered resolution, defined by
    well-founded recursion on `[WellFoundedLT Atom]`. -/
noncomputable def ordResCandidatePred {Atom : Type*} [LinearOrder Atom] [WellFoundedLT Atom]
    (N : Set (ResClause Atom)) : Atom → Prop :=
  wellFounded_lt.fix fun A rec =>
    ∃ C ∈ N, HasStrictMaxPos C A ∧
      ∀ L ∈ C, L ≠ ⟨A, false⟩ → ¬ L.holds { B | ∃ h : B < A, rec B h }

/-- The canonical Bachmair–Ganzinger candidate interpretation as a set of true ground atoms. -/
def OrdResCandidate {Atom : Type*} [LinearOrder Atom] [WellFoundedLT Atom]
    (N : Set (ResClause Atom)) : Set Atom :=
  { A | ordResCandidatePred N A }

theorem mem_ordResCandidate_iff {Atom : Type*} [LinearOrder Atom] [WellFoundedLT Atom]
    (N : Set (ResClause Atom)) (A : Atom) :
    A ∈ OrdResCandidate N ↔
      ∃ C ∈ N, HasStrictMaxPos C A ∧
        ∀ L ∈ C, L ≠ ⟨A, false⟩ → ¬ L.holds { B | B < A ∧ B ∈ OrdResCandidate N } := by
  change ordResCandidatePred N A ↔ _
  conv_lhs => unfold ordResCandidatePred; rw [WellFounded.fix_eq]
  change (∃ C ∈ N, HasStrictMaxPos C A ∧
    ∀ L ∈ C, L ≠ ⟨A, false⟩ → ¬ L.holds { B | ∃ (_ : B < A), ordResCandidatePred N B }) ↔ _
  have hset : {B | ∃ (_ : B < A), ordResCandidatePred N B} = {B | B < A ∧ B ∈ OrdResCandidate N} := by
    ext B; simp [OrdResCandidate]
  rw [hset]

/-- For a strictly head-maximal Horn clause set `N`, `A ∈ OrdResCandidate N` iff some clause
    in `N` has head `A` and all its negative body atoms are already in `OrdResCandidate N`. -/
theorem mem_ordResCandidate_horn_iff {Atom : Type*} [LinearOrder Atom] [WellFoundedLT Atom]
    {N : Set (ResClause Atom)} (hhorn : StrictlyHeadMaximalHorn N) (A : Atom) :
    A ∈ OrdResCandidate N ↔
      ∃ C ∈ N, HasStrictMaxPos C A ∧
        ∀ L ∈ C, L ≠ ⟨A, false⟩ → L.atom ∈ OrdResCandidate N := by
  rw [mem_ordResCandidate_iff]
  constructor
  · rintro ⟨C, hCN, hmax, hbody⟩
    obtain ⟨_, B, hBmax, hBneg⟩ := hhorn C hCN
    have hAB : A = B := by
      have h1 : B ≤ A := by
        by_cases heq : (⟨B, false⟩ : ResLit Atom) = ⟨A, false⟩
        · exact (ResLit.mk.inj heq).1.le
        · exact (hmax.2 ⟨B, false⟩ hBmax.1 heq).le
      have h2 : A ≤ B := by
        by_cases heq : (⟨A, false⟩ : ResLit Atom) = ⟨B, false⟩
        · exact (ResLit.mk.inj heq).1.le
        · exact (hBmax.2 ⟨A, false⟩ hmax.1 heq).le
      exact le_antisymm h2 h1
    subst hAB
    refine ⟨C, hCN, hmax, fun L hLC hne => ?_⟩
    have hnegL : L.neg = true := hBneg L hLC hne
    have hltL : L.atom < A := hmax.2 L hLC hne
    have hn := hbody L hLC hne
    simp only [ResLit.holds, hnegL, ↓reduceIte, Set.mem_ofPred_eq, not_not] at hn
    exact hn.2
  · rintro ⟨C, hCN, hmax, hbody⟩
    obtain ⟨_, B, hBmax, hBneg⟩ := hhorn C hCN
    have hAB : A = B := by
      have h1 : B ≤ A := by
        by_cases heq : (⟨B, false⟩ : ResLit Atom) = ⟨A, false⟩
        · exact (ResLit.mk.inj heq).1.le
        · exact (hmax.2 ⟨B, false⟩ hBmax.1 heq).le
      have h2 : A ≤ B := by
        by_cases heq : (⟨A, false⟩ : ResLit Atom) = ⟨B, false⟩
        · exact (ResLit.mk.inj heq).1.le
        · exact (hBmax.2 ⟨A, false⟩ hmax.1 heq).le
      exact le_antisymm h2 h1
    subst hAB
    refine ⟨C, hCN, hmax, fun L hLC hne => ?_⟩
    have hnegL : L.neg = true := hBneg L hLC hne
    have hltL : L.atom < A := hmax.2 L hLC hne
    simp only [ResLit.holds, hnegL, ↓reduceIte, Set.mem_ofPred_eq, not_not]
    exact ⟨hltL, hbody L hLC hne⟩

/-- `OrdResCandidate N` models every clause of a strictly head-maximal Horn set `N`
    and is its least Herbrand model. -/
theorem ordResCandidate_models_and_least {Atom : Type*} [LinearOrder Atom] [WellFoundedLT Atom]
    {N : Set (ResClause Atom)} (hhorn : StrictlyHeadMaximalHorn N) :
    (∀ C ∈ N, ResClause.holds (OrdResCandidate N) C) ∧
    (∀ I : Set Atom, (∀ C ∈ N, ResClause.holds I C) → OrdResCandidate N ⊆ I) := by
  constructor
  · intro C hCN
    obtain ⟨_, A, hmax, hneg⟩ := hhorn C hCN
    by_cases hbody : ∀ L ∈ C, L ≠ ⟨A, false⟩ → L.atom ∈ OrdResCandidate N
    · exact ⟨⟨A, false⟩, hmax.1, by
        simp only [ResLit.holds, Bool.false_eq_true, ↓reduceIte]
        exact (mem_ordResCandidate_horn_iff hhorn A).mpr ⟨C, hCN, hmax, hbody⟩⟩
    · push Not at hbody
      obtain ⟨L, hLC, hne, hnot⟩ := hbody
      exact ⟨L, hLC, by simp only [ResLit.holds, hneg L hLC hne, ↓reduceIte]; exact hnot⟩
  · intro I hI A
    refine wellFounded_lt.induction (C := fun A => A ∈ OrdResCandidate N → A ∈ I) A ?_
    intro A ih hA
    obtain ⟨C, hCN, hmax, hbody⟩ := (mem_ordResCandidate_horn_iff hhorn A).mp hA
    obtain ⟨_, B, hBmax, hBneg⟩ := hhorn C hCN
    have hAB : A = B := by
      have h1 : B ≤ A := by
        by_cases heq : (⟨B, false⟩ : ResLit Atom) = ⟨A, false⟩
        · exact (ResLit.mk.inj heq).1.le
        · exact (hmax.2 ⟨B, false⟩ hBmax.1 heq).le
      have h2 : A ≤ B := by
        by_cases heq : (⟨A, false⟩ : ResLit Atom) = ⟨B, false⟩
        · exact (ResLit.mk.inj heq).1.le
        · exact (hBmax.2 ⟨A, false⟩ hmax.1 heq).le
      exact le_antisymm h2 h1
    subst hAB
    obtain ⟨L, hLC, hLI⟩ := hI C hCN
    by_cases hL : L = ⟨A, false⟩
    · subst hL; simpa [ResLit.holds] using hLI
    · have hnegL := hBneg L hLC hL
      have hltL := hmax.2 L hLC hL
      have hInI : L.atom ∈ I := ih L.atom hltL (hbody L hLC hL)
      simp only [ResLit.holds, hnegL, ↓reduceIte] at hLI
      exact absurd hInI hLI

/-! ### 2.3. Fixed Finite Signature, Purely Syntactic LPO Atom Order, and Minsky Encoding -/

/-- Ground terms of the Minsky signature: `z`, `s(t)`, and state constants `st q`. -/
inductive MinskyTerm (n : ℕ) where
  | z : MinskyTerm n
  | st (q : Fin n) : MinskyTerm n
  | s (t : MinskyTerm n) : MinskyTerm n
  deriving DecidableEq

/-- Numeral encoding `s^k(z)`. -/
def MinskyTerm.numeral {n : ℕ} : ℕ → MinskyTerm n
  | 0 => .z
  | k + 1 => .s (MinskyTerm.numeral k)

theorem MinskyTerm.numeral_injective {n : ℕ} : Function.Injective (MinskyTerm.numeral (n := n)) := by
  intro a b h
  induction a generalizing b with
  | zero => cases b with | zero => rfl | succ _ => cases h
  | succ a ih => cases b with | zero => cases h | succ b => exact congrArg Nat.succ (ih (MinskyTerm.s.inj h))

/-- Explicit syntactic rank of a `MinskyTerm` (injective into `ℕ`, strictly increasing under `s`,
    order type `ω`, ZERO oracle!). -/
def MinskyTerm.rank {n : ℕ} : MinskyTerm n → ℕ
  | .z => 0
  | .st q => q.1 + 1
  | .s t => t.rank + n + 1

theorem MinskyTerm.rank_injective {n : ℕ} : Function.Injective (MinskyTerm.rank (n := n)) := by
  intro a b h
  induction a generalizing b with
  | z =>
      cases b with
      | z => rfl
      | st q => simp [MinskyTerm.rank] at h
      | s t => simp [MinskyTerm.rank] at h
  | st q =>
      cases b with
      | z => simp [MinskyTerm.rank] at h
      | st q' => simp [MinskyTerm.rank] at h; exact congrArg MinskyTerm.st (Fin.ext h)
      | s t => simp [MinskyTerm.rank] at h; omega
  | s t ih =>
      cases b with
      | z => simp [MinskyTerm.rank] at h
      | st q => simp [MinskyTerm.rank] at h; omega
      | s t' => simp [MinskyTerm.rank] at h; exact congrArg MinskyTerm.s (ih h)

theorem MinskyTerm.rank_lt_s {n : ℕ} (t : MinskyTerm n) : t.rank < (MinskyTerm.s t).rank := by
  simp only [MinskyTerm.rank]; omega

/-- Ground atoms over the Minsky signature: `reaches(t, q, r1, r2)` and `halts(q, r1, r2)`. -/
inductive MinskyAtom (n : ℕ) where
  | reaches (t q r1 r2 : MinskyTerm n) : MinskyAtom n
  | halts (q r1 r2 : MinskyTerm n) : MinskyAtom n
  deriving DecidableEq

/-- Purely syntactic LPO-style key for `MinskyAtom`:
    `halts` (tag 1) sits strictly above ALL `reaches` (tag 0), and `reaches` compares
    lexicographically starting with the clock `t.rank` — order type `≥ ω^2`, ZERO oracle! -/
def MinskyAtom.lpoKey {n : ℕ} : MinskyAtom n →
    ℕ ×ₗ (ℕ ×ₗ (ℕ ×ₗ (ℕ ×ₗ ℕ)))
  | .reaches t q r1 r2 => toLex (0, toLex (t.rank, toLex (q.rank, toLex (r1.rank, r2.rank))))
  | .halts q r1 r2 => toLex (1, toLex (q.rank, toLex (r1.rank, toLex (r2.rank, 0))))

theorem MinskyAtom.lpoKey_injective {n : ℕ} : Function.Injective (MinskyAtom.lpoKey (n := n)) := by
  intro a b h
  cases a <;> cases b <;>
    simp only [MinskyAtom.lpoKey, toLex_inj, Prod.mk.injEq] at h
  · rw [MinskyTerm.rank_injective h.2.1, MinskyTerm.rank_injective h.2.2.1,
        MinskyTerm.rank_injective h.2.2.2.1, MinskyTerm.rank_injective h.2.2.2.2]
  · omega
  · omega
  · rw [MinskyTerm.rank_injective h.2.1, MinskyTerm.rank_injective h.2.2.1,
        MinskyTerm.rank_injective h.2.2.2.1]

instance {n : ℕ} : LinearOrder (MinskyAtom n) :=
  LinearOrder.lift' MinskyAtom.lpoKey MinskyAtom.lpoKey_injective

instance {n : ℕ} : WellFoundedLT (MinskyAtom n) :=
  ⟨(InvImage.wf MinskyAtom.lpoKey wellFounded_lt).apply⟩

theorem MinskyAtom.reaches_lt_s {n : ℕ} (t q q' r1 r2 r1' r2' : MinskyTerm n) :
    MinskyAtom.reaches t q' r1' r2' < MinskyAtom.reaches (.s t) q r1 r2 := by
  change MinskyAtom.lpoKey _ < MinskyAtom.lpoKey _
  simp only [MinskyAtom.lpoKey, Prod.Lex.toLex_lt_toLex]
  exact Or.inr ⟨trivial, Or.inl (MinskyTerm.rank_lt_s t)⟩

theorem MinskyAtom.reaches_lt_halts {n : ℕ} (t q r1 r2 : MinskyTerm n) :
    MinskyAtom.reaches t q r1 r2 < MinskyAtom.halts q r1 r2 := by
  change MinskyAtom.lpoKey _ < MinskyAtom.lpoKey _
  simp only [MinskyAtom.lpoKey, Prod.Lex.toLex_lt_toLex]
  exact Or.inl (by omega)

/-- The finite Horn clause set (expressed via its ground instances) encoding `M : MinskyMachine`:
    * Base: `reaches(z, st q, x, y)` for each halting state `q`,
    * Transitions: `reaches(s(t), st q, x, y) ← reaches(t, st q', x', y')` for each instruction,
    * Projection (when `withHalts = true`): `halts(q, x, y) ← reaches(t, q, x, y)`. -/
inductive MinskyGndClause (M : MinskyMachine) (withHalts : Bool) :
    ResClause (MinskyAtom M.numStates) → Prop where
  | haltBase (q : Fin M.numStates) (x y : MinskyTerm M.numStates) :
      M.prog q = .halt →
      MinskyGndClause M withHalts [⟨.reaches .z (.st q) x y, false⟩]
  | inc1 (q q' : Fin M.numStates) (t x y : MinskyTerm M.numStates) :
      M.prog q = .inc1 q' →
      MinskyGndClause M withHalts
        [⟨.reaches (.s t) (.st q) x y, false⟩, ⟨.reaches t (.st q') (.s x) y, true⟩]
  | inc2 (q q' : Fin M.numStates) (t x y : MinskyTerm M.numStates) :
      M.prog q = .inc2 q' →
      MinskyGndClause M withHalts
        [⟨.reaches (.s t) (.st q) x y, false⟩, ⟨.reaches t (.st q') x (.s y), true⟩]
  | dec1_pos (q q' qz : Fin M.numStates) (t x y : MinskyTerm M.numStates) :
      M.prog q = .dec1 q' qz →
      MinskyGndClause M withHalts
        [⟨.reaches (.s t) (.st q) (.s x) y, false⟩, ⟨.reaches t (.st q') x y, true⟩]
  | dec1_zero (q q' qz : Fin M.numStates) (t y : MinskyTerm M.numStates) :
      M.prog q = .dec1 q' qz →
      MinskyGndClause M withHalts
        [⟨.reaches (.s t) (.st q) .z y, false⟩, ⟨.reaches t (.st qz) .z y, true⟩]
  | dec2_pos (q q' qz : Fin M.numStates) (t x y : MinskyTerm M.numStates) :
      M.prog q = .dec2 q' qz →
      MinskyGndClause M withHalts
        [⟨.reaches (.s t) (.st q) x (.s y), false⟩, ⟨.reaches t (.st q') x y, true⟩]
  | dec2_zero (q q' qz : Fin M.numStates) (t x : MinskyTerm M.numStates) :
      M.prog q = .dec2 q' qz →
      MinskyGndClause M withHalts
        [⟨.reaches (.s t) (.st q) x .z, false⟩, ⟨.reaches t (.st qz) x .z, true⟩]
  | projHalts (t q x y : MinskyTerm M.numStates) :
      withHalts = true →
      MinskyGndClause M withHalts
        [⟨.halts q x y, false⟩, ⟨.reaches t q x y, true⟩]

private theorem two_lit_horn_ok {Atom : Type*} [LinearOrder Atom] {A B : Atom} (hlt : B < A) :
    ([⟨A, false⟩, ⟨B, true⟩] : ResClause Atom).Nodup ∧
    HasStrictMaxPos [⟨A, false⟩, ⟨B, true⟩] A ∧
    (∀ L ∈ ([⟨A, false⟩, ⟨B, true⟩] : ResClause Atom), L ≠ ⟨A, false⟩ → L.neg = true) := by
  refine ⟨?_, ⟨List.mem_cons_self, ?_⟩, ?_⟩
  · simp
  · intro L hL hne
    rcases List.mem_cons.mp hL with rfl | hL'
    · exact absurd rfl hne
    · simp only [List.mem_singleton] at hL'; subst hL'; exact hlt
  · intro L hL hne
    rcases List.mem_cons.mp hL with rfl | hL'
    · exact absurd rfl hne
    · simp only [List.mem_singleton] at hL'; subst hL'; rfl

/-- **Unconditional Saturation of the Minsky Encoding (Independently of Halting!)**:
    For EVERY Minsky machine `M` (whether halting or non-halting!), `MinskyGndClause M withHalts`
    is strictly head-maximal Horn and hence saturated under ordered resolution. -/
theorem minskyClauses_strictlyHeadMaximalHorn (M : MinskyMachine) (withHalts : Bool) :
    StrictlyHeadMaximalHorn { C | MinskyGndClause M withHalts C } := by
  intro C hC
  cases hC with
  | haltBase q x y _ =>
      refine ⟨by simp, .reaches .z (.st q) x y, ⟨List.mem_cons_self, ?_⟩, ?_⟩
      · intro L hL hne; simp only [List.mem_singleton] at hL; exact absurd hL hne
      · intro L hL hne; simp only [List.mem_singleton] at hL; exact absurd hL hne
  | inc1 q q' t x y _ => exact ⟨(two_lit_horn_ok (MinskyAtom.reaches_lt_s ..)).1, _, (two_lit_horn_ok (MinskyAtom.reaches_lt_s ..)).2⟩
  | inc2 q q' t x y _ => exact ⟨(two_lit_horn_ok (MinskyAtom.reaches_lt_s ..)).1, _, (two_lit_horn_ok (MinskyAtom.reaches_lt_s ..)).2⟩
  | dec1_pos q q' qz t x y _ => exact ⟨(two_lit_horn_ok (MinskyAtom.reaches_lt_s ..)).1, _, (two_lit_horn_ok (MinskyAtom.reaches_lt_s ..)).2⟩
  | dec1_zero q q' qz t y _ => exact ⟨(two_lit_horn_ok (MinskyAtom.reaches_lt_s ..)).1, _, (two_lit_horn_ok (MinskyAtom.reaches_lt_s ..)).2⟩
  | dec2_pos q q' qz t x y _ => exact ⟨(two_lit_horn_ok (MinskyAtom.reaches_lt_s ..)).1, _, (two_lit_horn_ok (MinskyAtom.reaches_lt_s ..)).2⟩
  | dec2_zero q q' qz t x _ => exact ⟨(two_lit_horn_ok (MinskyAtom.reaches_lt_s ..)).1, _, (two_lit_horn_ok (MinskyAtom.reaches_lt_s ..)).2⟩
  | projHalts t q x y _ => exact ⟨(two_lit_horn_ok (MinskyAtom.reaches_lt_halts ..)).1, _, (two_lit_horn_ok (MinskyAtom.reaches_lt_halts ..)).2⟩

theorem minskyClauses_ordResSaturated (M : MinskyMachine) (withHalts : Bool) :
    OrdResSaturated { C | MinskyGndClause M withHalts C } :=
  ordResSaturated_of_strictlyHeadMaximalHorn (minskyClauses_strictlyHeadMaximalHorn M withHalts)

/-- **Exact Step-Indexed Correspondence**:
    `reaches(s^k(z), st q, s^{r1}(z), s^{r2}(z))` holds in the Bachmair–Ganzinger candidate model
    of `MinskyGndClause M withHalts` IF AND ONLY IF `M` halts from `(q, r1, r2)` in `k` steps! -/
theorem minsky_candidate_reaches_iff (M : MinskyMachine) (withHalts : Bool) :
    ∀ k (q : Fin M.numStates) (r1 r2 : ℕ),
      MinskyAtom.reaches (.numeral k) (.st q) (.numeral r1) (.numeral r2) ∈
          OrdResCandidate { C | MinskyGndClause M withHalts C } ↔
        MinskyHaltsIn M k (q, r1, r2) := by
  have hhorn := minskyClauses_strictlyHeadMaximalHorn M withHalts
  intro k
  induction k with
  | zero =>
      intro q r1 r2
      rw [mem_ordResCandidate_horn_iff hhorn]
      constructor
      · rintro ⟨C, hC, hmax, _⟩
        cases hC with
        | haltBase q0 x y hq0 =>
            have hmem := hmax.1
            simp only [List.mem_singleton, ResLit.mk.injEq, MinskyAtom.reaches.injEq,
              MinskyTerm.st.injEq] at hmem
            obtain ⟨⟨_, rfl, _, _⟩, _⟩ := hmem
            exact hq0
        | inc1 _ _ _ _ _ _ =>
            have hmem := hmax.1; simp [MinskyTerm.numeral] at hmem
        | inc2 _ _ _ _ _ _ =>
            have hmem := hmax.1; simp [MinskyTerm.numeral] at hmem
        | dec1_pos _ _ _ _ _ _ _ =>
            have hmem := hmax.1; simp [MinskyTerm.numeral] at hmem
        | dec1_zero _ _ _ _ _ _ =>
            have hmem := hmax.1; simp [MinskyTerm.numeral] at hmem
        | dec2_pos _ _ _ _ _ _ _ =>
            have hmem := hmax.1; simp [MinskyTerm.numeral] at hmem
        | dec2_zero _ _ _ _ _ _ =>
            have hmem := hmax.1; simp [MinskyTerm.numeral] at hmem
        | projHalts _ _ _ _ _ =>
            have hmem := hmax.1; simp at hmem
      · intro hhalt
        refine ⟨_, MinskyGndClause.haltBase q (.numeral r1) (.numeral r2) hhalt,
          ⟨List.mem_cons_self, fun L hL hne => by simp at hL; exact absurd hL hne⟩,
          fun L hL hne => by simp at hL; exact absurd hL hne⟩
  | succ k ih =>
      intro q r1 r2
      rw [mem_ordResCandidate_horn_iff hhorn]
      constructor
      · rintro ⟨C, hC, hmax, hbody⟩
        have getBody : ∀ {A B : MinskyAtom M.numStates},
            C = [⟨A, false⟩, ⟨B, true⟩] →
            A = MinskyAtom.reaches (.numeral (k + 1)) (.st q) (.numeral r1) (.numeral r2) ∧
            B ∈ OrdResCandidate { C | MinskyGndClause M withHalts C } := by
          intro A B hCeq
          subst hCeq
          have hA : A = MinskyAtom.reaches (.numeral (k + 1)) (.st q) (.numeral r1) (.numeral r2) := by
            have hm := hmax.1
            simp only [List.mem_cons, List.not_mem_nil, or_false, ResLit.mk.injEq] at hm
            rcases hm with ⟨heq, _⟩ | ⟨_, hff⟩
            · exact heq.symm
            · cases hff
          have hB : B ∈ OrdResCandidate { C | MinskyGndClause M withHalts C } := by
            have := hbody ⟨B, true⟩ (List.mem_cons_of_mem _ List.mem_cons_self) (by intro h; cases h)
            exact this
          exact ⟨hA, hB⟩
        cases hC with
        | haltBase _ _ _ _ =>
            have hmem := hmax.1; simp [MinskyTerm.numeral] at hmem
        | inc1 q0 q' t x y hp =>
            obtain ⟨hA, hB⟩ := getBody rfl
            simp only [MinskyAtom.reaches.injEq, MinskyTerm.numeral, MinskyTerm.s.injEq,
              MinskyTerm.st.injEq] at hA
            obtain ⟨rfl, rfl, rfl, rfl⟩ := hA
            exact ⟨(q', r1 + 1, r2), .inc1 hp, (ih q' (r1 + 1) r2).mp hB⟩
        | inc2 q0 q' t x y hp =>
            obtain ⟨hA, hB⟩ := getBody rfl
            simp only [MinskyAtom.reaches.injEq, MinskyTerm.numeral, MinskyTerm.s.injEq,
              MinskyTerm.st.injEq] at hA
            obtain ⟨rfl, rfl, rfl, rfl⟩ := hA
            exact ⟨(q', r1, r2 + 1), .inc2 hp, (ih q' r1 (r2 + 1)).mp hB⟩
        | dec1_pos q0 q' qz t x y hp =>
            obtain ⟨hA, hB⟩ := getBody rfl
            cases r1 with
            | zero => simp [MinskyTerm.numeral] at hA
            | succ r1' =>
                simp only [MinskyAtom.reaches.injEq, MinskyTerm.numeral, MinskyTerm.s.injEq,
                  MinskyTerm.st.injEq] at hA
                obtain ⟨rfl, rfl, rfl, rfl⟩ := hA
                exact ⟨(q', r1', r2), .dec1_pos hp, (ih q' r1' r2).mp hB⟩
        | dec1_zero q0 q' qz t y hp =>
            obtain ⟨hA, hB⟩ := getBody rfl
            cases r1 with
            | zero =>
                simp only [MinskyAtom.reaches.injEq, MinskyTerm.numeral, MinskyTerm.s.injEq,
                  MinskyTerm.st.injEq] at hA
                obtain ⟨rfl, rfl, _, rfl⟩ := hA
                exact ⟨(qz, 0, r2), .dec1_zero hp, (ih qz 0 r2).mp hB⟩
            | succ _ => simp [MinskyTerm.numeral] at hA
        | dec2_pos q0 q' qz t x y hp =>
            obtain ⟨hA, hB⟩ := getBody rfl
            cases r2 with
            | zero => simp [MinskyTerm.numeral] at hA
            | succ r2' =>
                simp only [MinskyAtom.reaches.injEq, MinskyTerm.numeral, MinskyTerm.s.injEq,
                  MinskyTerm.st.injEq] at hA
                obtain ⟨rfl, rfl, rfl, rfl⟩ := hA
                exact ⟨(q', r1, r2'), .dec2_pos hp, (ih q' r1 r2').mp hB⟩
        | dec2_zero q0 q' qz t x hp =>
            obtain ⟨hA, hB⟩ := getBody rfl
            cases r2 with
            | zero =>
                simp only [MinskyAtom.reaches.injEq, MinskyTerm.numeral, MinskyTerm.s.injEq,
                  MinskyTerm.st.injEq] at hA
                obtain ⟨rfl, rfl, rfl, _⟩ := hA
                exact ⟨(qz, r1, 0), .dec2_zero hp, (ih qz r1 0).mp hB⟩
            | succ _ => simp [MinskyTerm.numeral] at hA
        | projHalts _ _ _ _ _ =>
            have hmem := hmax.1; simp at hmem
      · rintro ⟨cfg', hstep, hnext⟩
        have mkClause : ∀ {A B : MinskyAtom M.numStates},
            B < A →
            MinskyGndClause M withHalts [⟨A, false⟩, ⟨B, true⟩] →
            B ∈ OrdResCandidate { C | MinskyGndClause M withHalts C } →
            ∃ C ∈ { C | MinskyGndClause M withHalts C },
              HasStrictMaxPos C A ∧ ∀ L ∈ C, L ≠ ⟨A, false⟩ →
                L.atom ∈ OrdResCandidate { C | MinskyGndClause M withHalts C } := by
          intro A B hlt hcl hBin
          refine ⟨_, hcl, (two_lit_horn_ok hlt).2.1, fun L hL hne => ?_⟩
          rcases List.mem_cons.mp hL with rfl | hL'
          · exact absurd rfl hne
          · simp only [List.mem_singleton] at hL'; subst hL'; exact hBin
        cases hstep with
        | inc1 hp =>
            exact mkClause (MinskyAtom.reaches_lt_s ..)
              (MinskyGndClause.inc1 _ _ (.numeral k) (.numeral r1) (.numeral r2) hp)
              ((ih _ _ _).mpr hnext)
        | inc2 hp =>
            exact mkClause (MinskyAtom.reaches_lt_s ..)
              (MinskyGndClause.inc2 _ _ (.numeral k) (.numeral r1) (.numeral r2) hp)
              ((ih _ _ _).mpr hnext)
        | dec1_pos hp =>
            exact mkClause (MinskyAtom.reaches_lt_s ..)
              (MinskyGndClause.dec1_pos _ _ _ (.numeral k) (.numeral _) (.numeral r2) hp)
              ((ih _ _ _).mpr hnext)
        | dec1_zero hp =>
            exact mkClause (MinskyAtom.reaches_lt_s ..)
              (MinskyGndClause.dec1_zero _ _ _ (.numeral k) (.numeral r2) hp)
              ((ih _ _ _).mpr hnext)
        | dec2_pos hp =>
            exact mkClause (MinskyAtom.reaches_lt_s ..)
              (MinskyGndClause.dec2_pos _ _ _ (.numeral k) (.numeral r1) (.numeral _) hp)
              ((ih _ _ _).mpr hnext)
        | dec2_zero hp =>
            exact mkClause (MinskyAtom.reaches_lt_s ..)
              (MinskyGndClause.dec2_zero _ _ _ (.numeral k) (.numeral r1) hp)
              ((ih _ _ _).mpr hnext)

private theorem reaches_mem_imp_clock_numeral (M : MinskyMachine) (withHalts : Bool) :
    ∀ (t q r1 r2 : MinskyTerm M.numStates),
      MinskyAtom.reaches t q r1 r2 ∈ OrdResCandidate { C | MinskyGndClause M withHalts C } →
      ∃ k, t = .numeral k := by
  have hhorn := minskyClauses_strictlyHeadMaximalHorn M withHalts
  intro t
  induction t with
  | z => intro _ _ _ _; exact ⟨0, rfl⟩
  | st q0 =>
      intro q r1 r2 hmem
      rw [mem_ordResCandidate_horn_iff hhorn] at hmem
      obtain ⟨C, hC, hmax, _⟩ := hmem
      cases hC <;> (have hm := hmax.1; simp at hm)
  | s t ih =>
      intro q r1 r2 hmem
      rw [mem_ordResCandidate_horn_iff hhorn] at hmem
      obtain ⟨C, hC, hmax, hbody⟩ := hmem
      have getB : ∀ {A B : MinskyAtom M.numStates},
          C = [⟨A, false⟩, ⟨B, true⟩] →
          A = MinskyAtom.reaches (.s t) q r1 r2 ∧
          B ∈ OrdResCandidate { C | MinskyGndClause M withHalts C } := by
        intro A B hCeq; subst hCeq
        have hm := hmax.1
        simp only [List.mem_cons, List.not_mem_nil, or_false, ResLit.mk.injEq] at hm
        rcases hm with ⟨heq, _⟩ | ⟨_, hff⟩
        · exact ⟨heq.symm, hbody ⟨B, true⟩ (List.mem_cons_of_mem _ List.mem_cons_self) (by intro h; cases h)⟩
        · cases hff
      cases hC with
      | haltBase _ _ _ _ => have hm := hmax.1; simp at hm
      | inc1 _ _ _ _ _ _ =>
          obtain ⟨hA, hB⟩ := getB rfl
          obtain ⟨ht, _, _, _⟩ := MinskyAtom.reaches.inj hA
          cases MinskyTerm.s.inj ht
          obtain ⟨k, rfl⟩ := ih _ _ _ hB; exact ⟨k + 1, rfl⟩
      | inc2 _ _ _ _ _ _ =>
          obtain ⟨hA, hB⟩ := getB rfl
          obtain ⟨ht, _, _, _⟩ := MinskyAtom.reaches.inj hA
          cases MinskyTerm.s.inj ht
          obtain ⟨k, rfl⟩ := ih _ _ _ hB; exact ⟨k + 1, rfl⟩
      | dec1_pos _ _ _ _ _ _ _ =>
          obtain ⟨hA, hB⟩ := getB rfl
          obtain ⟨ht, _, _, _⟩ := MinskyAtom.reaches.inj hA
          cases MinskyTerm.s.inj ht
          obtain ⟨k, rfl⟩ := ih _ _ _ hB; exact ⟨k + 1, rfl⟩
      | dec1_zero _ _ _ _ _ _ =>
          obtain ⟨hA, hB⟩ := getB rfl
          obtain ⟨ht, _, _, _⟩ := MinskyAtom.reaches.inj hA
          cases MinskyTerm.s.inj ht
          obtain ⟨k, rfl⟩ := ih _ _ _ hB; exact ⟨k + 1, rfl⟩
      | dec2_pos _ _ _ _ _ _ _ =>
          obtain ⟨hA, hB⟩ := getB rfl
          obtain ⟨ht, _, _, _⟩ := MinskyAtom.reaches.inj hA
          cases MinskyTerm.s.inj ht
          obtain ⟨k, rfl⟩ := ih _ _ _ hB; exact ⟨k + 1, rfl⟩
      | dec2_zero _ _ _ _ _ _ =>
          obtain ⟨hA, hB⟩ := getB rfl
          obtain ⟨ht, _, _, _⟩ := MinskyAtom.reaches.inj hA
          cases MinskyTerm.s.inj ht
          obtain ⟨k, rfl⟩ := ih _ _ _ hB; exact ⟨k + 1, rfl⟩
      | projHalts _ _ _ _ _ => have hm := hmax.1; simp at hm

/-- The selected Horn model encodes halting for the supplied machine. -/
theorem minsky_candidate_halts_iff (M : MinskyMachine) (q : Fin M.numStates) (r1 r2 : ℕ) :
    MinskyAtom.halts (.st q) (.numeral r1) (.numeral r2) ∈
        OrdResCandidate { C | MinskyGndClause M true C } ↔
      MinskyHalts M (q, r1, r2) := by
  have hhorn := minskyClauses_strictlyHeadMaximalHorn M true
  rw [mem_ordResCandidate_horn_iff hhorn]
  constructor
  · rintro ⟨C, hC, hmax, hbody⟩
    cases hC with
    | projHalts t q0 x y _ =>
        have hm := hmax.1
        simp only [List.mem_cons, List.not_mem_nil, or_false, ResLit.mk.injEq] at hm
        rcases hm with ⟨heq, _⟩ | ⟨_, hff⟩
        · obtain ⟨rfl, rfl, rfl⟩ := MinskyAtom.halts.inj heq
          have hreach : MinskyAtom.reaches t (.st q) (.numeral r1) (.numeral r2) ∈
              OrdResCandidate { C | MinskyGndClause M true C } :=
            hbody ⟨.reaches t (.st q) (.numeral r1) (.numeral r2), true⟩
              (List.mem_cons_of_mem _ List.mem_cons_self) (by intro h; cases h)
          obtain ⟨k, rfl⟩ := reaches_mem_imp_clock_numeral M true t (.st q) (.numeral r1) (.numeral r2) hreach
          exact ⟨k, (minsky_candidate_reaches_iff M true k q r1 r2).mp hreach⟩
        · cases hff
    | haltBase _ _ _ _ => have hm := hmax.1; simp at hm
    | inc1 _ _ _ _ _ _ => have hm := hmax.1; simp at hm
    | inc2 _ _ _ _ _ _ => have hm := hmax.1; simp at hm
    | dec1_pos _ _ _ _ _ _ _ => have hm := hmax.1; simp at hm
    | dec1_zero _ _ _ _ _ _ => have hm := hmax.1; simp at hm
    | dec2_pos _ _ _ _ _ _ _ => have hm := hmax.1; simp at hm
    | dec2_zero _ _ _ _ _ _ => have hm := hmax.1; simp at hm
  · rintro ⟨k, hhaltk⟩
    have hreach := (minsky_candidate_reaches_iff M true k q r1 r2).mpr hhaltk
    refine ⟨_, MinskyGndClause.projHalts (.numeral k) (.st q) (.numeral r1) (.numeral r2) rfl,
      (two_lit_horn_ok (MinskyAtom.reaches_lt_halts ..)).2.1, fun L hL hne => ?_⟩
    rcases List.mem_cons.mp hL with rfl | hL'
    · exact absurd rfl hne
    · simp only [List.mem_singleton] at hL'; subst hL'; exact hreach

/-- **Separation of Canonical Model Hardness from Existence of *Some* Effective Model**:
    Even though the canonical Bachmair–Ganzinger candidate model of `MinskyGndClause M true`
    decides `MinskyHalts` (noncomputable for universal `M`), the trivial all-true computable
    Herbrand interpretation `Set.univ` satisfies EVERY clause of `MinskyGndClause M true`! -/
theorem minskyClauses_has_computable_trivial_model (M : MinskyMachine) (withHalts : Bool) :
    ∀ C, MinskyGndClause M withHalts C → ResClause.holds (Set.univ : Set (MinskyAtom M.numStates)) C := by
  intro C hC
  obtain ⟨_, A, hmax, _⟩ := minskyClauses_strictlyHeadMaximalHorn M withHalts C hC
  exact ⟨⟨A, false⟩, hmax.1, by simp [ResLit.holds]⟩

/-- Even on the step predicates alone the clock-first order has
an infinite initial segment. It must not be used as the ω-order. -/
theorem lexSteps_infinite_initial :
    Set.Infinite { x : MinskyAtom 1 | x < .reaches (.s .z) (.st 0) .z .z } := by
  let early (n : ℕ) : MinskyAtom 1 := .reaches .z (.st 0) (.numeral n) .z
  have inj : Function.Injective early := fun _ _ h =>
    MinskyTerm.numeral_injective (MinskyAtom.reaches.inj h).2.2.1
  apply (Set.infinite_range_of_injective inj).mono
  rintro _ ⟨i,rfl⟩
  exact MinskyAtom.reaches_lt_s _ _ _ _ _ _ _

def clockFirstSteps (M : MinskyMachine) :=
  OrdResCandidate { C | MinskyGndClause M false C }

theorem clockFirst_least (M : MinskyMachine) :
    (∀ C, MinskyGndClause M false C → ResClause.holds (clockFirstSteps M) C) ∧
    (∀ I, (∀ C, MinskyGndClause M false C → ResClause.holds I C) → clockFirstSteps M ⊆ I) :=
  ordResCandidate_models_and_least (minskyClauses_strictlyHeadMaximalHorn M false)

namespace WeightedSteps

variable {n : ℕ}

/-- Positive unit weights. In an increment the clock loses one successor
and a counter gains one; the clock breaks that tie. A decrement strictly
reduces the weight. No separate successor symbol is needed. -/
def weight : MinskyTerm n → ℕ
  | .z | .st _ => 1
  | .s t => weight t + 1

def size : MinskyAtom n → ℕ
  | .reaches t q x y => 1 + weight t + weight q + weight x + weight y
  | .halts q x y => 1 + weight q + weight x + weight y

def key (a : MinskyAtom n) : ℕ ×ₗ (ℕ ×ₗ (ℕ ×ₗ (ℕ ×ₗ (ℕ ×ₗ ℕ)))) :=
  toLex (size a, a.lpoKey)

local instance order : LinearOrder (MinskyAtom n) :=
  LinearOrder.lift' key (fun _ _ h => MinskyAtom.lpoKey_injective (congrArg (fun p => (ofLex p).2) h))

local instance wf : WellFoundedLT (MinskyAtom n) :=
  ⟨(InvImage.wf key wellFounded_lt).apply⟩

def terms (n : ℕ) : ℕ → List (MinskyTerm n)
  | 0 => []
  | k+1 => .z :: (List.finRange n).map MinskyTerm.st ++ (terms n k).map MinskyTerm.s

theorem terms_cover {t : MinskyTerm n} {k : ℕ} (h : weight t ≤ k) :
    t ∈ terms n k := by
  induction t generalizing k with
  | z | st => cases k <;> simp_all [weight, terms]
  | s t ih =>
    cases k with
    | zero => simp [weight] at h
    | succ k =>
      have hit := ih (k := k) (by simpa [weight] using h)
      simp [terms, hit]

def initial (a : MinskyAtom n) : List (MinskyAtom n) :=
  let ts := terms n (size a)
  let triples := ts.flatMap fun q => ts.flatMap fun x => ts.map fun y => (q,x,y)
  let hs := triples.map fun (q,x,y) => MinskyAtom.halts q x y
  let rs := ts.flatMap fun t => triples.map fun (q,x,y) => MinskyAtom.reaches t q x y
  (hs ++ rs).filter (· ≤ a)

theorem initial_exact (a b : MinskyAtom n) : b ∈ initial a ↔ b ≤ a := by
  simp only [initial, List.mem_filter, decide_eq_true_eq]
  refine ⟨And.right, fun le => ⟨?_, le⟩⟩
  have bound : size b ≤ size a := by
    change key b ≤ key a at le
    exact (Prod.Lex.monotone_fst _ _ le : (ofLex (key b)).1 ≤ (ofLex (key a)).1)
  cases b with
  | halts q x y =>
    change 1 + weight q + weight x + weight y ≤ size a at bound
    apply List.mem_append_left
    exact List.mem_map.mpr ⟨(q,x,y), List.mem_flatMap.mpr ⟨q,terms_cover (by omega),
      List.mem_flatMap.mpr ⟨x,terms_cover (by omega),List.mem_map.mpr ⟨y,terms_cover (by omega),rfl⟩⟩⟩,rfl⟩
  | reaches t q x y =>
    change 1 + weight t + weight q + weight x + weight y ≤ size a at bound
    apply List.mem_append_right
    exact List.mem_flatMap.mpr ⟨t, terms_cover (by omega), List.mem_map.mpr ⟨(q,x,y),
      List.mem_flatMap.mpr ⟨q,terms_cover (by omega), List.mem_flatMap.mpr ⟨x,terms_cover (by omega),
        List.mem_map.mpr ⟨y,terms_cover (by omega),rfl⟩⟩⟩,rfl⟩⟩

theorem step_lt (t : MinskyTerm n) (q r : Fin n) (x y u v : MinskyTerm n)
    (bounds : weight u + weight v ≤ weight x + weight y + 1) :
    MinskyAtom.reaches t (.st r) u v < MinskyAtom.reaches (.s t) (.st q) x y := by
  change key _ < key _
  simp only [key, Prod.Lex.toLex_lt_toLex]
  rcases Nat.lt_or_eq_of_le bounds with h | h
  · left; simp only [size,weight]; omega
  · right
    refine ⟨by simp only [size,weight]; omega, ?_⟩
    simp only [MinskyAtom.lpoKey, Prod.Lex.toLex_lt_toLex]
    exact Or.inr ⟨trivial, Or.inl (MinskyTerm.rank_lt_s t)⟩

theorem maximal (M : MinskyMachine) :
    StrictlyHeadMaximalHorn { C | MinskyGndClause M false C } := by
  intro C hC
  cases hC with
  | haltBase q x y _ =>
      refine ⟨by simp, .reaches .z (.st q) x y, ⟨List.mem_cons_self, ?_⟩, ?_⟩
      · intro L hL hne; exact absurd (List.mem_singleton.mp hL) hne
      · intro L hL hne; exact absurd (List.mem_singleton.mp hL) hne
  | projHalts _ _ _ _ h => contradiction
  | _ =>
    refine ⟨by simp, _, ⟨List.mem_cons_self, ?_⟩, ?_⟩
    · intro A ha hn
      rcases List.mem_cons.mp ha with rfl | ha
      · exact absurd rfl hn
      obtain rfl := List.mem_singleton.mp ha
      apply step_lt
      simp only [weight]; omega
    · intro A ha hn
      rcases List.mem_cons.mp ha with rfl | ha
      · exact absurd rfl hn
      obtain rfl := List.mem_singleton.mp ha
      rfl

theorem saturated (M : MinskyMachine) :
    OrdResSaturated { C | MinskyGndClause M false C } :=
  ordResSaturated_of_strictlyHeadMaximalHorn (maximal M)

/-- Leastness, not equality of atom orders, identifies the two candidates. -/
theorem same_candidate (M : MinskyMachine) :
    OrdResCandidate { C | MinskyGndClause M false C } = clockFirstSteps M := by
  obtain ⟨weighted, least⟩ := ordResCandidate_models_and_least (maximal M)
  obtain ⟨clock, minimal⟩ := clockFirst_least M
  exact Set.Subset.antisymm (least _ clock) (minimal _ weighted)

theorem reaches_iff (M : MinskyMachine) (k : ℕ) (q : Fin M.numStates) (x y : ℕ) :
    MinskyAtom.reaches (.numeral k) (.st q) (.numeral x) (.numeral y) ∈
        OrdResCandidate { C | MinskyGndClause M false C } ↔ MinskyHaltsIn M k (q,x,y) := by
  rw [same_candidate]
  exact minsky_candidate_reaches_iff M false k q x y

/-- The ground observer for numeral configurations executes exactly k
transitions. No candidate-model or halting oracle is needed. -/
def next (M : MinskyMachine) : MinskyConfig M → Option (MinskyConfig M)
  | (q,x,y) =>
    match M.prog q with
    | .halt => none
    | .inc1 r => some (r,x+1,y)
    | .inc2 r => some (r,x,y+1)
    | .dec1 r z => match x with
      | 0 => some (z,0,y)
      | x+1 => some (r,x,y)
    | .dec2 r z => match y with
      | 0 => some (z,x,0)
      | y+1 => some (r,x,y)

theorem next_iff (M : MinskyMachine) (c d : MinskyConfig M) :
    next M c = some d ↔ MinskyStep M c d := by
  constructor
  · rcases c with ⟨q,x,y⟩
    simp only [next]
    intro h
    split at h
    · contradiction
    · cases h; exact .inc1 (by assumption)
    · cases h; exact .inc2 (by assumption)
    · split at h
      · cases h; exact .dec1_zero (by assumption)
      · cases h; exact .dec1_pos (by assumption)
    · split at h
      · cases h; exact .dec2_zero (by assumption)
      · cases h; exact .dec2_pos (by assumption)
  · intro step
    cases step <;> simp_all [next]

def atClock (M : MinskyMachine) : ℕ → MinskyConfig M → Bool
  | 0, c => (next M c).isNone
  | k+1, c => (next M c).any (atClock M k)

theorem atClock_iff (M : MinskyMachine) (k : ℕ) (c : MinskyConfig M) :
    atClock M k c = true ↔ MinskyHaltsIn M k c := by
  induction k generalizing c with
  | zero =>
    rcases c with ⟨q,x,y⟩
    simp only [atClock, MinskyHaltsIn, next]
    cases M.prog q <;> simp <;> split <;> simp
  | succ k ih =>
    simp only [atClock, MinskyHaltsIn, ← next_iff]
    cases next M c <;> simp [ih]

theorem ground_iff (M : MinskyMachine) (k : ℕ) (q : Fin M.numStates) (x y : ℕ) :
    atClock M k (q,x,y) = true ↔ MinskyAtom.reaches (.numeral k) (.st q) (.numeral x) (.numeral y) ∈
        OrdResCandidate { C | MinskyGndClause M false C } :=
  (atClock_iff M k _).trans (reaches_iff M k q x y).symm

theorem exists_clock_iff (M : MinskyMachine) (q : Fin M.numStates) (x y : ℕ) :
    (∃ t : MinskyTerm M.numStates, MinskyAtom.reaches t (.st q) (.numeral x) (.numeral y) ∈
        OrdResCandidate { C | MinskyGndClause M false C }) ↔ MinskyHalts M (q,x,y) := by
  constructor
  · rintro ⟨t, h⟩
    have old := h
    rw [same_candidate] at old
    obtain ⟨k, rfl⟩ := reaches_mem_imp_clock_numeral M false _ _ _ _ old
    exact ⟨k, (reaches_iff M k q x y).mp h⟩
  · rintro ⟨k,h⟩
    exact ⟨.numeral k, (reaches_iff M k q x y).mpr h⟩

end WeightedSteps

end MinskyOrderedResolutionImpossibility

#print axioms kbo_groundSize_le_two_weight
#print axioms candidateModel_trunc_eq
#print axioms evalCandidateTrunc_iff
#print axioms saturated_model_of_truncated_enumeration
#print axioms minskyClauses_ordResSaturated
#print axioms minsky_candidate_halts_iff
#print axioms minskyClauses_has_computable_trivial_model
#print axioms lexSteps_infinite_initial
#print axioms WeightedSteps.initial_exact
#print axioms WeightedSteps.saturated
#print axioms WeightedSteps.ground_iff
#print axioms WeightedSteps.exists_clock_iff

end Mettapedia.Logic.SaturatedModels.EffectiveBoundaries

