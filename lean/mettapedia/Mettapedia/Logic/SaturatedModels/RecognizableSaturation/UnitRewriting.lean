module

public import Mettapedia.Logic.SaturatedModels.RecognizableSaturation.KnuthBendixOrders

/-!
# After negative selection: rewriting with the ordered unit instances

If a negative literal is selected in every clause that has one, a saturated set of Horn clauses holds
in the candidate model of its positive unit clauses (`horn_negative_selection`). For the data
instances of a finite clause list `F`, this model is decided by rewriting with the ordered instances
of the unit equations of `F` (`OrdRule`): two terms are equal in the model exactly when their normal
forms agree (`joins_iff_ordNormal`). The produced rules are such instances (`candidate_ordRule`), and
every such instance holds in the model (`ordRule_joins`), so this rewriting has the normal forms of
the candidate system.

A variable that occurs only in the smaller side of an equation can be given the least data value
(`leastData`): instances grow with their values (`termInst_mono`), so if some instance of the equation
rewrites a term, this one does.
-/

@[expose] public section

set_option autoImplicit false

open Mettapedia.Logic.LP (LPSignature GroundTerm Term)
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.Superposition
open Mettapedia.Logic.SaturatedModels.RecognizableSaturation.EqFree
open _root_.Relation (ReflTransGen)

namespace Mettapedia.Logic.SaturatedModels.RecognizableSaturation.ClockedMachine.Clauses

/-! ## The unit equations -/

/-- The equation of a positive unit clause. -/
def unitEq : VClause sig → Option (Term sig × Term sig)
  | [(false, a, b)] => some (a, b)
  | _ => none

theorem unitEq_eq_some {C : VClause sig} {a b : Term sig} : unitEq C = some (a, b) ↔ C = [(false, a, b)] := by
  constructor
  · intro h
    unfold unitEq at h
    split at h
    · next a' b' => cases h; rfl
    · cases h
  · rintro rfl; rfl

/-- The equations of the positive unit clauses of `F`, each both ways round. -/
def unitEqs (F : List (VClause sig)) : List (Term sig × Term sig) :=
  F.flatMap fun C => match unitEq C with
    | some (a, b) => [(a, b), (b, a)]
    | none => []

theorem mem_unitEqs {F : List (VClause sig)} {e : Term sig × Term sig} :
    e ∈ unitEqs F ↔ ∃ a b, [(false, a, b)] ∈ F ∧ (e = (a, b) ∨ e = (b, a)) := by
  unfold unitEqs
  rw [List.mem_flatMap]
  constructor
  · rintro ⟨C, hC, he⟩
    cases h : unitEq C with
    | none => rw [h] at he; cases he
    | some p =>
      obtain ⟨a, b⟩ := p
      rw [h] at he
      refine ⟨a, b, unitEq_eq_some.mp h ▸ hC, ?_⟩
      simpa using he
  · rintro ⟨a, b, hC, he⟩
    refine ⟨_, hC, ?_⟩
    rw [show unitEq [(false, a, b)] = some (a, b) from rfl]
    rcases he with rfl | rfl <;> simp

/-! ## Monotonicity of instances -/

section Order

/- The order is any order for which the calculus is complete, as in `FiniteDownsets`. -/
set_option linter.concreteInstances false

variable [LinearOrder (GroundTerm sig)] [GroundSimplification sig]

/-- **Larger arguments give a larger term.** -/
theorem app_mono (f : sig.functionSymbols) {xs ys : Fin (sig.functionArity f) → GroundTerm sig}
    (h : ∀ i, xs i ≤ ys i) : GroundTerm.app f xs ≤ GroundTerm.app f ys := by
  have key : ∀ k : ℕ, GroundTerm.app f (fun i => if i.val < k then xs i else ys i) ≤ GroundTerm.app f ys := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      by_cases hk : k < sig.functionArity f
      · have e : (fun i : Fin (sig.functionArity f) => if i.val < k + 1 then xs i else ys i) =
            Function.update (fun i => if i.val < k then xs i else ys i) ⟨k, hk⟩ (xs ⟨k, hk⟩) := by
          funext i
          by_cases hi : i = ⟨k, hk⟩
          · subst hi; simp
          · rw [Function.update_of_ne hi]
            have : i.val ≠ k := fun e => hi (Fin.ext e)
            by_cases h1 : i.val < k
            · simp [h1, show i.val < k + 1 by omega]
            · simp [h1, show ¬ i.val < k + 1 by omega]
        rw [e]
        rcases (h ⟨k, hk⟩).lt_or_eq with hlt | heq
        · refine le_trans (le_of_lt ?_) ih
          exact GroundSimplification.monotone f _ ⟨k, hk⟩ (xs ⟨k, hk⟩) (by simpa using hlt)
        · rw [Function.update_eq_self_iff.mpr (by simpa using heq)]
          exact ih
      · have e : (fun i : Fin (sig.functionArity f) => if i.val < k + 1 then xs i else ys i) =
            (fun i => if i.val < k then xs i else ys i) := by
          funext i
          have := i.isLt
          simp [show i.val < k + 1 by omega, show i.val < k by omega]
        rw [e]
        exact ih
  have := key (sig.functionArity f)
  simpa using this

/-- **Instances grow with their values.** -/
theorem termInst_mono {θ θ' : ℕ → GroundTerm sig} (h : ∀ x, θ x ≤ θ' x) :
    ∀ t : Term sig, termInst θ t ≤ termInst θ' t
  | .var x => h x
  | .const _ => le_rfl
  | .app f args => app_mono f fun i => termInst_mono h (args i)

end Order

section Model

set_option linter.concreteInstances false

variable [LinearOrder (GroundTerm sig)] [WellFoundedLT (GroundTerm sig)] [GroundSimplification sig]

/-- The least data term. -/
noncomputable def leastData : T := wellFounded_lt.min {t : T | Data t} ⟨L, data_L⟩

omit [GroundSimplification sig] in
theorem leastData_data : Data (leastData : T) := wellFounded_lt.min_mem {t : T | Data t} ⟨L, data_L⟩

omit [GroundSimplification sig] in
theorem leastData_le {t : T} (h : Data t) : leastData ≤ t :=
  not_lt.mp (wellFounded_lt.not_lt_min {t : T | Data t} h)

/-! ## Ordered instances -/

/-- **The ordered instances of the unit equations**: `u → v` for an instance of an equation of `F`,
with data values, whose right side is the smaller. -/
def OrdRule (F : List (VClause sig)) (u v : T) : Prop :=
  ∃ e ∈ unitEqs F, ∃ θ : ℕ → T, (∀ x, Data (θ x)) ∧ u = termInst θ e.1 ∧ v = termInst θ e.2 ∧ v < u

omit [WellFoundedLT (GroundTerm sig)] [GroundSimplification sig] in
theorem ordRule_decreasing (F : List (VClause sig)) : ∀ u v, OrdRule F u v → v < u :=
  fun _ _ ⟨_, _, _, _, _, _, h⟩ => h

/-- The positive unit clauses of the data instances. -/
def dataUnits (F : List (VClause sig)) : Set (Clause T) :=
  {D | D ∈ instances Data F ∧ ∃ L, D = {L} ∧ L.negative = false}

omit [WellFoundedLT (GroundTerm sig)] [GroundSimplification sig] in
theorem inst_eq_singleton {C : VClause sig} {θ : ℕ → T} {L : Lit T} (h : C.inst θ = {L}) :
    ∃ c, C = [c] ∧ L = Lit.make c.1 (termInst θ c.2.1) (termInst θ c.2.2) := by
  unfold VClause.inst at h
  rw [← Multiset.coe_singleton, Multiset.coe_eq_coe, List.perm_singleton, List.map_eq_singleton_iff] at h
  obtain ⟨c, rfl, hc⟩ := h
  exact ⟨c, rfl, hc.symm⟩

omit [GroundSimplification sig] in
/-- **The produced rules are ordered instances.** -/
theorem candidate_ordRule {F : List (VClause sig)} {l r : T} (h : candidate (dataUnits F) l r) :
    OrdRule F l r := by
  obtain ⟨D, ⟨⟨C, hC, θ, hθ, rfl⟩, L, hL, sign⟩, p⟩ := h
  obtain ⟨c, rfl, rfl⟩ := inst_eq_singleton hL
  have hd := p.decreasing
  have hmem : Lit.pos l r hd.le ∈ VClause.inst θ [c] := p.mem
  rw [hL, Multiset.mem_singleton] at hmem
  obtain ⟨b, a1, a2⟩ := c
  have sign' : b = false := sign
  subst sign'
  have e1 : l = max (termInst θ a1) (termInst θ a2) := congrArg Lit.lhs hmem
  have e2 : r = min (termInst θ a1) (termInst θ a2) := congrArg Lit.rhs hmem
  have hlt := hd
  rcases le_total (termInst θ a2) (termInst θ a1) with h12 | h12
  · rw [max_eq_left h12] at e1
    rw [min_eq_right h12] at e2
    exact ⟨(a1, a2), mem_unitEqs.mpr ⟨a1, a2, hC, Or.inl rfl⟩, θ, hθ, e1, e2, hlt⟩
  · rw [max_eq_right h12] at e1
    rw [min_eq_left h12] at e2
    exact ⟨(a2, a1), mem_unitEqs.mpr ⟨a1, a2, hC, Or.inr rfl⟩, θ, hθ, e1, e2, hlt⟩

omit [GroundSimplification sig] in
/-- Rewriting with the candidate system is rewriting with ordered instances. -/
theorem rw_ordRule {F : List (VClause sig)} {u v : T} (h : Rw (candidate (dataUnits F)) u v) :
    Rw (OrdRule F) u v := by
  obtain ⟨c, l, r, rule, rfl, rfl⟩ := h
  exact ⟨c, l, r, candidate_ordRule rule, rfl, rfl⟩

variable {S : Selection T} {F : List (VClause sig)}

/-- **Every ordered instance holds in the model**, after negative selection. -/
theorem ordRule_joins (horn : ∀ C ∈ instances Data F, (C.filter fun L => L.negative = false).card ≤ 1)
    (picks : ∀ C ∈ instances Data F, (∃ L ∈ C, L.negative = true) → S.sel C ≠ none)
    (saturated : SelSaturated S (instances Data F)) (noEmpty : (0 : Clause T) ∉ instances Data F)
    {u v : T} (h : OrdRule F u v) : Joins (candidate (dataUnits F)) u v := by
  obtain ⟨e, he, θ, hθ, rfl, rfl, -⟩ := h
  obtain ⟨a, b, hC, he⟩ := mem_unitEqs.mp he
  have models := horn_negative_selection horn picks saturated noEmpty _ ⟨_, hC, θ, hθ, rfl⟩
  obtain ⟨M, hM, holds⟩ := models
  have hM' : M = Lit.make false (termInst θ a) (termInst θ b) := by
    simpa [VClause.inst] using hM
  rw [hM', Lit.holds_make (fun _ _ j => j.symm)] at holds
  simp only [Bool.false_eq_true, ↓reduceIte] at holds
  rcases he with rfl | rfl
  · exact holds
  · exact holds.symm

/-- Rewriting with ordered instances stays in the model. -/
theorem steps_joins (horn : ∀ C ∈ instances Data F, (C.filter fun L => L.negative = false).card ≤ 1)
    (picks : ∀ C ∈ instances Data F, (∃ L ∈ C, L.negative = true) → S.sel C ≠ none)
    (saturated : SelSaturated S (instances Data F)) (noEmpty : (0 : Clause T) ∉ instances Data F)
    {u v : T} (h : ReflTransGen (Rw (OrdRule F)) u v) : (candidateModel (dataUnits F)).rel u v := by
  induction h with
  | refl => exact (candidateModel (dataUnits F)).equivalence.refl _
  | tail _ step ih =>
    obtain ⟨c, l, r, rule, rfl, rfl⟩ := step
    exact (candidateModel (dataUnits F)).equivalence.trans ih
      ((candidateModel (dataUnits F)).compatible c (ordRule_joins horn picks saturated noEmpty rule))

/-- **The model is decided by normal forms of ordered rewriting.** -/
theorem joins_iff_ordNormal (horn : ∀ C ∈ instances Data F, (C.filter fun L => L.negative = false).card ≤ 1)
    (picks : ∀ C ∈ instances Data F, (∃ L ∈ C, L.negative = true) → S.sel C ≠ none)
    (saturated : SelSaturated S (instances Data F)) (noEmpty : (0 : Clause T) ∉ instances Data F)
    {a b na nb : T} (ha : IsNormal (OrdRule F) a na) (hb : IsNormal (OrdRule F) b nb) :
    Joins (candidate (dataUnits F)) a b ↔ na = nb := by
  have normal : ∀ {t n : T}, IsNormal (OrdRule F) t n → IsNormal (candidate (dataUnits F)) n n :=
    fun h => ⟨.refl, fun v step => h.2 v (rw_ordRule step)⟩
  have to_rel : ∀ {u v : T}, ReflTransGen (Rw (OrdRule F)) u v → (candidateModel (dataUnits F)).rel u v :=
    fun h => steps_joins horn picks saturated noEmpty h
  constructor
  · intro join
    have j : (candidateModel (dataUnits F)).rel na nb :=
      (candidateModel (dataUnits F)).equivalence.trans
        ((candidateModel (dataUnits F)).equivalence.symm (to_rel ha.1))
        ((candidateModel (dataUnits F)).equivalence.trans join (to_rel hb.1))
    exact (joins_iff_normal candidate_confluent (normal ha) (normal hb)).mp j
  · rintro rfl
    exact (candidateModel (dataUnits F)).equivalence.trans (to_rel ha.1)
      ((candidateModel (dataUnits F)).equivalence.symm (to_rel hb.1))

end Model

end Mettapedia.Logic.SaturatedModels.RecognizableSaturation.ClockedMachine.Clauses

#print axioms Mettapedia.Logic.SaturatedModels.RecognizableSaturation.ClockedMachine.Clauses.joins_iff_ordNormal
#print axioms Mettapedia.Logic.SaturatedModels.RecognizableSaturation.ClockedMachine.Clauses.termInst_mono
