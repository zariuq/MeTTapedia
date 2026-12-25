module

public import Mettapedia.Logic.SaturatedModels.RecognizableSaturation.GeneralUnits

/-!
# Final sets without missing variables have a computable model, for every finite signature

In a set saturated with selection, a rule `u → v` of the model comes from a clause in which nothing is
selected and `u ≈ v` is the strictly largest literal. If in every such clause the larger side of every
positive literal contains every variable of the clause (`NoMissing`), the clauses that can give a rule
at `u` are instances whose values are subterms of `u`: finitely many, and listed (`candsAt`,
`candsAt_complete`). Whether one of them gives a rule depends only on the normal forms of its smaller
terms (`producesB_iff_partial`); the rule is the least produced right side (`ruleTD_iff`). The normal
forms are computed with tables as in `GeneralUnits` (`validM_normal`, `exists_extensionM`), so the
candidate model is computable for every order whose comparison is primitive recursive and every
selection a program decides (`computable_noMissing`); for a finite signature, numbered as in
`GeneralTerms`, `computable_noMissing_finite`. Saturation is not needed.
-/

@[expose] public section

set_option autoImplicit false

open Mettapedia.Logic.LP (LPSignature GroundTerm Term)
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.Superposition
open Mettapedia.Logic.SaturatedModels.RecognizableSaturation.GeneralTerms
open _root_.Relation (ReflTransGen)

namespace Mettapedia.Logic.SaturatedModels.RecognizableSaturation.General

universe u v

section Partial

set_option linter.concreteInstances false

variable {σ : LPSignature.{u, u, v, u}} [LinearOrder (GroundTerm σ)] [WellFoundedLT (GroundTerm σ)]
  [GroundSimplification σ]

variable {N : Set (Clause (GroundTerm σ))}

/-- **`producesB` decides production from a table that lists only the terms of the clause.** -/
theorem producesB_iff_partial {tab : List ((GroundTerm σ) × (GroundTerm σ))} {s r : (GroundTerm σ)} {D : Clause (GroundTerm σ)}
    (hargs : withArgs tab s = s) (irr : ∀ v, ¬ Rw (candidateBelow N s) s v)
    (hk : ∀ M ∈ D, ∀ w, (w = M.lhs ∨ w = M.rhs) → w < s → IsNormal (candidateBelow N s) w (look tab w))
    (hr : r < s → IsNormal (candidateBelow N s) r (look tab r)) :
    producesB tab s D r = true ↔ Produces (candidateBelow N s) D s r := by
  have hval : ∀ M ∈ D, ∀ w, (w = M.lhs ∨ w = M.rhs) → w ≤ s →
      IsNormal (candidateBelow N s) w (valBelow tab s w) := by
    intro M hM w hw hle
    unfold valBelow
    split
    · next e =>
      subst e
      unfold nfBelow
      simp only [hargs, ↓reduceIte]
      exact ⟨.refl, irr⟩
    · next e => exact hk M hM w hw (lt_of_le_of_ne hle e)
  have hholds : ∀ M ∈ D, M.lhs ≤ s →
      (holdsVal (valBelow tab s) M = true ↔ M.Holds (Joins (candidateBelow N s))) := by
    intro M hM hle
    have conf := candidateBelow_confluent (N := N) s
    have key := joins_iff_normal conf (hval M hM _ (Or.inl rfl) hle)
      (hval M hM _ (Or.inr rfl) (M.oriented.trans hle))
    unfold holdsVal Lit.Holds
    cases M.negative <;> simp [key]
  unfold producesB
  split
  · next h =>
    simp only [Bool.and_eq_true, decide_eq_true_eq]
    constructor
    · rintro ⟨⟨⟨⟨mem, strict⟩, false_in⟩, -⟩, rest⟩
      have max : ∀ M ∈ D, M ≤ Lit.pos s r h.le := by
        intro M inD
        by_cases e : M = Lit.pos s r h.le
        · exact e.le
        · exact (strict M ((Multiset.mem_erase_of_ne e).mpr inD)).le
      have small : ∀ M ∈ D, M.lhs ≤ s := fun M inD => Lit.lhs_le_of_le (max M inD)
      refine ⟨h, mem, strict, ?_, irr, ?_⟩
      · rintro ⟨M, inD, holds⟩
        have := false_in M inD
        rw [(hholds M inD (small M inD)).mpr holds] at this
        exact Bool.noConfusion this
      · rintro ⟨M, inRest, holds⟩
        have inD := Multiset.mem_of_mem_erase inRest
        have lt := strict M inRest
        rcases (small M inD).lt_or_eq with hl | hl
        · have hrhs := M.oriented.trans_lt hl
          have holds' : M.Holds (Joins (candidateBelow N s)) := by
            unfold Lit.Holds at holds ⊢
            by_cases hneg : M.negative = true
            · simp only [hneg, ↓reduceIte] at holds ⊢
              exact fun j => holds ((joins_extended_iff h hl hrhs).mpr j)
            · simp only [hneg, Bool.false_eq_true, ↓reduceIte] at holds ⊢
              exact (joins_extended_iff h hl hrhs).mp holds
          have := false_in M inD
          rw [(hholds M inD hl.le).mpr holds'] at this
          exact Bool.noConfusion this
        · rcases Lit.le_pos_iff.mp lt.le with h' | ⟨-, sign, rhs⟩
          · exact absurd hl h'.ne
          have hrhs : M.rhs < r := lt_of_le_of_ne rhs fun e => lt.ne (Lit.ext hl sign e)
          have holds' : Joins (candidateBelow N s) r M.rhs := by
            have := (Lit.holds_of_positive sign).mp holds
            rw [hl] at this
            exact (joins_extended_top h (hrhs.trans h) irr).mp this
          have hlook := (joins_iff_normal (candidateBelow_confluent s) (hr h)
            (hk M inD M.rhs (Or.inr rfl) (hrhs.trans h))).mp holds'
          exact rest M inRest hl hlook
    · intro p
      have max := p.max
      have small : ∀ M ∈ D, M.lhs ≤ s := fun M inD => Lit.lhs_le_of_le (max M inD)
      refine ⟨⟨⟨⟨p.mem, p.strict⟩, ?_⟩, hargs⟩, ?_⟩
      · intro M inD
        cases hv : holdsVal (valBelow tab s) M
        · rfl
        · exact absurd ⟨M, inD, (hholds M inD (small M inD)).mp hv⟩ p.falseIn
      · intro M inRest hl hlook
        have inD := Multiset.mem_of_mem_erase inRest
        have lt := p.strict M inRest
        rcases Lit.le_pos_iff.mp lt.le with h' | ⟨-, sign, rhs⟩
        · exact absurd hl h'.ne
        have hrhs : M.rhs < r := lt_of_le_of_ne rhs fun e => lt.ne (Lit.ext hl sign e)
        have join : Joins (candidateBelow N s) r M.rhs :=
          (joins_iff_normal (candidateBelow_confluent s) (hr h)
            (hk M inD M.rhs (Or.inr rfl) (hrhs.trans h))).mpr hlook
        apply p.rest
        refine ⟨M, inRest, (Lit.holds_of_positive sign).mpr ?_⟩
        rw [hl]
        exact (joins_extended_top h (hrhs.trans h) p.irreducible).mpr join
  · next h =>
    simp only [Bool.false_eq_true, false_iff]
    exact fun p => h p.decreasing

/-! ## A production test that does not look at the arguments -/

/-- The value of `u` over the rules below `s`, if the arguments of `s` are normal. -/
def valTop (tab : List ((GroundTerm σ) × (GroundTerm σ))) (s u : (GroundTerm σ)) : (GroundTerm σ) := if u = s then s else look tab u

/-- `producesT` without the test that the arguments of `s` are normal. -/
def prodT (tab : List ((GroundTerm σ) × (GroundTerm σ))) (s : (GroundTerm σ)) (D : List (Trip σ)) (r : (GroundTerm σ)) : Bool :=
  decide (r < s) && decide ((false, s, r) ∈ D) && decide (D.count (false, s, r) = 1) &&
    decide (∀ M ∈ D, M ≠ (false, s, r) → tripLt M (false, s, r)) &&
    decide (∀ M ∈ D, holdsT (valTop tab s) M = false) &&
    decide (∀ M ∈ D, M ≠ (false, s, r) → M.2.1 = s → look tab r ≠ look tab M.2.2)

omit [WellFoundedLT (GroundTerm σ)] [GroundSimplification σ] in
theorem prodT_eq {tab : List ((GroundTerm σ) × (GroundTerm σ))} {s : (GroundTerm σ)} (hargs : withArgs tab s = s) (D : List (Trip σ)) (r : (GroundTerm σ)) :
    prodT tab s D r = producesT tab s D r := by
  have hv : valTop tab s = valBelow tab s := by
    funext u
    unfold valTop valBelow nfBelow
    simp only [hargs, ↓reduceIte]
  unfold prodT producesT
  rw [hv]
  simp [hargs]

end Partial

/-! ## The least element of a list -/

section Least

set_option linter.concreteInstances false

variable {σ : LPSignature.{u, u, v, u}} [LinearOrder (GroundTerm σ)]

/-- The least element of a list of terms. -/
def minOpt (l : List (GroundTerm σ)) : Option (GroundTerm σ) :=
  l.foldr (fun v acc => some (match acc with | none => v | some w => min v w)) none

theorem minOpt_spec : ∀ {l : List (GroundTerm σ)} {v : (GroundTerm σ)}, minOpt l = some v ↔ v ∈ l ∧ ∀ w ∈ l, v ≤ w
  | [], v => by simp [minOpt]
  | a :: l, v => by
    have ih := @minOpt_spec l
    unfold minOpt at ih ⊢
    simp only [List.foldr_cons, Option.some.injEq, List.mem_cons, forall_eq_or_imp]
    cases h : l.foldr (fun v acc => some (match acc with | none => v | some w => min v w)) none with
    | none =>
      have hl : l = [] := by
        cases l with
        | nil => rfl
        | cons b l => simp at h
      subst hl
      simp only [List.not_mem_nil, or_false, IsEmpty.forall_iff, implies_true, and_true]
      exact ⟨fun e => ⟨e.symm, e ▸ le_rfl⟩, fun ⟨e, _⟩ => e.symm⟩
    | some w =>
      have hw := (ih (v := w)).mp h
      simp only
      constructor
      · intro e
        subst e
        rcases le_total a w with haw | haw
        · rw [min_eq_left haw]
          exact ⟨Or.inl rfl, le_rfl, fun x hx => haw.trans (hw.2 x hx)⟩
        · rw [min_eq_right haw]
          exact ⟨Or.inr hw.1, haw, hw.2⟩
      · rintro ⟨hv, hva, hvl⟩
        rcases hv with rfl | hv
        · exact min_eq_left (hvl w hw.1)
        · exact le_antisymm (min_le_iff.mpr (Or.inr (hw.2 v hv))) (le_min hva (hvl w hw.1)) |>.symm.trans
            (le_antisymm (hw.2 v hv) (hvl w hw.1) ▸ rfl) |>.symm

theorem minOpt_none {l : List (GroundTerm σ)} : minOpt l = none ↔ l = [] := by
  cases l with
  | nil => simp [minOpt]
  | cons a l => simp [minOpt]

end Least

/-! ## The clauses that can give a rule at a term -/

section Cands

set_option linter.concreteInstances false

variable {σ : LPSignature.{u, u, v, u}} [LinearOrder (GroundTerm σ)] [WellFoundedLT (GroundTerm σ)]
  [GroundSimplification σ] [DecidableEq σ.vars]

/-- **No missing variables**: in every data instance without selection, the larger side of every
positive literal contains every variable of the clause. -/
def NoMissing (P : GroundTerm σ → Prop) (S : Selection (GroundTerm σ)) (F : List (VClause σ)) : Prop :=
  ∀ C ∈ F, ∀ θ : σ.vars → (GroundTerm σ), (∀ x, P (θ x)) → S.sel (VClause.inst θ C) = none → ∀ l ∈ C, l.1 = false →
    (termInst θ l.2.2 < termInst θ l.2.1 → ∀ x ∈ VClause.vars C, x ∈ termVars l.2.1) ∧
    (termInst θ l.2.1 < termInst θ l.2.2 → ∀ x ∈ VClause.vars C, x ∈ termVars l.2.2)

/-- The data instances without selection whose values are subterms of `u`, as lists of triples. -/
def candsAt (P : GroundTerm σ → Prop) [DecidablePred P] (d : GroundTerm σ) (F : List (VClause σ)) (sel : List (Trip σ) → Bool) (u : (GroundTerm σ)) : List (List (Trip σ)) :=
  F.flatMap fun C => (tuplesOf (subterms u) (VClause.vars C).length).filterMap fun vals =>
    if (∀ w ∈ vals, P w) ∧ sel (instL d C vals) = true then some (instL d C vals) else none

/-- The right sides of their literals. -/
def rhsCands (cands : List (List (Trip σ))) : List (GroundTerm σ) := cands.flatMap fun D => D.map fun x => x.2.2

/-- **The rule at `u`**: the least right side produced by a listed clause. -/
def ruleTD (P : GroundTerm σ → Prop) [DecidablePred P] (d : GroundTerm σ) (F : List (VClause σ)) (sel : List (Trip σ) → Bool) (tab : List ((GroundTerm σ) × (GroundTerm σ))) (u : (GroundTerm σ)) : Option (GroundTerm σ) :=
  minOpt ((rhsCands (candsAt P d F sel u)).filter fun v => (candsAt P d F sel u).any fun D => prodT tab u D v)

variable {P : GroundTerm σ → Prop} [DecidablePred P] {d : GroundTerm σ}
variable {S : Selection (GroundTerm σ)} {F : List (VClause σ)} {sel : List (Trip σ) → Bool}

omit [WellFoundedLT (GroundTerm σ)] [GroundSimplification σ] in
theorem mem_candsAt (hd : P d) (hsel : ∀ D, sel D = true ↔ S.sel (clauseOf D) = none) {u : (GroundTerm σ)} {D : List (Trip σ)}
    (h : D ∈ candsAt P d F sel u) : clauseOf D ∈ free S (instances P F) ∧ ∀ x ∈ D, Normal x := by
  obtain ⟨C, hC, hD⟩ := List.mem_flatMap.mp h
  obtain ⟨vals, hvals, hif⟩ := List.mem_filterMap.mp hD
  split at hif
  · next hc =>
    cases hif
    exact ⟨⟨⟨C, hC, θL (VClause.vars C) vals d, θL_P hc.1 hd, clauseOf_instL d C vals⟩, (hsel _).mp hc.2⟩,
      normal_instL d C vals⟩
  · cases hif

omit [WellFoundedLT (GroundTerm σ)] [GroundSimplification σ] in
/-- **Every clause that can give a rule at `u` is listed**, if no variables are missing. -/
theorem candsAt_complete (hsel : ∀ D, sel D = true ↔ S.sel (clauseOf D) = none) (hnm : NoMissing P S F)
    {u v : (GroundTerm σ)} (hvu : v < u) {D' : Clause (GroundTerm σ)} (hD' : D' ∈ free S (instances P F))
    (hmem : Lit.pos u v hvu.le ∈ D') : ∃ D ∈ candsAt P d F sel u, clauseOf D = D' := by
  obtain ⟨⟨C, hC, θ, hθ, rfl⟩, hfree⟩ := hD'
  have hm : Lit.pos u v hvu.le ∈
      ((C.map fun l => Lit.make l.1 (termInst θ l.2.1) (termInst θ l.2.2) : List _) : Multiset _) := hmem
  rw [Multiset.mem_coe, List.mem_map] at hm
  obtain ⟨l, hl, heq⟩ := hm
  have hneg : l.1 = false := congrArg Lit.negative heq
  have hmax : max (termInst θ l.2.1) (termInst θ l.2.2) = u := congrArg Lit.lhs heq
  have hmin : min (termInst θ l.2.1) (termInst θ l.2.2) = v := congrArg Lit.rhs heq
  have hvars : ∀ x ∈ VClause.vars C, θ x ∈ subterms u := by
    intro x hx
    obtain ⟨h1, h2⟩ := hnm C hC θ hθ hfree l hl hneg
    rcases lt_trichotomy (termInst θ l.2.2) (termInst θ l.2.1) with hlt | heq' | hgt
    · rw [max_eq_left hlt.le] at hmax
      rw [← hmax]
      exact value_mem_subterms θ _ (h1 hlt x hx)
    · rw [heq', max_self] at hmax
      rw [heq', min_self] at hmin
      exact absurd (hmax ▸ hmin ▸ hvu) (lt_irrefl _)
    · rw [max_eq_right hgt.le] at hmax
      rw [← hmax]
      exact value_mem_subterms θ _ (h2 hgt x hx)
  have hlen : ((VClause.vars C).map θ).length = (VClause.vars C).length := by simp
  have hinst : clauseOf (instL d C ((VClause.vars C).map θ)) = VClause.inst θ C := by
    rw [clauseOf_instL]
    apply VClause.inst_congr
    intro x hx
    exact θL_map θ d hx
  refine ⟨instL d C ((VClause.vars C).map θ), ?_, hinst⟩
  refine List.mem_flatMap.mpr ⟨C, hC, List.mem_filterMap.mpr ⟨(VClause.vars C).map θ,
    mem_tuplesOf.mpr ⟨hlen, fun w hw => ?_⟩, ?_⟩⟩
  · obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hw
    exact hvars x hx
  · have hc : (∀ w ∈ (VClause.vars C).map θ, P w) ∧ sel (instL d C ((VClause.vars C).map θ)) = true :=
      ⟨fun w hw => by obtain ⟨x, -, rfl⟩ := List.mem_map.mp hw; exact hθ x, (hsel _).mpr (hinst ▸ hfree)⟩
    exact ite_eq_left_iff.mpr fun h => absurd hc h

/-- **The rule at `u` is that of the candidate system**, if the arguments of `u` are normal, the table
holds normal forms of the smaller terms of the listed clauses, and no variables are missing. -/
theorem ruleTD_iff (hd : P d) (hsel : ∀ D, sel D = true ↔ S.sel (clauseOf D) = none) (hnm : NoMissing P S F)
    {tab : List ((GroundTerm σ) × (GroundTerm σ))} {u v : (GroundTerm σ)} (hargs : withArgs tab u = u)
    (irr : ∀ w, ¬ Rw (candidateBelow (free S (instances P F)) u) u w)
    (hk : ∀ D ∈ candsAt P d F sel u, ∀ x ∈ D, ∀ w, (w = x.2.1 ∨ w = x.2.2) → w < u →
      IsNormal (candidateBelow (free S (instances P F)) u) w (look tab w)) :
    ruleTD P d F sel tab u = some v ↔ candidate (free S (instances P F)) u v := by
  have hprod : ∀ D ∈ candsAt P d F sel u, ∀ r ∈ rhsCands (candsAt P d F sel u),
      (prodT tab u D r = true ↔ Produces (candidateBelow (free S (instances P F)) u) (clauseOf D) u r) := by
    intro D hD r hr
    obtain ⟨_, hnorm⟩ := mem_candsAt hd hsel hD
    rw [prodT_eq hargs, producesT_eq tab u hnorm]
    refine producesB_iff_partial hargs irr ?_ ?_
    · intro M hM w hw hwu
      obtain ⟨x, hx, rfl⟩ := List.mem_map.mp (Multiset.mem_coe.mp hM)
      rw [litOf_of_normal (hnorm x hx)] at hw
      exact hk D hD x hx w hw hwu
    · intro hru
      obtain ⟨D'', hD'', hr'⟩ := List.mem_flatMap.mp hr
      obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hr'
      exact hk D'' hD'' x hx _ (Or.inr rfl) hru
  have hat : ∀ r, ProducesAt (free S (instances P F)) u r ↔
      r ∈ rhsCands (candsAt P d F sel u) ∧ ∃ D ∈ candsAt P d F sel u, prodT tab u D r = true := by
    intro r
    constructor
    · rintro ⟨D', hD', p⟩
      obtain ⟨D, hD, rfl⟩ := candsAt_complete hsel hnm p.decreasing hD' p.mem
      have hnorm := (mem_candsAt hd hsel hD).2
      have hrmem : r ∈ rhsCands (candsAt P d F sel u) := by
        have hm := p.mem
        rw [pos_eq_litOf p.decreasing] at hm
        obtain ⟨x, hx, hxe⟩ := List.mem_map.mp (Multiset.mem_coe.mp hm)
        have := (litOf_inj (hnorm x hx) (show Normal (false, u, r) from p.decreasing.le)).mp hxe
        subst this
        exact List.mem_flatMap.mpr ⟨D, hD, List.mem_map.mpr ⟨_, hx, rfl⟩⟩
      exact ⟨hrmem, D, hD, (hprod D hD r hrmem).mpr p⟩
    · rintro ⟨hr, D, hD, hp⟩
      exact ⟨clauseOf D, (mem_candsAt hd hsel hD).1, (hprod D hD r hr).mp hp⟩
  unfold ruleTD
  rw [minOpt_spec, candidate_iff_least]
  simp only [List.mem_filter, List.any_eq_true]
  constructor
  · rintro ⟨⟨hv, D, hD, hp⟩, hmin⟩
    refine ⟨(hat v).mpr ⟨hv, D, hD, hp⟩, fun r' hr' hpr' => ?_⟩
    obtain ⟨hr'm, D', hD', hp'⟩ := (hat r').mp hpr'
    exact absurd (hmin r' ⟨hr'm, D', hD', hp'⟩) (not_le.mpr hr')
  · rintro ⟨hpv, hleast⟩
    obtain ⟨hv, D, hD, hp⟩ := (hat v).mp hpv
    refine ⟨⟨hv, D, hD, hp⟩, fun w ⟨hw, D', hD', hp'⟩ => ?_⟩
    by_contra hlt
    exact hleast w (not_le.mp hlt) ((hat w).mpr ⟨hw, D', hD', hp'⟩)

/-! ## The rule depends only on the smaller terms of the listed clauses -/

omit [WellFoundedLT (GroundTerm σ)] [GroundSimplification σ] [DecidableEq σ.vars] in
theorem tripLt_pos_iff {x : (Trip σ)} {s r : (GroundTerm σ)} :
    tripLt x (false, s, r) ↔ x.2.1 < s ∨ (x.2.1 = s ∧ x.1 = false ∧ x.2.2 < r) := by
  obtain ⟨b, a, c⟩ := x
  unfold tripLt
  cases b <;> simp

omit [WellFoundedLT (GroundTerm σ)] [GroundSimplification σ] [DecidableEq σ.vars] in
theorem prodT_congr {tab tab' : List ((GroundTerm σ) × (GroundTerm σ))} {s r : (GroundTerm σ)} {D : List (Trip σ)} (hD : ∀ x ∈ D, Normal x)
    (h : ∀ x ∈ D, ∀ w, (w = x.2.1 ∨ w = x.2.2) → w < s → look tab w = look tab' w) :
    prodT tab s D r = prodT tab' s D r := by
  have key : ∀ {t₁ t₂ : List ((GroundTerm σ) × (GroundTerm σ))}, (∀ x ∈ D, ∀ w, (w = x.2.1 ∨ w = x.2.2) → w < s → look t₁ w = look t₂ w) →
      prodT t₁ s D r = true → prodT t₂ s D r = true := by
    intro t₁ t₂ h12 hp
    unfold prodT at hp ⊢
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hp ⊢
    obtain ⟨⟨⟨⟨⟨hrs, hmem⟩, hcount⟩, hmax⟩, hholds⟩, hrest⟩ := hp
    have hsides : ∀ M ∈ D, M.2.1 ≤ s := by
      intro M hM
      by_cases e : M = (false, s, r)
      · rw [e]
      · rcases tripLt_pos_iff.mp (hmax M hM e) with h1 | ⟨h1, -⟩
        · exact h1.le
        · exact h1.le
    have hval : ∀ M ∈ D, ∀ w, (w = M.2.1 ∨ w = M.2.2) → valTop t₁ s w = valTop t₂ s w := by
      intro M hM w hw
      have hws : w ≤ s := by
        rcases hw with rfl | rfl
        · exact hsides M hM
        · exact (hD M hM).trans (hsides M hM)
      unfold valTop
      by_cases e : w = s
      · simp [e]
      · simp only [e, ↓reduceIte]
        exact h12 M hM w hw (lt_of_le_of_ne hws e)
    refine ⟨⟨⟨⟨⟨hrs, hmem⟩, hcount⟩, hmax⟩, fun M hM => ?_⟩, fun M hM hne hls => ?_⟩
    · have := hholds M hM
      unfold holdsT at this ⊢
      rwa [← hval M hM _ (Or.inl rfl), ← hval M hM _ (Or.inr rfl)]
    · have e1 := h12 _ hmem r (Or.inr rfl) hrs
      rcases tripLt_pos_iff.mp (hmax M hM hne) with h1 | ⟨-, -, h2⟩
      · exact absurd hls h1.ne
      · have e2 := h12 M hM _ (Or.inr rfl) (h2.trans hrs)
        rw [← e1, ← e2]
        exact hrest M hM hne hls
  rw [Bool.eq_iff_iff]
  exact ⟨key h, key fun x hx w hw hws => (h x hx w hw hws).symm⟩

/-- The terms of the listed clauses at `u`. -/
def sidesAt (P : GroundTerm σ → Prop) [DecidablePred P] (d : GroundTerm σ) (F : List (VClause σ)) (sel : List (Trip σ) → Bool) (u : (GroundTerm σ)) : List (GroundTerm σ) :=
  (candsAt P d F sel u).flatMap fun D => D.flatMap fun x => [x.2.1, x.2.2]

omit [WellFoundedLT (GroundTerm σ)] [GroundSimplification σ] in
theorem mem_sidesAt {u : (GroundTerm σ)} {D : List (Trip σ)} (hD : D ∈ candsAt P d F sel u) {x : (Trip σ)} (hx : x ∈ D) {w : (GroundTerm σ)}
    (hw : w = x.2.1 ∨ w = x.2.2) : w ∈ sidesAt P d F sel u :=
  List.mem_flatMap.mpr ⟨D, hD, List.mem_flatMap.mpr ⟨x, hx, by rcases hw with rfl | rfl <;> simp⟩⟩

omit [WellFoundedLT (GroundTerm σ)] [GroundSimplification σ] in
theorem ruleTD_congr (hd : P d) (hsel : ∀ D, sel D = true ↔ S.sel (clauseOf D) = none) {tab tab' : List ((GroundTerm σ) × (GroundTerm σ))} {u : (GroundTerm σ)}
    (h : ∀ w ∈ sidesAt P d F sel u, w < u → look tab w = look tab' w) :
    ruleTD P d F sel tab u = ruleTD P d F sel tab' u := by
  unfold ruleTD
  congr 1
  apply List.filter_congr
  intro v _
  apply any_congr_mem
  intro D hD
  exact prodT_congr (mem_candsAt hd hsel hD).2 fun x hx w hw hwu => h w (mem_sidesAt hD hx hw) hwu

/-! ## Tables -/

/-- **A correct entry**: the arguments of the term are listed, and so are the smaller terms of the
clauses listed at the term with listed arguments; the value is the listed value of the rule there, or
that term if there is no rule. -/
def entryM (P : GroundTerm σ → Prop) [DecidablePred P] (d : GroundTerm σ) (F : List (VClause σ)) (sel : List (Trip σ) → Bool) (tab : List ((GroundTerm σ) × (GroundTerm σ))) (e : (GroundTerm σ) × (GroundTerm σ)) : Prop :=
  (∀ s ∈ argList e.1, (tab.lookup s).isSome = true) ∧
    (∀ w ∈ sidesAt P d F sel (withLook tab e.1), w < withLook tab e.1 → (tab.lookup w).isSome = true) ∧
    ((ruleTD P d F sel tab (withLook tab e.1) = none ∧ e.2 = withLook tab e.1) ∨
      ((ruleTD P d F sel tab (withLook tab e.1)).isSome = true ∧
        tab.lookup ((ruleTD P d F sel tab (withLook tab e.1)).getD e.1) = some e.2))

def ValidM (P : GroundTerm σ → Prop) [DecidablePred P] (d : GroundTerm σ) (F : List (VClause σ)) (sel : List (Trip σ) → Bool) (tab : List ((GroundTerm σ) × (GroundTerm σ))) : Prop :=
  ∀ e ∈ tab, entryM P d F sel tab e

omit [LinearOrder (GroundTerm σ)] [WellFoundedLT (GroundTerm σ)] [GroundSimplification σ] [DecidableEq σ.vars] in
theorem root_of_args {R : (GroundTerm σ) → (GroundTerm σ) → Prop} {u w : (GroundTerm σ)} (hn : ∀ s ∈ argList u, ∀ v, ¬ Rw R s v)
    (st : Rw R u w) : R u w := by
  cases u with
  | const c => exact rw_const_root st
  | app f args => exact rw_root_of_args (fun i v => hn (args i) (List.mem_ofFn.mpr ⟨i, rfl⟩) v) st

omit [GroundSimplification σ] [DecidableEq σ.vars] in
theorem irr_below {N : Set (Clause (GroundTerm σ))} {u : (GroundTerm σ)} (h : ∀ s ∈ argList u, ∀ v, ¬ Rw (candidate N) s v) :
    ∀ w, ¬ Rw (candidateBelow N u) u w := by
  intro w st
  have hn : ∀ s ∈ argList u, ∀ v, ¬ Rw (candidateBelow N u) s v := by
    intro s hs v st'
    obtain ⟨c, l, r, rule, e1, e2⟩ := st'
    exact h s hs _ ⟨c, l, r, rule.1, e1, e2⟩
  exact lt_irrefl _ (root_of_args hn st).2

omit [LinearOrder (GroundTerm σ)] [WellFoundedLT (GroundTerm σ)] [GroundSimplification σ] [DecidableEq σ.vars] in
theorem eq_of_normal_self {R : (GroundTerm σ) → (GroundTerm σ) → Prop} {n m : (GroundTerm σ)} (h : IsNormal R n m) (irr : ∀ v, ¬ Rw R n v) :
    m = n := by
  cases h.1.cases_head with
  | inl e => exact e.symm
  | inr st => obtain ⟨v, s1, -⟩ := st; exact absurd s1 (irr v)

omit [WellFoundedLT (GroundTerm σ)] [GroundSimplification σ] [DecidableEq σ.vars] in
theorem withLook_steps {R : (GroundTerm σ) → (GroundTerm σ) → Prop} {tab : List ((GroundTerm σ) × (GroundTerm σ))} {t : (GroundTerm σ)}
    (hk : ∀ s ∈ argList t, (tab.lookup s).isSome = true)
    (hN : ∀ s ∈ argList t, ∀ m, (s, m) ∈ tab → IsNormal R s m) :
    ReflTransGen (Rw R) t (withLook tab t) ∧ ∀ s ∈ argList (withLook tab t), ∀ v, ¬ Rw R s v := by
  cases t with
  | const c => exact ⟨.refl, by simp [withLook, argList]⟩
  | app f args =>
    have hn : ∀ i, IsNormal R (args i) (lk tab (args i)) := by
      intro i
      have hmem : args i ∈ argList (GroundTerm.app f args) := List.mem_ofFn.mpr ⟨i, rfl⟩
      obtain ⟨m, hm⟩ := Option.isSome_iff_exists.mp (hk _ hmem)
      have := hN _ hmem m (mem_of_lookup hm)
      simpa [lk, hm] using this
    refine ⟨steps_args fun i => (hn i).1, fun s hs v => ?_⟩
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hs
    exact (hn i).2 v

omit [DecidableEq σ.vars] in
theorem withArgs_self {R : (GroundTerm σ) → (GroundTerm σ) → Prop} {tab : List ((GroundTerm σ) × (GroundTerm σ))} {u : (GroundTerm σ)} (hirr : ∀ s ∈ argList u, ∀ v, ¬ Rw R s v)
    (hsound : ∀ s ∈ argList u, ∀ m, (s, m) ∈ tab → IsNormal R s m) : withArgs tab u = u := by
  cases u with
  | const c => rfl
  | app f args =>
    simp only [withArgs]
    congr 1
    funext i
    have hmem : args i ∈ argList (GroundTerm.app f args) := List.mem_ofFn.mpr ⟨i, rfl⟩
    rw [look_eq_lookup]
    cases hl : tab.lookup (args i) with
    | none => rfl
    | some m => exact eq_of_normal_self (hsound _ hmem m (mem_of_lookup hl)) (hirr _ hmem)

/-- **In a valid table every value is a normal form in the model.** -/
theorem validM_normal (hd : P d) (hsel : ∀ D, sel D = true ↔ S.sel (clauseOf D) = none) (hnm : NoMissing P S F)
    {tab : List ((GroundTerm σ) × (GroundTerm σ))} (hv : ValidM P d F sel tab) :
    ∀ t n, (t, n) ∈ tab → IsNormal (candidate (free S (instances P F))) t n := by
  intro t
  induction t using WellFoundedLT.induction with
  | ind t ih =>
  intro n hmem
  have hok : entryM P d F sel tab (t, n) := hv _ hmem
  obtain ⟨hargs, hsides, hroot⟩ := hok
  dsimp only at hargs hsides hroot
  obtain ⟨hsteps, hnargs⟩ := withLook_steps hargs fun s hs m hm => ih s (argList_lt hs) m hm
  have hle : withLook tab t ≤ t := steps_le (fun _ _ rule => candidate_decreasing rule) hsteps
  have hwa : withArgs tab (withLook tab t) = withLook tab t :=
    withArgs_self hnargs fun s hs m hm => ih s (lt_of_lt_of_le (argList_lt hs) hle) m hm
  have hk : ∀ D ∈ candsAt P d F sel (withLook tab t), ∀ x ∈ D, ∀ w, (w = x.2.1 ∨ w = x.2.2) → w < withLook tab t →
      IsNormal (candidateBelow (free S (instances P F)) (withLook tab t)) w (look tab w) := by
    intro D hD x hx w hw hwu
    obtain ⟨m, hm⟩ := Option.isSome_iff_exists.mp (hsides w (mem_sidesAt hD hx hw) hwu)
    have := ih w (lt_of_lt_of_le hwu hle) m (mem_of_lookup hm)
    rw [look_eq_lookup, hm, Option.getD_some]
    exact (normal_below_iff hwu).mpr this
  have hrule := fun v => ruleTD_iff hd hsel hnm (v := v) hwa (irr_below hnargs) hk
  rcases hroot with ⟨hnone, rfl⟩ | ⟨hsome, hlook⟩
  · refine ⟨hsteps, fun w step => ?_⟩
    have := (hrule w).mpr (root_of_args hnargs step)
    rw [hnone] at this
    cases this
  · obtain ⟨v, hv'⟩ := Option.isSome_iff_exists.mp hsome
    rw [hv', Option.getD_some] at hlook
    have hcv := (hrule v).mp hv'
    have hvn := ih v (lt_of_lt_of_le (candidate_decreasing hcv) hle) n (mem_of_lookup hlook)
    exact ⟨(hsteps.tail ⟨.hole, _, _, hcv, rfl, rfl⟩).trans hvn.1, hvn.2⟩

theorem entryM_append (hd : P d) (hsel : ∀ D, sel D = true ↔ S.sel (clauseOf D) = none) {tab extra : List ((GroundTerm σ) × (GroundTerm σ))}
    {e : (GroundTerm σ) × (GroundTerm σ)} (h : entryM P d F sel tab e) : entryM P d F sel (tab ++ extra) e := by
  obtain ⟨hargs, hsides, hroot⟩ := h
  have hsame : withLook (tab ++ extra) e.1 = withLook tab e.1 :=
    withLook_congr fun s hs => lookup_append_of_isSome (hargs s hs)
  have hrule : ruleTD P d F sel (tab ++ extra) (withLook tab e.1) = ruleTD P d F sel tab (withLook tab e.1) :=
    ruleTD_congr hd hsel fun w hw hwu => by
      rw [look_eq_lookup, look_eq_lookup, lookup_append_of_isSome (hsides w hw hwu)]
  refine ⟨fun s hs => by rw [lookup_append_of_isSome (hargs s hs)]; exact hargs s hs, ?_, ?_⟩
  · rw [hsame]
    intro w hw hwu
    rw [lookup_append_of_isSome (hsides w hw hwu)]
    exact hsides w hw hwu
  · rw [hsame, hrule]
    rcases hroot with h1 | ⟨h2, h3⟩
    · exact Or.inl h1
    · exact Or.inr ⟨h2, by rw [lookup_append_of_isSome (by rw [h3]; rfl), h3]⟩

theorem validM_append (hd : P d) (hsel : ∀ D, sel D = true ↔ S.sel (clauseOf D) = none) {tab extra : List ((GroundTerm σ) × (GroundTerm σ))}
    (hv : ValidM P d F sel tab) (hextra : ∀ e ∈ extra, entryM P d F sel (tab ++ extra) e) : ValidM P d F sel (tab ++ extra) := by
  intro e he
  rcases List.mem_append.mp he with he | he
  · exact entryM_append hd hsel (hv e he)
  · exact hextra e he

/-- **Every term can be added to a valid table.** -/
theorem exists_extensionM (hd : P d) (hsel : ∀ D, sel D = true ↔ S.sel (clauseOf D) = none) (hnm : NoMissing P S F) :
    ∀ (t : (GroundTerm σ)) (tab : List ((GroundTerm σ) × (GroundTerm σ))), ValidM P d F sel tab →
      ∃ extra, ValidM P d F sel (tab ++ extra) ∧ ((tab ++ extra).lookup t).isSome = true := by
  intro t
  induction t using WellFoundedLT.induction with
  | ind t ih =>
  intro tab hv
  by_cases hk : (tab.lookup t).isSome = true
  · exact ⟨[], by simpa using hv, by simpa using hk⟩
  have hlist : ∀ ss : List (GroundTerm σ), (∀ s ∈ ss, s < t) → ∀ tab : List ((GroundTerm σ) × (GroundTerm σ)), ValidM P d F sel tab →
      ∃ extra, ValidM P d F sel (tab ++ extra) ∧ ∀ s ∈ ss, ((tab ++ extra).lookup s).isSome = true := by
    intro ss
    induction ss with
    | nil => intro _ tab hv; exact ⟨[], by simpa using hv, by simp⟩
    | cons s ss ihs =>
      intro hlt tab hv
      obtain ⟨e1, hv1, hk1⟩ := ih s (hlt s List.mem_cons_self) tab hv
      obtain ⟨e2, hv2, hk2⟩ := ihs (fun s' hs' => hlt s' (List.mem_cons_of_mem _ hs')) (tab ++ e1) hv1
      refine ⟨e1 ++ e2, by simpa using hv2, fun s' hs' => ?_⟩
      rw [← List.append_assoc]
      rcases List.mem_cons.mp hs' with rfl | hs'
      · rw [lookup_append_of_isSome hk1]; exact hk1
      · exact hk2 s' hs'
  -- the arguments
  obtain ⟨e1, hv1, hk1⟩ := hlist (argList t) (fun s hs => argList_lt hs) tab hv
  obtain ⟨hsteps, hnargs⟩ := withLook_steps hk1 fun s _ m hm => validM_normal hd hsel hnm hv1 s m hm
  have hle : withLook (tab ++ e1) t ≤ t := steps_le (fun _ _ rule => candidate_decreasing rule) hsteps
  -- the smaller terms of the listed clauses
  obtain ⟨e2, hv2, hk2⟩ := hlist ((sidesAt P d F sel (withLook (tab ++ e1) t)).filter (· < withLook (tab ++ e1) t))
    (fun s hs => lt_of_lt_of_le (of_decide_eq_true (List.mem_filter.mp hs).2) hle) (tab ++ e1) hv1
  have hsides2 : ∀ w ∈ sidesAt P d F sel (withLook (tab ++ e1) t), w < withLook (tab ++ e1) t →
      ((tab ++ e1 ++ e2).lookup w).isSome = true :=
    fun w hw hwu => hk2 w (List.mem_filter.mpr ⟨hw, decide_eq_true hwu⟩)
  have hargsK : ∀ (rest : List ((GroundTerm σ) × (GroundTerm σ))), ∀ s ∈ argList t, ((tab ++ e1 ++ rest).lookup s).isSome = true :=
    fun rest s hs => by rw [lookup_append_of_isSome (hk1 s hs)]; exact hk1 s hs
  have hsame : ∀ (rest : List ((GroundTerm σ) × (GroundTerm σ))), withLook (tab ++ e1 ++ rest) t = withLook (tab ++ e1) t :=
    fun rest => withLook_congr fun s hs => lookup_append_of_isSome (hk1 s hs)
  have hsidesK : ∀ (rest : List ((GroundTerm σ) × (GroundTerm σ))), ∀ w ∈ sidesAt P d F sel (withLook (tab ++ e1) t),
      w < withLook (tab ++ e1) t → ((tab ++ e1 ++ e2 ++ rest).lookup w).isSome = true :=
    fun rest w hw hwu => by rw [lookup_append_of_isSome (hsides2 w hw hwu)]; exact hsides2 w hw hwu
  have hruleK : ∀ (rest : List ((GroundTerm σ) × (GroundTerm σ))), ruleTD P d F sel (tab ++ e1 ++ e2 ++ rest) (withLook (tab ++ e1) t) =
      ruleTD P d F sel (tab ++ e1 ++ e2) (withLook (tab ++ e1) t) :=
    fun rest => ruleTD_congr hd hsel fun w hw hwu => by
      rw [look_eq_lookup, look_eq_lookup, lookup_append_of_isSome (hsides2 w hw hwu)]
  have hnew : ∀ (pre : List ((GroundTerm σ) × (GroundTerm σ))) (n : (GroundTerm σ)), ((pre ++ [(t, n)]).lookup t).isSome = true := by
    intro pre n
    rw [List.lookup_append]
    cases pre.lookup t with
    | some x => rfl
    | none => simp
  -- the new entry
  have hentry : ∀ (rest : List ((GroundTerm σ) × (GroundTerm σ))) (n : (GroundTerm σ)),
      ((ruleTD P d F sel (tab ++ e1 ++ e2) (withLook (tab ++ e1) t) = none ∧ n = withLook (tab ++ e1) t) ∨
        ((ruleTD P d F sel (tab ++ e1 ++ e2) (withLook (tab ++ e1) t)).isSome = true ∧
          (tab ++ e1 ++ e2 ++ rest).lookup ((ruleTD P d F sel (tab ++ e1 ++ e2) (withLook (tab ++ e1) t)).getD t) =
            some n)) →
      entryM P d F sel (tab ++ e1 ++ e2 ++ rest ++ [(t, n)]) (t, n) := by
    intro rest n hcase
    have hs1 : withLook (tab ++ e1 ++ e2 ++ rest ++ [(t, n)]) t = withLook (tab ++ e1) t := by
      have := hsame (e2 ++ rest ++ [(t, n)])
      simpa only [List.append_assoc] using this
    have hr1 : ruleTD P d F sel (tab ++ e1 ++ e2 ++ rest ++ [(t, n)]) (withLook (tab ++ e1) t) =
        ruleTD P d F sel (tab ++ e1 ++ e2) (withLook (tab ++ e1) t) := by
      have := hruleK (rest ++ [(t, n)])
      simpa only [List.append_assoc] using this
    refine ⟨fun s hs => ?_, ?_, ?_⟩
    · have := hargsK (e2 ++ rest ++ [(t, n)]) s hs
      simpa only [List.append_assoc] using this
    · dsimp only
      rw [hs1]
      intro w hw hwu
      have := hsidesK (rest ++ [(t, n)]) w hw hwu
      simpa only [List.append_assoc] using this
    · dsimp only
      rw [hs1, hr1]
      rcases hcase with h1 | ⟨h2, h3⟩
      · exact Or.inl h1
      · refine Or.inr ⟨h2, ?_⟩
        rw [lookup_append_of_isSome (by rw [h3]; rfl), h3]
  cases hr : ruleTD P d F sel (tab ++ e1 ++ e2) (withLook (tab ++ e1) t) with
  | none =>
    refine ⟨e1 ++ e2 ++ [(t, withLook (tab ++ e1) t)], ?_, ?_⟩
    · have hv' := validM_append hd hsel hv2 (extra := [(t, withLook (tab ++ e1) t)]) fun e he => by
        rw [List.mem_singleton] at he
        subst he
        have := hentry [] (withLook (tab ++ e1) t) (Or.inl ⟨hr, rfl⟩)
        simpa using this
      simpa only [List.append_assoc] using hv'
    · have := hnew (tab ++ e1 ++ e2) (withLook (tab ++ e1) t)
      simpa only [List.append_assoc] using this
  | some v =>
    have hvu : v < withLook (tab ++ e1) t := by
      have hm := (minOpt_spec.mp hr).1
      obtain ⟨-, hany⟩ := List.mem_filter.mp hm
      obtain ⟨D, -, hp⟩ := List.any_eq_true.mp hany
      unfold prodT at hp
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hp
      exact hp.1.1.1.1.1
    obtain ⟨e3, hv3, hk3⟩ := ih v (lt_of_lt_of_le hvu hle) (tab ++ e1 ++ e2) hv2
    obtain ⟨n, hn⟩ := Option.isSome_iff_exists.mp hk3
    refine ⟨e1 ++ e2 ++ e3 ++ [(t, n)], ?_, ?_⟩
    · have hv' := validM_append hd hsel hv3 (extra := [(t, n)]) fun e he => by
        rw [List.mem_singleton] at he
        subst he
        exact hentry e3 n (Or.inr ⟨by rw [hr]; rfl, by rw [hr, Option.getD_some]; exact hn⟩)
      simpa only [List.append_assoc] using hv'
    · have := hnew (tab ++ e1 ++ e2 ++ e3) n
      simpa only [List.append_assoc] using this

end Cands

/-! ## Primitive recursion -/

section EffectiveM

set_option linter.concreteInstances false

variable {σ : LPSignature.{u, u, v, u}} [LinearOrder (GroundTerm σ)] [WellFoundedLT (GroundTerm σ)]
  [GroundSimplification σ] [DecidableEq σ.vars]

variable [Primcodable (GroundTerm σ)] [TermPrimrec σ]

variable (hlt : PrimrecRel fun a b : (GroundTerm σ) => a < b)
variable {P : GroundTerm σ → Prop} [DecidablePred P] (hP : PrimrecPred P) (d : GroundTerm σ)
include hlt hP

omit hP [DecidableEq σ.vars] [TermPrimrec σ] in
theorem primrec_prodT {α : Type*} [Primcodable α] {tab : α → List ((GroundTerm σ) × (GroundTerm σ))} {s : α → (GroundTerm σ)} {D : α → List (Trip σ)}
    {r : α → (GroundTerm σ)} (h1 : Primrec tab) (h2 : Primrec s) (h3 : Primrec D) (h4 : Primrec r) :
    Primrec fun a => prodT (tab a) (s a) (D a) (r a) := by
  unfold prodT
  have hx : Primrec fun a => ((false, s a, r a) : (Trip σ)) := Primrec.pair (Primrec.const false) (Primrec.pair h2 h4)
  have c1 : Primrec fun a => decide (r a < s a) := (PrimrecPred.comp hlt (Primrec.pair h4 h2)).decide
  have c2 : Primrec fun a => decide ((false, s a, r a) ∈ D a) :=
    ((PrimrecPred.comp (PrimrecRel.exists_mem_list (Primrec.eq (α := (Trip σ)))) (Primrec.pair h3 hx)).decide).of_eq
      fun a => by simp
  have c3 : Primrec fun a => decide ((D a).count (false, s a, r a) = 1) :=
    (PrimrecPred.comp Primrec.eq (Primrec.pair (primrec_count h3 hx) (Primrec.const 1))).decide
  have rel4 : PrimrecRel fun (M x : (Trip σ)) => M ≠ x → tripLt M x :=
    (PrimrecPred.or Primrec.eq (primrecRel_tripLt hlt)).of_eq fun p => by
      by_cases e : p.1 = p.2 <;> simp [e]
  have c4 : Primrec fun a => decide (∀ M ∈ D a, M ≠ (false, s a, r a) → tripLt M (false, s a, r a)) :=
    (PrimrecPred.comp (PrimrecRel.forall_mem_list rel4) (Primrec.pair h3 hx)).decide
  have hvt : ∀ {β : Type u} [Primcodable β] {tb : β → List ((GroundTerm σ) × (GroundTerm σ))} {sb ub : β → (GroundTerm σ)}, Primrec tb → Primrec sb →
      Primrec ub → Primrec fun b => valTop (tb b) (sb b) (ub b) := fun ht hs hu =>
    Primrec.ite (PrimrecPred.comp Primrec.eq (Primrec.pair hu hs)) hs (primrec_look.comp ht hu)
  have rel5 : PrimrecRel fun (M : (Trip σ)) (b : List ((GroundTerm σ) × (GroundTerm σ)) × (GroundTerm σ)) => holdsT (valTop b.1 b.2) M = false := by
    have v1 := hvt (Primrec.fst.comp (α := (Trip σ) × (List ((GroundTerm σ) × (GroundTerm σ)) × (GroundTerm σ))) Primrec.snd) (Primrec.snd.comp Primrec.snd)
      (Primrec.fst.comp (Primrec.snd.comp Primrec.fst))
    have v2 := hvt (Primrec.fst.comp (α := (Trip σ) × (List ((GroundTerm σ) × (GroundTerm σ)) × (GroundTerm σ))) Primrec.snd) (Primrec.snd.comp Primrec.snd)
      (Primrec.snd.comp (Primrec.snd.comp Primrec.fst))
    have e := PrimrecPred.comp Primrec.eq (Primrec.pair v1 v2)
    have hh : Primrec fun p : (Trip σ) × (List ((GroundTerm σ) × (GroundTerm σ)) × (GroundTerm σ)) => holdsT (valTop p.2.1 p.2.2) p.1 := by
      unfold holdsT
      refine Primrec.ite (PrimrecPred.comp Primrec.eq (Primrec.pair (Primrec.fst.comp Primrec.fst) (Primrec.const true)))
        (PrimrecPred.not e).decide e.decide |>.of_eq fun p => ?_
      cases p.1.1 <;> simp
    exact PrimrecPred.comp Primrec.eq (Primrec.pair hh (Primrec.const false))
  have c5 : Primrec fun a => decide (∀ M ∈ D a, holdsT (valTop (tab a) (s a)) M = false) :=
    (PrimrecPred.comp (PrimrecRel.forall_mem_list rel5) (Primrec.pair h3 (Primrec.pair h1 h2))).decide
  have rel7 : PrimrecRel fun (M : (Trip σ)) (b : (Trip σ) × List ((GroundTerm σ) × (GroundTerm σ)) × (GroundTerm σ) × (GroundTerm σ)) =>
      M ≠ b.1 → M.2.1 = b.2.2.1 → look b.2.1 b.2.2.2 ≠ look b.2.1 M.2.2 := by
    have e1 : PrimrecRel fun (M : (Trip σ)) (b : (Trip σ) × List ((GroundTerm σ) × (GroundTerm σ)) × (GroundTerm σ) × (GroundTerm σ)) => M = b.1 :=
      PrimrecPred.comp Primrec.eq (Primrec.pair Primrec.fst (Primrec.fst.comp Primrec.snd))
    have e2 : PrimrecRel fun (M : (Trip σ)) (b : (Trip σ) × List ((GroundTerm σ) × (GroundTerm σ)) × (GroundTerm σ) × (GroundTerm σ)) => M.2.1 = b.2.2.1 :=
      PrimrecPred.comp Primrec.eq (Primrec.pair (Primrec.fst.comp (Primrec.snd.comp Primrec.fst))
        (Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.snd))))
    have e3 : PrimrecRel fun (M : (Trip σ)) (b : (Trip σ) × List ((GroundTerm σ) × (GroundTerm σ)) × (GroundTerm σ) × (GroundTerm σ)) =>
        look b.2.1 b.2.2.2 = look b.2.1 M.2.2 :=
      PrimrecPred.comp Primrec.eq (Primrec.pair
        (primrec_look.comp (Primrec.fst.comp (Primrec.snd.comp Primrec.snd))
          (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.snd))))
        (primrec_look.comp (Primrec.fst.comp (Primrec.snd.comp Primrec.snd))
          (Primrec.snd.comp (Primrec.snd.comp Primrec.fst))))
    refine (PrimrecPred.or e1 (PrimrecPred.or (PrimrecPred.not e2) (PrimrecPred.not e3))).of_eq fun p => ?_
    by_cases a : p.1 = p.2.1 <;> by_cases b : p.1.2.1 = p.2.2.2.1 <;> simp [a, b]
  have c7 : Primrec fun a => decide (∀ M ∈ D a, M ≠ (false, s a, r a) → M.2.1 = s a →
      look (tab a) (r a) ≠ look (tab a) M.2.2) :=
    (PrimrecPred.comp (PrimrecRel.forall_mem_list rel7) (Primrec.pair h3 (Primrec.pair hx
      (Primrec.pair h1 (Primrec.pair h2 h4))))).decide
  exact Primrec.and.comp (Primrec.and.comp (Primrec.and.comp (Primrec.and.comp (Primrec.and.comp c1 c2) c3) c4) c5) c7

omit hP [WellFoundedLT (GroundTerm σ)] [GroundSimplification σ] [DecidableEq σ.vars] [TermPrimrec σ] in
theorem primrec_minOpt : Primrec (minOpt : List (GroundTerm σ) → Option (GroundTerm σ)) := by
  have h := Primrec.option_casesOn (o := fun p : (GroundTerm σ) × Option (GroundTerm σ) => p.2) (f := fun p => p.1)
    (g := fun p w => min p.1 w) Primrec.snd Primrec.fst ((primrec_min hlt).comp (Primrec.fst.comp Primrec.fst) Primrec.snd).to₂
  have hstep : Primrec fun p : (GroundTerm σ) × Option (GroundTerm σ) =>
      (some (match p.2 with | none => p.1 | some w => min p.1 w) : Option (GroundTerm σ)) :=
    (Primrec.option_some.comp h).of_eq fun p => by
      obtain ⟨v, o⟩ := p
      cases o <;> rfl
  have hg : Primrec₂ fun (_ : List (GroundTerm σ)) (p : (GroundTerm σ) × Option (GroundTerm σ)) =>
      (some (match p.2 with | none => p.1 | some w => min p.1 w) : Option (GroundTerm σ)) :=
    (hstep.comp Primrec.snd).to₂
  exact (Primrec.list_foldr Primrec.id (Primrec.const none) hg).of_eq fun l => rfl

omit [WellFoundedLT (GroundTerm σ)] [GroundSimplification σ] in
theorem primrec_candsAt (F : List (VClause σ)) {sel : List (Trip σ) → Bool} (hselp : Primrec sel) :
    Primrec (candsAt P d F sel) := by
  unfold candsAt
  refine primrec_flatMap_const (fun C u => (tuplesOf (subterms u) (VClause.vars C).length).filterMap fun vals =>
    if (∀ w ∈ vals, P w) ∧ sel (instL d C vals) = true then some (instL d C vals) else none) F fun C _ => ?_
  have hi : Primrec fun vals : List (GroundTerm σ) => instL d C vals := primrec_instL_list hlt d (VClause.vars C) C
  have hd : PrimrecPred fun p : (GroundTerm σ) × List (GroundTerm σ) => ∀ w ∈ p.2, P w :=
    (PrimrecPred.forall_mem_list hP).comp Primrec.snd
  have hs : PrimrecPred fun p : (GroundTerm σ) × List (GroundTerm σ) => sel (instL d C p.2) = true :=
    PrimrecPred.comp Primrec.eq (Primrec.pair (hselp.comp (hi.comp Primrec.snd)) (Primrec.const true))
  exact Primrec.listFilterMap ((primrec_tuplesOf _).comp TermPrimrec.primrec_subterms)
    (Primrec.ite (PrimrecPred.and hd hs) (Primrec.option_some.comp (hi.comp Primrec.snd)) (Primrec.const none))

omit hlt hP [LinearOrder (GroundTerm σ)] [WellFoundedLT (GroundTerm σ)] [GroundSimplification σ] [DecidableEq σ.vars] [TermPrimrec σ] in
theorem primrec_rhsCands : Primrec (rhsCands : List (List (Trip σ)) → List (GroundTerm σ)) :=
  Primrec.list_flatMap Primrec.id (Primrec.list_map Primrec.snd (Primrec.snd.comp (Primrec.snd.comp Primrec.snd)).to₂).to₂

omit [WellFoundedLT (GroundTerm σ)] [GroundSimplification σ] in
theorem primrec_sidesAt (F : List (VClause σ)) {sel : List (Trip σ) → Bool} (hselp : Primrec sel) :
    Primrec (sidesAt P d F sel) :=
  Primrec.list_flatMap (primrec_candsAt hlt hP d F hselp)
    (Primrec.list_flatMap Primrec.snd (Primrec.list_cons.comp (Primrec.fst.comp (Primrec.snd.comp Primrec.snd))
      (Primrec.list_cons.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.snd)) (Primrec.const []))).to₂).to₂

theorem primrec_ruleTD (F : List (VClause σ)) {sel : List (Trip σ) → Bool} (hselp : Primrec sel) :
    Primrec₂ (ruleTD P d F sel) := by
  have hc : Primrec fun p : List ((GroundTerm σ) × (GroundTerm σ)) × (GroundTerm σ) => candsAt P d F sel p.2 := (primrec_candsAt hlt hP d F hselp).comp Primrec.snd
  have hany : PrimrecRel fun (p : List ((GroundTerm σ) × (GroundTerm σ)) × (GroundTerm σ)) (v : (GroundTerm σ)) =>
      ((candsAt P d F sel p.2).any fun D => prodT p.1 p.2 D v) = true := by
    have hR : PrimrecRel fun (D : List (Trip σ)) (x : (List ((GroundTerm σ) × (GroundTerm σ)) × (GroundTerm σ)) × (GroundTerm σ)) => prodT x.1.1 x.1.2 D x.2 = true :=
      PrimrecPred.comp Primrec.eq (Primrec.pair (primrec_prodT hlt (Primrec.fst.comp (Primrec.fst.comp Primrec.snd))
        (Primrec.snd.comp (Primrec.fst.comp Primrec.snd)) Primrec.fst (Primrec.snd.comp Primrec.snd)) (Primrec.const true))
    exact (PrimrecRel.comp (PrimrecRel.exists_mem_list hR) (hc.comp Primrec.fst) Primrec.id).of_eq fun x => by
      simp [List.any_eq_true]
  have hf : Primrec fun p : List ((GroundTerm σ) × (GroundTerm σ)) × (GroundTerm σ) => (rhsCands (candsAt P d F sel p.2)).filterMap fun v =>
      if ((candsAt P d F sel p.2).any fun D => prodT p.1 p.2 D v) = true then some v else none :=
    Primrec.listFilterMap (primrec_rhsCands.comp hc) (Primrec.ite hany (Primrec.option_some.comp Primrec.snd) (Primrec.const none))
  refine ((primrec_minOpt hlt).comp hf).of_eq fun p => ?_
  unfold ruleTD
  congr 1
  rw [← List.filterMap_eq_filter]
  congr 1

theorem primrecRel_entryM (F : List (VClause σ)) {sel : List (Trip σ) → Bool} (hselp : Primrec sel) :
    PrimrecRel (entryM P d F sel) := by
  have hw : Primrec fun p : List ((GroundTerm σ) × (GroundTerm σ)) × ((GroundTerm σ) × (GroundTerm σ)) => withLook p.1 p.2.1 :=
    primrec_withLook.comp Primrec.fst (Primrec.fst.comp Primrec.snd)
  have hr : Primrec fun p : List ((GroundTerm σ) × (GroundTerm σ)) × ((GroundTerm σ) × (GroundTerm σ)) => ruleTD P d F sel p.1 (withLook p.1 p.2.1) :=
    (primrec_ruleTD hlt hP d F hselp).comp Primrec.fst hw
  have hR : PrimrecRel fun (s : (GroundTerm σ)) (p : List ((GroundTerm σ) × (GroundTerm σ)) × ((GroundTerm σ) × (GroundTerm σ))) => (p.1.lookup s).isSome = true :=
    Primrec.eq.comp (Primrec.option_isSome.comp (Primrec.listLookup.comp Primrec.fst (Primrec.fst.comp Primrec.snd)))
      (Primrec.const true)
  have hargs : PrimrecPred fun p : List ((GroundTerm σ) × (GroundTerm σ)) × ((GroundTerm σ) × (GroundTerm σ)) => ∀ s ∈ argList p.2.1, (p.1.lookup s).isSome = true :=
    PrimrecRel.comp (PrimrecRel.forall_mem_list hR) (TermPrimrec.primrec_argList.comp (Primrec.fst.comp Primrec.snd)) Primrec.id
  have hR2 : PrimrecRel fun (w : (GroundTerm σ)) (p : List ((GroundTerm σ) × (GroundTerm σ)) × ((GroundTerm σ) × (GroundTerm σ))) =>
      w < withLook p.1 p.2.1 → (p.1.lookup w).isSome = true :=
    (PrimrecPred.or (PrimrecPred.not (PrimrecRel.comp hlt Primrec.fst (hw.comp Primrec.snd))) hR).of_eq fun x => by
      by_cases h : x.1 < withLook x.2.1 x.2.2.1 <;> simp [h]
  have hsides : PrimrecPred fun p : List ((GroundTerm σ) × (GroundTerm σ)) × ((GroundTerm σ) × (GroundTerm σ)) =>
      ∀ w ∈ sidesAt P d F sel (withLook p.1 p.2.1), w < withLook p.1 p.2.1 → (p.1.lookup w).isSome = true :=
    PrimrecRel.comp (PrimrecRel.forall_mem_list hR2) ((primrec_sidesAt hlt hP d F hselp).comp hw) Primrec.id
  have first : PrimrecPred fun p : List ((GroundTerm σ) × (GroundTerm σ)) × ((GroundTerm σ) × (GroundTerm σ)) =>
      ruleTD P d F sel p.1 (withLook p.1 p.2.1) = none ∧ p.2.2 = withLook p.1 p.2.1 :=
    PrimrecPred.and (Primrec.eq.comp hr (Primrec.const none)) (Primrec.eq.comp (Primrec.snd.comp Primrec.snd) hw)
  have second : PrimrecPred fun p : List ((GroundTerm σ) × (GroundTerm σ)) × ((GroundTerm σ) × (GroundTerm σ)) =>
      (ruleTD P d F sel p.1 (withLook p.1 p.2.1)).isSome = true ∧
        p.1.lookup ((ruleTD P d F sel p.1 (withLook p.1 p.2.1)).getD p.2.1) = some p.2.2 :=
    PrimrecPred.and (Primrec.eq.comp (Primrec.option_isSome.comp hr) (Primrec.const true))
      (Primrec.eq.comp (Primrec.listLookup.comp (Primrec.option_getD.comp hr (Primrec.fst.comp Primrec.snd)) Primrec.fst)
        (Primrec.option_some.comp (Primrec.snd.comp Primrec.snd)))
  exact (PrimrecPred.and hargs (PrimrecPred.and hsides (PrimrecPred.or first second))).of_eq fun _ => Iff.rfl

theorem primrecPred_validM (F : List (VClause σ)) {sel : List (Trip σ) → Bool} (hselp : Primrec sel) :
    PrimrecPred (ValidM P d F sel) := by
  have hR : PrimrecRel fun (e : (GroundTerm σ) × (GroundTerm σ)) (tab : List ((GroundTerm σ) × (GroundTerm σ))) => entryM P d F sel tab e :=
    PrimrecRel.comp (primrecRel_entryM hlt hP d F hselp) Primrec.snd Primrec.fst
  exact (PrimrecRel.comp (PrimrecRel.forall_mem_list hR) Primrec.id Primrec.id).of_eq fun _ => Iff.rfl

end EffectiveM

/-! ## The decision -/

section DecisionM

set_option linter.concreteInstances false

variable {σ : LPSignature.{u, u, v, u}} [LinearOrder (GroundTerm σ)] [WellFoundedLT (GroundTerm σ)]
  [GroundSimplification σ] [DecidableEq σ.vars] [Primcodable (GroundTerm σ)] [TermPrimrec σ]

open Classical in
/-- The answer of the table with number `k`, if it is valid and lists both terms. -/
noncomputable def ansM (P : GroundTerm σ → Prop) [DecidablePred P] (d : GroundTerm σ) (F : List (VClause σ)) (sel : List (Trip σ) → Bool) (p : (GroundTerm σ) × (GroundTerm σ)) (k : ℕ) : Option Bool :=
  (Encodable.decode k : Option (List ((GroundTerm σ) × (GroundTerm σ)))).bind fun tab =>
    if ValidM P d F sel tab ∧ (tab.lookup p.1).isSome = true ∧ (tab.lookup p.2).isSome = true then
      some (decide (tab.lookup p.1 = tab.lookup p.2)) else none

theorem primrec_ansM (hlt : PrimrecRel fun a b : (GroundTerm σ) => a < b) {P : GroundTerm σ → Prop} [DecidablePred P]
    (hP : PrimrecPred P) (d : GroundTerm σ) (F : List (VClause σ)) {sel : List (Trip σ) → Bool}
    (hselp : Primrec sel) : Primrec₂ (ansM P d F sel) := by
  classical
  have hv : PrimrecPred fun x : (((GroundTerm σ) × (GroundTerm σ)) × ℕ) × List ((GroundTerm σ) × (GroundTerm σ)) => ValidM P d F sel x.2 :=
    (primrecPred_validM hlt hP d F hselp).comp Primrec.snd
  have l1 : Primrec fun x : (((GroundTerm σ) × (GroundTerm σ)) × ℕ) × List ((GroundTerm σ) × (GroundTerm σ)) => x.2.lookup x.1.1.1 :=
    Primrec.listLookup.comp (Primrec.fst.comp (Primrec.fst.comp Primrec.fst)) Primrec.snd
  have l2 : Primrec fun x : (((GroundTerm σ) × (GroundTerm σ)) × ℕ) × List ((GroundTerm σ) × (GroundTerm σ)) => x.2.lookup x.1.1.2 :=
    Primrec.listLookup.comp (Primrec.snd.comp (Primrec.fst.comp Primrec.fst)) Primrec.snd
  have hc : PrimrecPred fun x : (((GroundTerm σ) × (GroundTerm σ)) × ℕ) × List ((GroundTerm σ) × (GroundTerm σ)) =>
      ValidM P d F sel x.2 ∧ (x.2.lookup x.1.1.1).isSome = true ∧ (x.2.lookup x.1.1.2).isSome = true :=
    PrimrecPred.and hv (PrimrecPred.and (Primrec.eq.comp (Primrec.option_isSome.comp l1) (Primrec.const true))
      (Primrec.eq.comp (Primrec.option_isSome.comp l2) (Primrec.const true)))
  have hb : Primrec fun x : (((GroundTerm σ) × (GroundTerm σ)) × ℕ) × List ((GroundTerm σ) × (GroundTerm σ)) => decide (x.2.lookup x.1.1.1 = x.2.lookup x.1.1.2) :=
    (Primrec.eq.comp l1 l2).decide
  have hg : Primrec₂ fun (y : ((GroundTerm σ) × (GroundTerm σ)) × ℕ) (tab : List ((GroundTerm σ) × (GroundTerm σ))) =>
      if ValidM P d F sel tab ∧ (tab.lookup y.1.1).isSome = true ∧ (tab.lookup y.1.2).isSome = true then
        some (decide (tab.lookup y.1.1 = tab.lookup y.1.2)) else none :=
    Primrec.ite hc (Primrec.option_some.comp hb) (Primrec.const none)
  exact Primrec.option_bind (Primrec.decode.comp Primrec.snd) hg

variable {P : GroundTerm σ → Prop} [DecidablePred P] {d : GroundTerm σ}
variable {S : Selection (GroundTerm σ)} {F : List (VClause σ)} {sel : List (Trip σ) → Bool}

/-- **Without missing variables the candidate model is computable**, for every order whose comparison
is primitive recursive and every selection a program decides. -/
theorem computable_noMissing (hlt : PrimrecRel fun a b : (GroundTerm σ) => a < b) (hP : PrimrecPred P) (hd : P d)
    (hsel : ∀ D, sel D = true ↔ S.sel (clauseOf D) = none) (hselp : Primrec sel) (hnm : NoMissing P S F) :
    ComputablePred fun p : (GroundTerm σ) × (GroundTerm σ) => (candidateModel (free S (instances P F))).rel p.1 p.2 := by
  classical
  let g : (GroundTerm σ) × (GroundTerm σ) → Bool := fun p => decide ((candidateModel (free S (instances P F))).rel p.1 p.2)
  have key : ∀ p, g p ∈ Nat.rfindOpt (ansM P d F sel p) := by
    intro p
    obtain ⟨e1, hv1, hk1⟩ := exists_extensionM hd hsel hnm p.1 [] (fun e he => by cases he)
    obtain ⟨e2, hv2, hk2⟩ := exists_extensionM hd hsel hnm p.2 ([] ++ e1) hv1
    have hk1' : (([] ++ e1 ++ e2).lookup p.1).isSome = true := by rw [lookup_append_of_isSome hk1]; exact hk1
    have hdom : (Nat.rfindOpt (ansM P d F sel p)).Dom := by
      refine Nat.rfindOpt_dom.mpr ⟨Encodable.encode ([] ++ e1 ++ e2),
        decide ((([] ++ e1 ++ e2).lookup p.1) = (([] ++ e1 ++ e2).lookup p.2)), ?_⟩
      show ansM P d F sel p (Encodable.encode ([] ++ e1 ++ e2)) = _
      unfold ansM
      rw [Encodable.encodek, Option.bind_some]
      exact ite_eq_left_iff.mpr fun h => absurd ⟨hv2, hk1', hk2⟩ h
    have hspec : ∀ b ∈ Nat.rfindOpt (ansM P d F sel p), b = g p := by
      intro b hb
      obtain ⟨k, hk⟩ := Nat.rfindOpt_spec hb
      unfold ansM at hk
      cases hdk : (Encodable.decode k : Option (List ((GroundTerm σ) × (GroundTerm σ)))) with
      | none => rw [hdk] at hk; cases hk
      | some tab =>
        rw [hdk, Option.bind_some] at hk
        split at hk
        · next hc =>
          obtain ⟨hv, hs1, hs2⟩ := hc
          obtain ⟨n1, hn1⟩ := Option.isSome_iff_exists.mp hs1
          obtain ⟨n2, hn2⟩ := Option.isSome_iff_exists.mp hs2
          have h1 := validM_normal hd hsel hnm hv _ _ (mem_of_lookup hn1)
          have h2 := validM_normal hd hsel hnm hv _ _ (mem_of_lookup hn2)
          have := joins_iff_normal candidate_confluent h1 h2
          cases hk
          simp only [g, hn1, hn2, Option.some.injEq]
          rw [candidateModel_rel]
          exact decide_eq_decide.mpr this.symm
        · cases hk
    obtain ⟨b, hb⟩ : ∃ b, b ∈ Nat.rfindOpt (ansM P d F sel p) := ⟨_, Part.get_mem hdom⟩
    rw [← hspec b hb]
    exact hb
  have hg : Computable g := Partrec.of_eq_tot (Partrec.rfindOpt (primrec_ansM hlt hP d F hselp).to_comp) key
  exact ComputablePred.computable_iff.mpr ⟨g, hg, by funext p; simp [g]⟩

end DecisionM

/-- **For every finite signature**, numbered as in `GeneralTerms`: without missing variables the
candidate model of the instances without selected literal is computable, for every order with a
primitive recursive comparison and every selection decided primitive recursively. -/
theorem computable_noMissing_finite {σ : LPSignature.{u, u, v, u}} (Sg : FiniteSig σ) [LinearOrder (GroundTerm σ)]
    [WellFoundedLT (GroundTerm σ)] [GroundSimplification σ] [DecidableEq σ.vars]
    (hlt : letI := Sg.primcodable; PrimrecRel fun a b : GroundTerm σ => a < b) {P : GroundTerm σ → Prop}
    [DecidablePred P] (hP : letI := Sg.primcodable; PrimrecPred P) {d : GroundTerm σ} (hd : P d)
    {S : Selection (GroundTerm σ)} {F : List (VClause σ)} {sel : List (Trip σ) → Bool}
    (hsel : ∀ D, sel D = true ↔ S.sel (clauseOf D) = none) (hselp : letI := Sg.primcodable; Primrec sel)
    (hnm : NoMissing P S F) :
    letI := Sg.primcodable
    ComputablePred fun p : GroundTerm σ × GroundTerm σ => (candidateModel (free S (instances P F))).rel p.1 p.2 := by
  let _ := Sg.primcodable
  have := Sg.termPrimrec
  exact computable_noMissing hlt hP hd hsel hselp hnm

end Mettapedia.Logic.SaturatedModels.RecognizableSaturation.General
