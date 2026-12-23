module

public import Mettapedia.GSLT.Coordination.CoalitionLogic.Semitopology3Valued

/-!
# Declarative Bracha Broadcast in Three-Valued Semitopological Modal Logic

This module formalizes M. J. Gabbay's three-valued modal predicate logic and
declarative specification of Bracha Reliable Broadcast from *Declarative
distributed algorithms* (arXiv `2512.21137v2`, §§3.1–3.2 and §§4.1–4.3,
Figures 6–11), together with an operational asynchronous Bracha trace model
having a designated sender and a proved bridge showing that reachable traces
validate all backward rules and quiescent reachable traces model the full
declarative theory `ThyBB`.

## Primary Source and Reading of `ThreeVal.b`
- **Primary source**: M. J. Gabbay, *Declarative distributed algorithms*
  (arXiv `2512.21137v2`):
  - §3.1, Fig. 6, Remark 3.1.2, Prop. 3.1.3: three-valued equality `=`,
    existence `∃`, affine existence `∃01`, and unique existence `∃1`.
  - §3.2, Figs. 7–8, Remark 3.2.5: syntax and denotational semantics of the
    three-valued semitopological modal logic.
  - §4.1, Figs. 9–10, Def. 4.1.2: declarative Bracha broadcast theory `ThyBB`.
  - §4.2, Fig. 11, Lemmas 4.2.4–4.2.11, Propositions 4.2.10, 4.2.12, 4.2.13,
    4.2.14: Validity, No Duplication, Integrity, Consistency, and Totality.
  - §4.3: inadequacy of replacing `(BrReady?)` by
    `ready(a) → (□· echo(a) ∨ ♢· ready(a))`.
- **Reading of `ThreeVal.b` throughout this module** (`2512.21137v2`, Def. 2.2.1
  and Remark 4.1.5):
  - `ThreeVal.t` and `ThreeVal.f` represent honest participant behavior
    (`t` = performed the protocol action, `f` = did not perform it).
  - `ThreeVal.b` represents a Both/Byzantine/amBivalent participant deviating
    arbitrarily from the protocol.
  - Designated validity `ThreeVal.Valid tv` is `tv ≠ .f`, equivalently
    `tv ∈ {t, b}`.

## Relationship to Existing Modules and Scope
- Builds directly on `Mettapedia.GSLT.Coordination.CoalitionLogic.Semitopology3Valued`
  for `ArbitrarySemitopology`, `Is3Twined`, `SafeIntersect`, `ThreeVal`,
  `all`/`some`/`E`/`D`, and `Formula`.
- Embeds the quantifier-free, local-modality-free, fixpoint-free fragment of
  `Semitopology3Valued.Formula` into `ModalPred` with exact denotational
  agreement (`validIn_formulaToModalPred_iff_validEverywhere`) and routes all
  fixed-value Bracha rules and properties through that embedding
  (`thyBB_formula_validEverywhere`). The `ThyBB` axioms of `2512.21137v2` are
  themselves fixpoint-free; over `ThyBB` models, `brachaFormula_readyAmpClosure`
  gives the crisp global contraquorum ready-amplification closure
  `μ X. (T(echo(v)) ∧ T(ready(v))) ∨ T(♢· X)`, together with its exact one-round
  stabilization theorem (`brachaFormula_readyAmpClosure_eq_oneStep`), soundness
  bound (`brachaFormula_readyAmpClosure_le_TB_ready`), strict-separation witness
  (`brachaFormula_readyAmpClosure_strictly_exceeds_base`), and spatial-variation
  witness (`brachaFormula_readyAmpClosure_spatially_varying`). `Formula.isCrisp`
  (`TF`) is exercised via `thyBB_formula_honest_validity_strongImp`, while
  multi-step and nested `μ`/`ν` fixpoints live in `Semitopology3Valued`.
- Related outside Lean 4 literature: A. Hart, *Heterogeneous broadcast in
  Lean 4* (2025, doi:10.5281/zenodo.17611735) and J. Mas Rovira, *Modal logic
  for declarative distributed algorithms in Lean 4* (2026,
  doi:10.5281/zenodo.18982928). This development is written independently from
  `2512.21137v2` on top of `Semitopology3Valued`.
- **Scope note**: Liveness properties (Validity and Totality) are proved in two
  forms: (i) declaratively in every 3-twined model of `ThyBB`, and
  (ii) operationally in every quiescent reachable state (`NoHonestStepEnabled`),
  together with a finite-domain theorem showing every reachable trace extends to
  a quiescent reachable state (`exists_quiescent_extension`). Non-quiescent
  fair-scheduler liveness over infinite traces is outside the scope of this
  module.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Coordination.CoalitionLogic.DeclarativeBracha

open Mettapedia.GSLT.Coordination.CoalitionLogic

universe u v w

/-! ## Section 1: Three-Valued Equality and Quantifiers (`2512.21137v2` §3.1, Fig. 6) -/

section ThreeValQuantifiers

variable {Val : Type u}

/-- Three-valued value equality (`2512.21137v2`, Def. 3.1.1(1)):
`eq3 v w = t` when `v = w`, and `f` when `v ≠ w`. -/
def eq3 [DecidableEq Val] (v w : Val) : ThreeVal :=
  if v = w then .t else .f

@[simp] theorem eq3_self [DecidableEq Val] (v : Val) : eq3 v v = .t := by
  simp [eq3]

theorem eq3_of_ne [DecidableEq Val] {v w : Val} (h : v ≠ w) : eq3 v w = .f := by
  simp [eq3, h]

theorem eq3_eq_t_iff [DecidableEq Val] (v w : Val) : eq3 v w = .t ↔ v = w := by
  unfold eq3; by_cases h : v = w <;> simp [h]

theorem eq3_ne_f_iff [DecidableEq Val] (v w : Val) : eq3 v w ≠ .f ↔ v = w := by
  unfold eq3; by_cases h : v = w <;> simp [h]

theorem eq3_ne_b [DecidableEq Val] (v w : Val) : eq3 v w ≠ .b := by
  unfold eq3; by_cases h : v = w <;> simp [h]

/-- Three-valued existential quantifier (`2512.21137v2`, Fig. 6):
`exists3 f = ⨆ v, f v`. -/
noncomputable def exists3 (f : Val → ThreeVal) : ThreeVal :=
  ⨆ v, f v

/-- Three-valued universal quantifier (`2512.21137v2`, Fig. 7):
`forall3 f = ⨅ v, f v`. -/
noncomputable def forall3 (f : Val → ThreeVal) : ThreeVal :=
  ⨅ v, f v

/-- Three-valued affine existence (`2512.21137v2`, Fig. 6):
`exists01 f = ⨅ v, ⨅ w, (f v ∧ f w) → (v = w)`. -/
noncomputable def exists01 [DecidableEq Val] (f : Val → ThreeVal) : ThreeVal :=
  ⨅ v, ⨅ w, ThreeVal.kImp (f v ⊓ f w) (eq3 v w)

/-- Three-valued unique existence (`2512.21137v2`, Fig. 6):
`exists1 f = (exists3 f) ∧ (exists01 f)`. -/
noncomputable def exists1 [DecidableEq Val] (f : Val → ThreeVal) : ThreeVal :=
  exists3 f ⊓ exists01 f

theorem exists3_eq_t_iff (f : Val → ThreeVal) :
    exists3 f = .t ↔ ∃ v, f v = .t := by
  change sSup (Set.range f) = .t ↔ _
  rw [ThreeVal.sSup_eq_t_iff]
  rfl

theorem exists3_ne_f_iff (f : Val → ThreeVal) :
    exists3 f ≠ .f ↔ ∃ v, f v ≠ .f := by
  change sSup (Set.range f) ≠ .f ↔ _
  rw [ThreeVal.sSup_ne_f_iff]
  constructor
  · rintro ⟨_, ⟨v, rfl⟩, hv⟩; exact ⟨v, hv⟩
  · rintro ⟨v, hv⟩; exact ⟨f v, ⟨v, rfl⟩, hv⟩

theorem valid_exists3_iff (f : Val → ThreeVal) :
    ThreeVal.Valid (exists3 f) ↔ ∃ v, ThreeVal.Valid (f v) :=
  exists3_ne_f_iff f

theorem forall3_eq_t_iff (f : Val → ThreeVal) :
    forall3 f = .t ↔ ∀ v, f v = .t := by
  change sInf (Set.range f) = .t ↔ _
  rw [ThreeVal.sInf_eq_t_iff]
  constructor
  · intro h v; exact h (f v) ⟨v, rfl⟩
  · rintro h _ ⟨v, rfl⟩; exact h v

theorem forall3_ne_f_iff (f : Val → ThreeVal) :
    forall3 f ≠ .f ↔ ∀ v, f v ≠ .f := by
  change sInf (Set.range f) ≠ .f ↔ _
  rw [ThreeVal.sInf_ne_f_iff]
  constructor
  · intro h v; exact h (f v) ⟨v, rfl⟩
  · rintro h _ ⟨v, rfl⟩; exact h v

theorem valid_forall3_iff (f : Val → ThreeVal) :
    ThreeVal.Valid (forall3 f) ↔ ∀ v, ThreeVal.Valid (f v) :=
  forall3_ne_f_iff f

theorem kNot_exists3 (f : Val → ThreeVal) :
    ThreeVal.kNot (exists3 f) = forall3 (ThreeVal.kNot ∘ f) := by
  unfold exists3 forall3
  rw [ThreeVal.kNot_iSup]
  rfl

theorem kNot_forall3 (f : Val → ThreeVal) :
    ThreeVal.kNot (forall3 f) = exists3 (ThreeVal.kNot ∘ f) := by
  unfold exists3 forall3
  rw [ThreeVal.kNot_iInf]
  rfl

theorem T_exists3 (f : Val → ThreeVal) :
    ThreeVal.T (exists3 f) = exists3 (ThreeVal.T ∘ f) := by
  unfold exists3
  rw [ThreeVal.T_iSup]
  rfl

theorem T_forall3 (f : Val → ThreeVal) :
    ThreeVal.T (forall3 f) = forall3 (ThreeVal.T ∘ f) := by
  unfold forall3
  rw [ThreeVal.T_iInf]
  rfl

theorem exists3_const_b [Nonempty Val] : exists3 (fun _ : Val => ThreeVal.b) = .b := by
  have hne : exists3 (fun _ : Val => ThreeVal.b) ≠ .f :=
    (exists3_ne_f_iff _).mpr ⟨Classical.arbitrary Val, by decide⟩
  have hnt : exists3 (fun _ : Val => ThreeVal.b) ≠ .t := by
    intro ht
    rcases (exists3_eq_t_iff _).mp ht with ⟨_, h⟩
    cases h
  cases h : exists3 (fun _ : Val => ThreeVal.b) with
  | f => exact (hne h).elim
  | b => rfl
  | t => exact (hnt h).elim

private theorem kImp_eq_t_iff (x y : ThreeVal) :
    ThreeVal.kImp x y = .t ↔ x = .f ∨ y = .t := by
  cases x <;> cases y <;> decide

private theorem inf_eq_f_iff (x y : ThreeVal) :
    x ⊓ y = .f ↔ x = .f ∨ y = .f := by
  cases x <;> cases y <;> decide

/-- `2512.21137v2` Proposition 3.1.3(1): `⊨ ∃01 f` iff at most one value maps to `t`. -/
theorem valid_exists01_iff [DecidableEq Val] (f : Val → ThreeVal) :
    ThreeVal.Valid (exists01 f) ↔ ∀ v w, f v = .t → f w = .t → v = w := by
  change (⨅ v, ⨅ w, ThreeVal.kImp (f v ⊓ f w) (eq3 v w)) ≠ .f ↔ _
  have h1 : ∀ g : Val → ThreeVal, (⨅ v, g v) ≠ .f ↔ ∀ v, g v ≠ .f := forall3_ne_f_iff
  rw [h1]
  constructor
  · intro hall v w hv hw
    have hvw : ThreeVal.Valid (ThreeVal.kImp (f v ⊓ f w) (eq3 v w)) := (h1 _).mp (hall v) w
    have hinf : f v ⊓ f w = .t := by simp [hv, hw]
    exact (eq3_ne_f_iff v w).mp ((ThreeVal.valid_kImp_iff _ _).mp hvw hinf)
  · intro huniq v
    rw [h1]
    intro w
    change ThreeVal.Valid (ThreeVal.kImp (f v ⊓ f w) (eq3 v w))
    rw [ThreeVal.valid_kImp_iff]
    intro hinf
    rw [← ThreeVal.kAnd_eq_inf, ThreeVal.kAnd_eq_t_iff] at hinf
    exact (eq3_ne_f_iff v w).mpr (huniq v w hinf.1 hinf.2)

/-- Full five-way equivalence of `2512.21137v2` Proposition 3.1.3(1). -/
theorem prop_3_1_3_1 [DecidableEq Val] (f : Val → ThreeVal) :
    (ThreeVal.Valid (exists01 f) ↔ exists01 f = .t ∨ exists01 f = .b) ∧
    (ThreeVal.Valid (exists01 f) ↔
      ∀ v w, ThreeVal.Valid (ThreeVal.T (f v)) → ThreeVal.Valid (ThreeVal.T (f w)) → v = w) ∧
    (ThreeVal.Valid (exists01 f) ↔ ∀ v w, f v = .t → f w = .t → v = w) ∧
    (ThreeVal.Valid (exists01 f) ↔ ∀ v w, f v = .t ∧ f w = .t → v = w) := by
  refine ⟨ThreeVal.valid_iff_eq_t_or_b (exists01 f), ?_, valid_exists01_iff f, ?_⟩
  · rw [valid_exists01_iff]
    simp [ThreeVal.valid_T_iff]
  · rw [valid_exists01_iff]
    exact ⟨fun h v w ⟨hv, hw⟩ => h v w hv hw, fun h v w hv hw => h v w ⟨hv, hw⟩⟩

/-- `2512.21137v2` Proposition 3.1.3(2): `⊨ ∃1 f` iff some value is valid and `⊨ ∃01 f`. -/
theorem valid_exists1_iff [DecidableEq Val] (f : Val → ThreeVal) :
    ThreeVal.Valid (exists1 f) ↔
      (∃ v, ThreeVal.Valid (f v)) ∧ ThreeVal.Valid (exists01 f) := by
  unfold exists1
  rw [← ThreeVal.kAnd_eq_inf, ThreeVal.valid_kAnd_iff, valid_exists3_iff]

/-- `2512.21137v2` Proposition 3.1.3(3): `⊨ T ∃01 f` iff at most one value is valid (`∈ {t, b}`). -/
theorem valid_T_exists01_iff [DecidableEq Val] (f : Val → ThreeVal) :
    ThreeVal.Valid (ThreeVal.T (exists01 f)) ↔
      ∀ v w, ThreeVal.Valid (f v) → ThreeVal.Valid (f w) → v = w := by
  rw [ThreeVal.valid_T_iff]
  change (⨅ v, ⨅ w, ThreeVal.kImp (f v ⊓ f w) (eq3 v w)) = .t ↔ _
  have h1 : ∀ g : Val → ThreeVal, (⨅ v, g v) = .t ↔ ∀ v, g v = .t := forall3_eq_t_iff
  rw [h1]
  constructor
  · intro hall v w hv hw
    have hvw : ThreeVal.kImp (f v ⊓ f w) (eq3 v w) = .t := (h1 _).mp (hall v) w
    rw [kImp_eq_t_iff, inf_eq_f_iff, eq3_eq_t_iff] at hvw
    rcases hvw with (hvf | hwf) | heq
    · exact (hv hvf).elim
    · exact (hw hwf).elim
    · exact heq
  · intro huniq v
    rw [h1]
    intro w
    rw [kImp_eq_t_iff, inf_eq_f_iff, eq3_eq_t_iff]
    by_cases hv : f v = .f
    · exact Or.inl (Or.inl hv)
    · by_cases hw : f w = .f
      · exact Or.inl (Or.inr hw)
      · exact Or.inr (huniq v w hv hw)

/-- `2512.21137v2` Proposition 3.1.3(4): `⊨ T ∃1 f` iff there is a unique `v`
with `f v = t` and no value maps to `b`. -/
theorem valid_T_exists1_iff [DecidableEq Val] (f : Val → ThreeVal) :
    ThreeVal.Valid (ThreeVal.T (exists1 f)) ↔
      (∃! v, f v = .t) ∧ ∀ w, f w ≠ .b := by
  rw [ThreeVal.valid_T_iff]
  unfold exists1
  rw [← ThreeVal.kAnd_eq_inf, ThreeVal.kAnd_eq_t_iff, exists3_eq_t_iff,
      ← ThreeVal.valid_T_iff, valid_T_exists01_iff]
  constructor
  · rintro ⟨⟨v, hv⟩, huniq⟩
    refine ⟨⟨v, hv, fun w hw => huniq w v (by rw [hw]; decide) (by rw [hv]; decide)⟩, ?_⟩
    intro w hwb
    have heq : w = v := huniq w v (by rw [hwb]; decide) (by rw [hv]; decide)
    rw [heq, hv] at hwb
    cases hwb
  · rintro ⟨⟨v, hv, hvuniq⟩, hnob⟩
    refine ⟨⟨v, hv⟩, fun w₁ w₂ hw₁ hw₂ => ?_⟩
    have h1 : f w₁ = .t := by
      cases h : f w₁ with
      | f => exact (hw₁ h).elim
      | b => exact (hnob w₁ h).elim
      | t => rfl
    have h2 : f w₂ = .t := by
      cases h : f w₂ with
      | f => exact (hw₂ h).elim
      | b => exact (hnob w₂ h).elim
      | t => rfl
    exact (hvuniq w₁ h1).trans (hvuniq w₂ h2).symm

/-- `2512.21137v2` Proposition 3.1.3(5): if `⊨ ∃01 f` (or `⊨ ∃1 f`) and
`⊨ T (f v ∧ f w)`, then `v = w`. -/
theorem eq_of_valid_exists01_and_T_inf [DecidableEq Val] {f : Val → ThreeVal} {v w : Val}
    (h01 : ThreeVal.Valid (exists01 f) ∨ ThreeVal.Valid (exists1 f))
    (hT : ThreeVal.Valid (ThreeVal.T (f v ⊓ f w))) : v = w := by
  have h01' : ThreeVal.Valid (exists01 f) := by
    rcases h01 with h | h
    · exact h
    · exact ((valid_exists1_iff f).mp h).2
  rw [ThreeVal.valid_T_iff, ← ThreeVal.kAnd_eq_inf, ThreeVal.kAnd_eq_t_iff] at hT
  exact (valid_exists01_iff f).mp h01' v w hT.1 hT.2

/-! ### Explicit Case Checks Matching `2512.21137v2` Remark 3.1.2(1)–(6) -/

theorem remark_3_1_2_1 [DecidableEq Val] {f : Val → ThreeVal}
    (h : ∃ v w, v ≠ w ∧ f v = .t ∧ f w = .t) :
    exists1 f = .f ∧ exists01 f = .f := by
  rcases h with ⟨v, w, hne, hv, hw⟩
  have h01f : exists01 f = .f := by
    by_contra hvalid
    exact hne ((valid_exists01_iff f).mp hvalid v w hv hw)
  exact ⟨by unfold exists1; rw [h01f]; exact inf_eq_right.mpr (ThreeVal.f_le _), h01f⟩

theorem remark_3_1_2_2 [DecidableEq Val] {f : Val → ThreeVal}
    (hu : ∃! v, f v = .t) (hnob : ∀ w, f w ≠ .b) :
    exists1 f = .t ∧ exists01 f = .t := by
  have h1t : exists1 f = .t :=
    (ThreeVal.valid_T_iff _).mp ((valid_T_exists1_iff f).mpr ⟨hu, hnob⟩)
  have h01t : exists01 f = .t := by
    unfold exists1 at h1t
    rw [← ThreeVal.kAnd_eq_inf, ThreeVal.kAnd_eq_t_iff] at h1t
    exact h1t.2
  exact ⟨h1t, h01t⟩

theorem remark_3_1_2_3 [DecidableEq Val] {f : Val → ThreeVal}
    (hu : ∃! v, f v = .t) (hb : ∃ w, f w = .b) :
    exists1 f = .b ∧ exists01 f = .b := by
  rcases hu with ⟨v, hv, hvuniq⟩
  rcases hb with ⟨w, hw⟩
  have hvw : v ≠ w := by intro heq; rw [heq, hw] at hv; cases hv
  have h01Valid : ThreeVal.Valid (exists01 f) :=
    (valid_exists01_iff f).mpr fun a b ha hb' => (hvuniq a ha).trans (hvuniq b hb').symm
  have h01NotT : exists01 f ≠ .t := by
    intro ht
    have h := (valid_T_exists01_iff f).mp ((ThreeVal.valid_T_iff _).mpr ht)
    exact hvw (h v w (by rw [hv]; decide) (by rw [hw]; decide))
  have h01b : exists01 f = .b := by
    cases h : exists01 f with
    | f => exact (h01Valid h).elim
    | b => rfl
    | t => exact (h01NotT h).elim
  have h3t : exists3 f = .t := (exists3_eq_t_iff f).mpr ⟨v, hv⟩
  exact ⟨by unfold exists1; rw [h3t, h01b]; decide, h01b⟩

theorem remark_3_1_2_4 [DecidableEq Val] {f : Val → ThreeVal}
    (hnot : ∀ v, f v ≠ .t) (hub : ∃! w, f w = .b) :
    exists1 f = .b ∧ exists01 f = .t := by
  rcases hub with ⟨w, hw, hwuniq⟩
  have h3Valid : ThreeVal.Valid (exists3 f) :=
    (valid_exists3_iff f).mpr ⟨w, by rw [hw]; decide⟩
  have h3NotT : exists3 f ≠ .t := by
    intro ht
    rcases (exists3_eq_t_iff f).mp ht with ⟨v, hv⟩
    exact hnot v hv
  have h3b : exists3 f = .b := by
    cases h : exists3 f with
    | f => exact (h3Valid h).elim
    | b => rfl
    | t => exact (h3NotT h).elim
  have h01t : exists01 f = .t := by
    refine (ThreeVal.valid_T_iff _).mp ((valid_T_exists01_iff f).mpr ?_)
    intro a b ha hb
    have hfa : f a = .b := by
      cases h : f a with
      | f => exact (ha h).elim
      | b => rfl
      | t => exact (hnot a h).elim
    have hfb : f b = .b := by
      cases h : f b with
      | f => exact (hb h).elim
      | b => rfl
      | t => exact (hnot b h).elim
    exact (hwuniq a hfa).trans (hwuniq b hfb).symm
  exact ⟨by unfold exists1; rw [h3b, h01t]; decide, h01t⟩

theorem remark_3_1_2_5 [DecidableEq Val] {f : Val → ThreeVal}
    (hnot : ∀ v, f v ≠ .t) (h2b : ∃ v w, v ≠ w ∧ f v = .b ∧ f w = .b) :
    exists1 f = .b ∧ exists01 f = .b := by
  rcases h2b with ⟨v, w, hne, hv, hw⟩
  have h3Valid : ThreeVal.Valid (exists3 f) :=
    (valid_exists3_iff f).mpr ⟨v, by rw [hv]; decide⟩
  have h3NotT : exists3 f ≠ .t := by
    intro ht
    rcases (exists3_eq_t_iff f).mp ht with ⟨u, hu⟩
    exact hnot u hu
  have h3b : exists3 f = .b := by
    cases h : exists3 f with
    | f => exact (h3Valid h).elim
    | b => rfl
    | t => exact (h3NotT h).elim
  have h01Valid : ThreeVal.Valid (exists01 f) :=
    (valid_exists01_iff f).mpr fun a _ ha _ => (hnot a ha).elim
  have h01NotT : exists01 f ≠ .t := by
    intro ht
    have h := (valid_T_exists01_iff f).mp ((ThreeVal.valid_T_iff _).mpr ht)
    exact hne (h v w (by rw [hv]; decide) (by rw [hw]; decide))
  have h01b : exists01 f = .b := by
    cases h : exists01 f with
    | f => exact (h01Valid h).elim
    | b => rfl
    | t => exact (h01NotT h).elim
  exact ⟨by simp [exists1, h3b, h01b], h01b⟩

/-- `2512.21137v2` Remark 3.1.2(5): if `f v = b` for all `v` on any nonempty
value domain, then `exists1 f = b` (valid, not `f`). -/
theorem remark_3_1_2_5_all_b [DecidableEq Val] [Nonempty Val] {f : Val → ThreeVal}
    (hall : ∀ v, f v = .b) : exists1 f = .b := by
  have h3b : exists3 f = .b := by
    have hfun : f = fun _ => .b := funext hall
    rw [hfun]
    exact exists3_const_b
  have h01Valid : ThreeVal.Valid (exists01 f) :=
    (valid_exists01_iff f).mpr fun v _ hv _ => by rw [hall v] at hv; cases hv
  cases h01 : exists01 f with
  | f => exact (h01Valid h01).elim
  | b => simp [exists1, h3b, h01]
  | t => unfold exists1; rw [h3b, h01]; decide

theorem remark_3_1_2_6 [DecidableEq Val] {f : Val → ThreeVal}
    (hall : ∀ v, f v = .f) : exists1 f = .f ∧ exists01 f = .t := by
  have h3f : exists3 f = .f := by
    by_contra hne
    rcases (exists3_ne_f_iff f).mp hne with ⟨v, hv⟩
    exact hv (hall v)
  have h01t : exists01 f = .t := by
    refine (ThreeVal.valid_T_iff _).mp ((valid_T_exists01_iff f).mpr ?_)
    intro v _ hv _
    exact (hv (hall v)).elim
  exact ⟨by unfold exists1; rw [h3f]; exact inf_eq_left.mpr (ThreeVal.f_le _), h01t⟩

end ThreeValQuantifiers

/-! ## Section 2: Syntax and Semantics of Gabbay's Modal Logic (`2512.21137v2` §3.2, Figs. 7–8) -/

/-- Value terms (`2512.21137v2`, Fig. 7): object variable symbol `a : ℕ` or value constant `v : Value`. -/
inductive Term (Value : Type v) : Type v where
  | var (a : ℕ) : Term Value
  | val (v : Value) : Term Value
  deriving DecidableEq, Repr

namespace Term

variable {Value : Type v}

/-- Evaluate a term in a variable assignment `env : ℕ → Value`. -/
def eval (env : ℕ → Value) : Term Value → Value
  | .var a => env a
  | .val v => v

/-- Substitute a closed value `v` for variable symbol `a`. -/
def substVal (a : ℕ) (v : Value) : Term Value → Term Value
  | .var b => if b = a then .val v else .var b
  | .val w => .val w

/-- Free occurrence of variable symbol `a` in a term. -/
def FreeVar (a : ℕ) : Term Value → Prop
  | .var b => b = a
  | .val _ => False

theorem eval_substVal (env : ℕ → Value) (a : ℕ) (v : Value) (t : Term Value) :
    (t.substVal a v).eval env = t.eval (Function.update env a v) := by
  cases t with
  | var b =>
    by_cases h : b = a
    · subst h; simp [substVal, eval]
    · simp [substVal, eval, h]
  | val w => rfl

theorem eval_congr_env {env₁ env₂ : ℕ → Value} (t : Term Value)
    (h : ∀ a, t.FreeVar a → env₁ a = env₂ a) : t.eval env₁ = t.eval env₂ := by
  cases t with
  | var b => exact h b rfl
  | val _ => rfl

end Term

/-- Predicate syntax of Gabbay's three-valued modal logic (`2512.21137v2`, Fig. 7):
primitive constructors matching `⊥ | ¬ φ | φ ∧ φ | t = t | 2 φ | □· φ | ∃ a.φ | ∃01 a.φ | TF φ | P(t)`. -/
inductive ModalPred (PredSymb : Type u) (Value : Type v) : Type (max u v) where
  | bot : ModalPred PredSymb Value
  | neg (φ : ModalPred PredSymb Value) : ModalPred PredSymb Value
  | and (φ ψ : ModalPred PredSymb Value) : ModalPred PredSymb Value
  | eq (t₁ t₂ : Term Value) : ModalPred PredSymb Value
  | boxAll (φ : ModalPred PredSymb Value) : ModalPred PredSymb Value
  | boxQuorum (φ : ModalPred PredSymb Value) : ModalPred PredSymb Value
  | ex (a : ℕ) (φ : ModalPred PredSymb Value) : ModalPred PredSymb Value
  | ex01 (a : ℕ) (φ : ModalPred PredSymb Value) : ModalPred PredSymb Value
  | tf (φ : ModalPred PredSymb Value) : ModalPred PredSymb Value
  | pred (P : PredSymb) (t : Term Value) : ModalPred PredSymb Value
  deriving DecidableEq, Repr

namespace ModalPred

variable {PredSymb : Type u} {Value : Type v}

/-- Capture-avoiding substitution of a closed value `v` for free occurrences of `a`. -/
def substVal (a : ℕ) (v : Value) : ModalPred PredSymb Value → ModalPred PredSymb Value
  | .bot => .bot
  | .neg φ => .neg (φ.substVal a v)
  | .and φ ψ => .and (φ.substVal a v) (ψ.substVal a v)
  | .eq t₁ t₂ => .eq (t₁.substVal a v) (t₂.substVal a v)
  | .boxAll φ => .boxAll (φ.substVal a v)
  | .boxQuorum φ => .boxQuorum (φ.substVal a v)
  | .ex b φ => if b = a then .ex b φ else .ex b (φ.substVal a v)
  | .ex01 b φ => if b = a then .ex01 b φ else .ex01 b (φ.substVal a v)
  | .tf φ => .tf (φ.substVal a v)
  | .pred P t => .pred P (t.substVal a v)

/-- Free variable occurrence predicate on `ModalPred`. -/
def FreeVar (a : ℕ) : ModalPred PredSymb Value → Prop
  | .bot => False
  | .neg φ => φ.FreeVar a
  | .and φ ψ => φ.FreeVar a ∨ ψ.FreeVar a
  | .eq t₁ t₂ => t₁.FreeVar a ∨ t₂.FreeVar a
  | .boxAll φ => φ.FreeVar a
  | .boxQuorum φ => φ.FreeVar a
  | .ex b φ => b ≠ a ∧ φ.FreeVar a
  | .ex01 b φ => b ≠ a ∧ φ.FreeVar a
  | .tf φ => φ.FreeVar a
  | .pred _ t => t.FreeVar a

/-- A closed predicate (no free variable symbols; may contain value constants). -/
def Closed (φ : ModalPred PredSymb Value) : Prop :=
  ∀ a, ¬ φ.FreeVar a

/-! ### Syntactic Sugar (`2512.21137v2`, Fig. 7) -/

/-- Global "somewhere" modality: `3 φ := ¬ 2 ¬ φ`. -/
def diaSome (φ : ModalPred PredSymb Value) : ModalPred PredSymb Value :=
  .neg (.boxAll (.neg φ))

/-- Contraquorum modality: `♢· φ := ¬ □· ¬ φ`. -/
def diaContra (φ : ModalPred PredSymb Value) : ModalPred PredSymb Value :=
  .neg (.boxQuorum (.neg φ))

/-- Strong Kleene disjunction: `φ ∨ ψ := ¬ (¬ φ ∧ ¬ ψ)`. -/
def or (φ ψ : ModalPred PredSymb Value) : ModalPred PredSymb Value :=
  .neg (.and (.neg φ) (.neg ψ))

/-- Byzantine/broken modality: `B φ := ¬ TF φ`. -/
def bMod (φ : ModalPred PredSymb Value) : ModalPred PredSymb Value :=
  .neg (.tf φ)

/-- Crisp true modality: `T φ := φ ∧ TF φ`. -/
def tMod (φ : ModalPred PredSymb Value) : ModalPred PredSymb Value :=
  .and φ (.tf φ)

/-- Crisp false modality: `F φ := T (¬ φ)`. -/
def fMod (φ : ModalPred PredSymb Value) : ModalPred PredSymb Value :=
  tMod (.neg φ)

/-- Crisp valid/not-false modality: `TB φ := ¬ F φ`. -/
def tbMod (φ : ModalPred PredSymb Value) : ModalPred PredSymb Value :=
  .neg (fMod φ)

/-- Exclusive disjunction: `φ ⊕ ψ := (φ ∧ ¬ ψ) ∨ (¬ φ ∧ ψ)`. -/
def xor (φ ψ : ModalPred PredSymb Value) : ModalPred PredSymb Value :=
  or (.and φ (.neg ψ)) (.and (.neg φ) ψ)

/-- Weak implication: `φ → ψ := ¬ φ ∨ ψ`. -/
def imp (φ ψ : ModalPred PredSymb Value) : ModalPred PredSymb Value :=
  or (.neg φ) ψ

/-- Strong implication: `φ ⇀ ψ := φ → T ψ`. -/
def strongImp (φ ψ : ModalPred PredSymb Value) : ModalPred PredSymb Value :=
  imp φ (tMod ψ)

/-- Universal quantifier over values: `∀ a. φ := ¬ ∃ a. ¬ φ`. -/
def forallVal (a : ℕ) (φ : ModalPred PredSymb Value) : ModalPred PredSymb Value :=
  .neg (.ex a (.neg φ))

/-- Unique existence over values: `∃1 a. φ := (∃01 a. φ) ∧ (∃ a. φ)`. -/
def ex1 (a : ℕ) (φ : ModalPred PredSymb Value) : ModalPred PredSymb Value :=
  .and (.ex01 a φ) (.ex a φ)

/-- Predicate-level crispness `TF[P] := ∀ a. TF P(a)`. -/
def tfPred (P : PredSymb) : ModalPred PredSymb Value :=
  forallVal 0 (.tf (.pred P (.var 0)))

/-- Predicate-level Byzantine/both `B[P] := ∀ a. B P(a)`. -/
def bPred (P : PredSymb) : ModalPred PredSymb Value :=
  forallVal 0 (bMod (.pred P (.var 0)))

theorem substVal_diaSome (a : ℕ) (v : Value) (φ : ModalPred PredSymb Value) :
    (diaSome φ).substVal a v = diaSome (φ.substVal a v) := rfl

theorem substVal_diaContra (a : ℕ) (v : Value) (φ : ModalPred PredSymb Value) :
    (diaContra φ).substVal a v = diaContra (φ.substVal a v) := rfl

theorem substVal_or (a : ℕ) (v : Value) (φ ψ : ModalPred PredSymb Value) :
    (or φ ψ).substVal a v = or (φ.substVal a v) (ψ.substVal a v) := rfl

theorem substVal_imp (a : ℕ) (v : Value) (φ ψ : ModalPred PredSymb Value) :
    (imp φ ψ).substVal a v = imp (φ.substVal a v) (ψ.substVal a v) := rfl

end ModalPred

/-- A model `μ = (Value, (P, Open), ς)` of Gabbay's modal logic (`2512.21137v2`,
Def. 3.2.3(1)–(2)), with nonempty participant set `V` and nonempty value domain `Value`. -/
structure ModalModel (V : Type u) (PredSymb : Type v) (Value : Type w) where
  nonemptyV : Nonempty V
  nonemptyValue : Nonempty Value
  T : ArbitrarySemitopology V
  interp : PredSymb → V → Value → ThreeVal

section Semantics

variable {V : Type u} {PredSymb : Type v} {Value : Type w} [DecidableEq Value]

/-- Denotational semantics of `ModalPred` under an assignment `env : ℕ → Value`
(`2512.21137v2`, Fig. 8). -/
noncomputable def denote (μ : ModalModel V PredSymb Value) (env : ℕ → Value) :
    ModalPred PredSymb Value → V → ThreeVal
  | .bot, _ => .f
  | .neg φ, p => ThreeVal.kNot (denote μ env φ p)
  | .and φ ψ, p => denote μ env φ p ⊓ denote μ env ψ p
  | .eq t₁ t₂, _ => eq3 (t₁.eval env) (t₂.eval env)
  | .boxAll φ, _ => all (denote μ env φ)
  | .boxQuorum φ, _ => E μ.T (denote μ env φ)
  | .ex a φ, p => exists3 fun v => denote μ (Function.update env a v) φ p
  | .ex01 a φ, p => exists01 fun v => denote μ (Function.update env a v) φ p
  | .tf φ, p => ThreeVal.TF (denote μ env φ p)
  | .pred P t, p => μ.interp P p (t.eval env)

/-- Canonical closed denotation `[φ]_μ` using the nonempty value domain of `μ`.
On closed predicates (`φ.Closed`) it is independent of any variable assignment
(`denoteClosed_eq_denote`). On open predicates with free value variables, it
evaluates every free variable at `Classical.choice μ.nonemptyValue` rather than
universally quantifying over assignments. -/
noncomputable def denoteClosed (μ : ModalModel V PredSymb Value)
    (φ : ModalPred PredSymb Value) (p : V) : ThreeVal :=
  denote μ (fun _ => Classical.choice μ.nonemptyValue) φ p

/-- Pointwise validity `p ⊨_μ φ` (`2512.21137v2`, Def. 3.2.3(3) & Fig. 8):
`[φ]_μ(p) ∈ {t, b}`. Intended for closed predicates (`φ.Closed`); on open
predicates, free value variables are evaluated at `Classical.choice μ.nonemptyValue`
rather than universally quantified. -/
def ValidAt (μ : ModalModel V PredSymb Value) (p : V)
    (φ : ModalPred PredSymb Value) : Prop :=
  ThreeVal.Valid (denoteClosed μ φ p)

/-- Model validity `⊨_μ φ` (`2512.21137v2`, Def. 3.2.3(3) & Fig. 8):
`∀ p, p ⊨_μ φ`. Intended for closed predicates (`φ.Closed`; see `closed_thyBB`
for every formula in `ThyBB`). On open predicates, free value variables are
evaluated at `Classical.choice μ.nonemptyValue` rather than universally
quantified. -/
def ValidIn (μ : ModalModel V PredSymb Value) (φ : ModalPred PredSymb Value) : Prop :=
  ∀ p, ValidAt μ p φ

/-- Theory validity `⊨_μ Thy` (`2512.21137v2`, Def. 3.2.3(5)): `∀ φ ∈ Thy, ⊨_μ φ`. -/
def ValidTheory (μ : ModalModel V PredSymb Value)
    (Thy : Set (ModalPred PredSymb Value)) : Prop :=
  ∀ φ ∈ Thy, ValidIn μ φ

/-- Exact substitution lemma connecting syntactic value substitution `substVal`
to semantic environment update. -/
theorem denote_substVal (μ : ModalModel V PredSymb Value) (env : ℕ → Value)
    (a : ℕ) (v : Value) (φ : ModalPred PredSymb Value) :
    ∀ p, denote μ env (φ.substVal a v) p = denote μ (Function.update env a v) φ p := by
  induction φ generalizing env with
  | bot => intro _; rfl
  | neg φ ih => intro p; simp [ModalPred.substVal, denote, ih env p]
  | and φ ψ ih₁ ih₂ => intro p; simp [ModalPred.substVal, denote, ih₁ env p, ih₂ env p]
  | eq t₁ t₂ => intro _; simp [ModalPred.substVal, denote, Term.eval_substVal]
  | boxAll φ ih =>
    intro _
    simp only [ModalPred.substVal, denote]
    congr 1; funext q; exact ih env q
  | boxQuorum φ ih =>
    intro _
    simp only [ModalPred.substVal, denote]
    congr 1; funext q; exact ih env q
  | ex b φ ih =>
    intro p
    by_cases hba : b = a
    · subst hba
      simp only [ModalPred.substVal, ↓reduceIte, denote]
      congr 1; funext w
      rw [Function.update_idem]
    · simp only [ModalPred.substVal, hba, ↓reduceIte, denote]
      congr 1; funext w
      rw [ih (Function.update env b w) p, Function.update_comm (Ne.symm hba)]
  | ex01 b φ ih =>
    intro p
    by_cases hba : b = a
    · subst hba
      simp only [ModalPred.substVal, ↓reduceIte, denote]
      congr 1; funext w
      rw [Function.update_idem]
    · simp only [ModalPred.substVal, hba, ↓reduceIte, denote]
      congr 1; funext w
      rw [ih (Function.update env b w) p, Function.update_comm (Ne.symm hba)]
  | tf φ ih => intro p; simp [ModalPred.substVal, denote, ih env p]
  | pred P t => intro _; simp [ModalPred.substVal, denote, Term.eval_substVal]

/-- Denotation depends only on the assignment of free variable symbols. -/
theorem denote_congr_env (μ : ModalModel V PredSymb Value)
    {env₁ env₂ : ℕ → Value} (φ : ModalPred PredSymb Value)
    (h : ∀ a, φ.FreeVar a → env₁ a = env₂ a) :
    ∀ p, denote μ env₁ φ p = denote μ env₂ φ p := by
  induction φ generalizing env₁ env₂ with
  | bot => intro _; rfl
  | neg φ ih => intro p; simp [denote, ih h p]
  | and φ ψ ih₁ ih₂ =>
    intro p
    simp [denote, ih₁ (fun a ha => h a (Or.inl ha)) p, ih₂ (fun a ha => h a (Or.inr ha)) p]
  | eq t₁ t₂ =>
    intro _
    simp [denote,
      Term.eval_congr_env t₁ (fun a ha => h a (Or.inl ha)),
      Term.eval_congr_env t₂ (fun a ha => h a (Or.inr ha))]
  | boxAll φ ih =>
    intro _; simp only [denote]; congr 1; funext q; exact ih h q
  | boxQuorum φ ih =>
    intro _; simp only [denote]; congr 1; funext q; exact ih h q
  | ex b φ ih =>
    intro p
    simp only [denote]
    congr 1; funext w
    refine ih (fun a ha => ?_) p
    by_cases hab : a = b
    · subst hab; simp
    · simp [Function.update, hab, h a ⟨Ne.symm hab, ha⟩]
  | ex01 b φ ih =>
    intro p
    simp only [denote]
    congr 1; funext w
    refine ih (fun a ha => ?_) p
    by_cases hab : a = b
    · subst hab; simp
    · simp [Function.update, hab, h a ⟨Ne.symm hab, ha⟩]
  | tf φ ih => intro p; simp [denote, ih h p]
  | pred P t =>
    intro _
    simp [denote, Term.eval_congr_env t h]

theorem denoteClosed_eq_denote (μ : ModalModel V PredSymb Value)
    {φ : ModalPred PredSymb Value} (hClosed : φ.Closed) (env : ℕ → Value) (p : V) :
    denoteClosed μ φ p = denote μ env φ p :=
  denote_congr_env μ φ (fun a ha => (hClosed a ha).elim) p

/-- Fig. 8 substitution clause for `∃ a. φ` recovered verbatim. -/
theorem denoteClosed_ex_eq_substVal (μ : ModalModel V PredSymb Value)
    (a : ℕ) (φ : ModalPred PredSymb Value) (p : V) :
    denoteClosed μ (.ex a φ) p = exists3 fun v => denoteClosed μ (φ.substVal a v) p := by
  unfold denoteClosed
  simp only [denote]
  congr 1; funext v
  exact (denote_substVal μ _ a v φ p).symm

/-- Fig. 8 substitution clause for `∃01 a. φ` recovered verbatim. -/
theorem denoteClosed_ex01_eq_substVal (μ : ModalModel V PredSymb Value)
    (a : ℕ) (φ : ModalPred PredSymb Value) (p : V) :
    denoteClosed μ (.ex01 a φ) p = exists01 fun v => denoteClosed μ (φ.substVal a v) p := by
  unfold denoteClosed
  simp only [denote]
  congr 1; funext v
  exact (denote_substVal μ _ a v φ p).symm

/-! ### Sugar Denotation Laws (`2512.21137v2`, Remark 3.2.5) -/

theorem denote_diaSome (μ : ModalModel V PredSymb Value) (env : ℕ → Value)
    (φ : ModalPred PredSymb Value) (p : V) :
    denote μ env (ModalPred.diaSome φ) p = some (denote μ env φ) := by
  simp only [ModalPred.diaSome, denote]
  rw [kNot_all]
  change some (fun q => ThreeVal.kNot (ThreeVal.kNot (denote μ env φ q))) = some (denote μ env φ)
  congr 1; funext q; exact ThreeVal.kNot_kNot _

theorem denote_diaContra (μ : ModalModel V PredSymb Value) (env : ℕ → Value)
    (φ : ModalPred PredSymb Value) (p : V) :
    denote μ env (ModalPred.diaContra φ) p = D μ.T (denote μ env φ) := by
  simp only [ModalPred.diaContra, denote]
  rw [kNot_E]
  change D μ.T (fun q => ThreeVal.kNot (ThreeVal.kNot (denote μ env φ q))) = D μ.T (denote μ env φ)
  congr 1; funext q; exact ThreeVal.kNot_kNot _

theorem denote_or (μ : ModalModel V PredSymb Value) (env : ℕ → Value)
    (φ ψ : ModalPred PredSymb Value) (p : V) :
    denote μ env (ModalPred.or φ ψ) p =
      ThreeVal.kOr (denote μ env φ p) (denote μ env ψ p) := by
  simp only [ModalPred.or, denote]
  rw [← ThreeVal.kAnd_eq_inf, ThreeVal.kNot_kAnd, ThreeVal.kNot_kNot, ThreeVal.kNot_kNot]

theorem denote_bMod (μ : ModalModel V PredSymb Value) (env : ℕ → Value)
    (φ : ModalPred PredSymb Value) (p : V) :
    denote μ env (ModalPred.bMod φ) p = ThreeVal.B (denote μ env φ p) := rfl

theorem denote_tMod (μ : ModalModel V PredSymb Value) (env : ℕ → Value)
    (φ : ModalPred PredSymb Value) (p : V) :
    denote μ env (ModalPred.tMod φ) p = ThreeVal.T (denote μ env φ p) := by
  simp only [ModalPred.tMod, denote, ThreeVal.inf_TF_eq_T]

theorem denote_fMod (μ : ModalModel V PredSymb Value) (env : ℕ → Value)
    (φ : ModalPred PredSymb Value) (p : V) :
    denote μ env (ModalPred.fMod φ) p = ThreeVal.F (denote μ env φ p) := by
  simp only [ModalPred.fMod, denote_tMod, denote, ThreeVal.F]

theorem denote_tbMod (μ : ModalModel V PredSymb Value) (env : ℕ → Value)
    (φ : ModalPred PredSymb Value) (p : V) :
    denote μ env (ModalPred.tbMod φ) p = ThreeVal.TB (denote μ env φ p) := by
  simp only [ModalPred.tbMod, denote, denote_fMod, ← ThreeVal.TB_eq_kNot_F]

theorem denote_xor (μ : ModalModel V PredSymb Value) (env : ℕ → Value)
    (φ ψ : ModalPred PredSymb Value) (p : V) :
    denote μ env (ModalPred.xor φ ψ) p =
      ThreeVal.kXor (denote μ env φ p) (denote μ env ψ p) := by
  simp only [ModalPred.xor, denote_or, denote, ← ThreeVal.kAnd_eq_inf, ThreeVal.kXor]

theorem denote_imp (μ : ModalModel V PredSymb Value) (env : ℕ → Value)
    (φ ψ : ModalPred PredSymb Value) (p : V) :
    denote μ env (ModalPred.imp φ ψ) p =
      ThreeVal.kImp (denote μ env φ p) (denote μ env ψ p) := by
  simp only [ModalPred.imp, denote_or, denote, ThreeVal.kImp]

theorem denote_strongImp (μ : ModalModel V PredSymb Value) (env : ℕ → Value)
    (φ ψ : ModalPred PredSymb Value) (p : V) :
    denote μ env (ModalPred.strongImp φ ψ) p =
      ThreeVal.kStrongImp (denote μ env φ p) (denote μ env ψ p) := by
  simp only [ModalPred.strongImp, denote_imp, denote_tMod, ThreeVal.kStrongImp]

theorem denote_forallVal (μ : ModalModel V PredSymb Value) (env : ℕ → Value)
    (a : ℕ) (φ : ModalPred PredSymb Value) (p : V) :
    denote μ env (ModalPred.forallVal a φ) p =
      forall3 fun v => denote μ (Function.update env a v) φ p := by
  simp only [ModalPred.forallVal, denote]
  rw [kNot_exists3]
  change forall3 (fun v => ThreeVal.kNot (ThreeVal.kNot (denote μ (Function.update env a v) φ p))) = _
  congr 1; funext v; exact ThreeVal.kNot_kNot _

theorem denote_ex1 (μ : ModalModel V PredSymb Value) (env : ℕ → Value)
    (a : ℕ) (φ : ModalPred PredSymb Value) (p : V) :
    denote μ env (ModalPred.ex1 a φ) p =
      exists1 fun v => denote μ (Function.update env a v) φ p := by
  simp only [ModalPred.ex1, denote, exists1, inf_comm]

theorem denote_tfPred (μ : ModalModel V PredSymb Value) (env : ℕ → Value)
    (P : PredSymb) (p : V) :
    denote μ env (ModalPred.tfPred P) p = forall3 fun v => ThreeVal.TF (μ.interp P p v) := by
  simp [ModalPred.tfPred, denote_forallVal, denote, Term.eval]

theorem denote_bPred (μ : ModalModel V PredSymb Value) (env : ℕ → Value)
    (P : PredSymb) (p : V) :
    denote μ env (ModalPred.bPred P) p = forall3 fun v => ThreeVal.B (μ.interp P p v) := by
  simp [ModalPred.bPred, denote_forallVal, denote_bMod, denote, Term.eval]

/-- `denoteClosed` counterparts of the sugar laws. -/
theorem denoteClosed_diaSome (μ : ModalModel V PredSymb Value)
    (φ : ModalPred PredSymb Value) (p : V) :
    denoteClosed μ (ModalPred.diaSome φ) p = some (denoteClosed μ φ) :=
  denote_diaSome μ _ φ p

theorem denoteClosed_diaContra (μ : ModalModel V PredSymb Value)
    (φ : ModalPred PredSymb Value) (p : V) :
    denoteClosed μ (ModalPred.diaContra φ) p = D μ.T (denoteClosed μ φ) :=
  denote_diaContra μ _ φ p

theorem denoteClosed_or (μ : ModalModel V PredSymb Value)
    (φ ψ : ModalPred PredSymb Value) (p : V) :
    denoteClosed μ (ModalPred.or φ ψ) p =
      ThreeVal.kOr (denoteClosed μ φ p) (denoteClosed μ ψ p) :=
  denote_or μ _ φ ψ p

theorem denoteClosed_imp (μ : ModalModel V PredSymb Value)
    (φ ψ : ModalPred PredSymb Value) (p : V) :
    denoteClosed μ (ModalPred.imp φ ψ) p =
      ThreeVal.kImp (denoteClosed μ φ p) (denoteClosed μ ψ p) :=
  denote_imp μ _ φ ψ p

theorem denoteClosed_strongImp (μ : ModalModel V PredSymb Value)
    (φ ψ : ModalPred PredSymb Value) (p : V) :
    denoteClosed μ (ModalPred.strongImp φ ψ) p =
      ThreeVal.kStrongImp (denoteClosed μ φ p) (denoteClosed μ ψ p) :=
  denote_strongImp μ _ φ ψ p

theorem denoteClosed_tMod (μ : ModalModel V PredSymb Value)
    (φ : ModalPred PredSymb Value) (p : V) :
    denoteClosed μ (ModalPred.tMod φ) p = ThreeVal.T (denoteClosed μ φ p) :=
  denote_tMod μ _ φ p

theorem denoteClosed_bMod (μ : ModalModel V PredSymb Value)
    (φ : ModalPred PredSymb Value) (p : V) :
    denoteClosed μ (ModalPred.bMod φ) p = ThreeVal.B (denoteClosed μ φ p) :=
  denote_bMod μ _ φ p

theorem denoteClosed_forallVal_eq_substVal (μ : ModalModel V PredSymb Value)
    (a : ℕ) (φ : ModalPred PredSymb Value) (p : V) :
    denoteClosed μ (ModalPred.forallVal a φ) p =
      forall3 fun v => denoteClosed μ (φ.substVal a v) p := by
  unfold denoteClosed
  rw [denote_forallVal]
  congr 1; funext v
  exact (denote_substVal μ _ a v φ p).symm

theorem denoteClosed_ex1_eq_substVal (μ : ModalModel V PredSymb Value)
    (a : ℕ) (φ : ModalPred PredSymb Value) (p : V) :
    denoteClosed μ (ModalPred.ex1 a φ) p =
      exists1 fun v => denoteClosed μ (φ.substVal a v) p := by
  unfold denoteClosed
  rw [denote_ex1]
  congr 1; funext v
  exact (denote_substVal μ _ a v φ p).symm

theorem validAt_imp_iff (μ : ModalModel V PredSymb Value) (p : V)
    (φ ψ : ModalPred PredSymb Value) :
    ValidAt μ p (ModalPred.imp φ ψ) ↔
      (denoteClosed μ φ p = .t → ValidAt μ p ψ) := by
  unfold ValidAt
  rw [denoteClosed_imp, ThreeVal.valid_kImp_iff]

theorem validAt_strongImp_iff (μ : ModalModel V PredSymb Value) (p : V)
    (φ ψ : ModalPred PredSymb Value) :
    ValidAt μ p (ModalPred.strongImp φ ψ) ↔
      (denoteClosed μ φ p = .t → denoteClosed μ ψ p = .t) := by
  unfold ValidAt
  rw [denoteClosed_strongImp, ThreeVal.valid_kStrongImp_iff]

theorem validAt_tMod_iff (μ : ModalModel V PredSymb Value) (p : V)
    (φ : ModalPred PredSymb Value) :
    ValidAt μ p (ModalPred.tMod φ) ↔ denoteClosed μ φ p = .t := by
  unfold ValidAt
  rw [denoteClosed_tMod, ThreeVal.valid_T_iff]

theorem validAt_forallVal_iff (μ : ModalModel V PredSymb Value) (p : V)
    (a : ℕ) (φ : ModalPred PredSymb Value) :
    ValidAt μ p (ModalPred.forallVal a φ) ↔
      ∀ v : Value, ValidAt μ p (φ.substVal a v) := by
  unfold ValidAt
  rw [denoteClosed_forallVal_eq_substVal, valid_forall3_iff]

theorem validAt_tfPred_iff (μ : ModalModel V PredSymb Value) (p : V) (P : PredSymb) :
    ValidAt μ p (ModalPred.tfPred P) ↔ ∀ v, μ.interp P p v ≠ .b := by
  unfold ValidAt denoteClosed
  rw [denote_tfPred, valid_forall3_iff]
  constructor
  · intro h v hb
    have hv := h v
    rw [hb] at hv
    exact hv rfl
  · intro h v
    cases hEq : μ.interp P p v with
    | f => decide
    | b => exact (h v hEq).elim
    | t => decide

theorem validAt_bPred_iff (μ : ModalModel V PredSymb Value) (p : V) (P : PredSymb) :
    ValidAt μ p (ModalPred.bPred P) ↔ ∀ v, μ.interp P p v = .b := by
  unfold ValidAt denoteClosed
  rw [denote_bPred, valid_forall3_iff]
  simp [ThreeVal.valid_B_iff]

/-! ### Exact Embedding of `Semitopology3Valued.Formula` into `ModalPred` -/

/-- Fragment of `Semitopology3Valued.Formula` over grounded predicate-value
atoms `PredSymb × Value` that embeds directly into `ModalPred`: crisp constants
`f`/`t`, positive/negative atoms, `and`/`or`, crisp modalities `isTrue` (`T`)
and `isValid` (`TB`), global `boxAll`/`diaSome` (`2`/`3`), and quorum/contraquorum
`existsQuorum`/`contraQuorum` (`□·`/`♢·`). -/
def EmbeddableInModalPred {Var : Type*} :
    Formula (PredSymb × Value) Var → Prop
  | .const v => ThreeVal.Correct v
  | .atom _ | .negAtom _ => True
  | .var _ => False
  | .and φ ψ | .or φ ψ => EmbeddableInModalPred φ ∧ EmbeddableInModalPred ψ
  | .isTrue φ | .isValid φ | .boxAll φ | .diaSome φ
  | .existsQuorum φ | .contraQuorum φ => EmbeddableInModalPred φ
  | .localBox _ | .localDia _ | .mu _ _ | .nu _ _ => False

omit [DecidableEq Value] in
theorem embeddable_dual {Var : Type*} {φ : Formula (PredSymb × Value) Var}
    (h : EmbeddableInModalPred φ) : EmbeddableInModalPred (Formula.dual φ) := by
  induction φ with
  | const v =>
    rcases h with rfl | rfl
    · exact Or.inr rfl
    · exact Or.inl rfl
  | atom _ | negAtom _ => trivial
  | var _ => exact h
  | and _ _ ih₁ ih₂ => exact ⟨ih₁ h.1, ih₂ h.2⟩
  | or _ _ ih₁ ih₂ => exact ⟨ih₁ h.1, ih₂ h.2⟩
  | isTrue _ ih | isValid _ ih | boxAll _ ih | diaSome _ ih
  | existsQuorum _ ih | contraQuorum _ ih => exact ih h
  | localBox _ | localDia _ | mu _ _ | nu _ _ => exact h

omit [DecidableEq Value] in
theorem embeddable_closed {Var : Type*} {φ : Formula (PredSymb × Value) Var}
    (h : EmbeddableInModalPred φ) : φ.Closed := by
  induction φ with
  | const _ | atom _ | negAtom _ => intro _ hx; exact hx
  | var _ => cases h
  | and _ _ ih₁ ih₂ =>
    intro x hx
    rcases hx with hx | hx
    · exact ih₁ h.1 x hx
    · exact ih₂ h.2 x hx
  | or _ _ ih₁ ih₂ =>
    intro x hx
    rcases hx with hx | hx
    · exact ih₁ h.1 x hx
    · exact ih₂ h.2 x hx
  | isTrue _ ih | isValid _ ih | boxAll _ ih | diaSome _ ih
  | existsQuorum _ ih | contraQuorum _ ih => exact ih h
  | localBox _ | localDia _ | mu _ _ | nu _ _ => cases h

/-- Translation from the grounded modal fragment of `Semitopology3Valued.Formula`
into `ModalPred`. -/
def formulaToModalPred {Var : Type*} :
    Formula (PredSymb × Value) Var → ModalPred PredSymb Value
  | .const .f => .bot
  | .const .t => .neg .bot
  | .const .b => .bot
  | .atom pv => .pred pv.1 (.val pv.2)
  | .negAtom pv => .neg (.pred pv.1 (.val pv.2))
  | .var _ => .bot
  | .and φ ψ => .and (formulaToModalPred φ) (formulaToModalPred ψ)
  | .or φ ψ => ModalPred.or (formulaToModalPred φ) (formulaToModalPred ψ)
  | .isTrue φ => ModalPred.tMod (formulaToModalPred φ)
  | .isValid φ => ModalPred.tbMod (formulaToModalPred φ)
  | .boxAll φ => .boxAll (formulaToModalPred φ)
  | .diaSome φ => ModalPred.diaSome (formulaToModalPred φ)
  | .existsQuorum φ => .boxQuorum (formulaToModalPred φ)
  | .contraQuorum φ => ModalPred.diaContra (formulaToModalPred φ)
  | .localBox _ | .localDia _ | .mu _ _ | .nu _ _ => .bot

/-- Atomic valuation on `PredSymb × Value` induced by a `ModalModel`. -/
def modelAtomVal (μ : ModalModel V PredSymb Value) : PredSymb × Value → V → ThreeVal :=
  fun pv p => μ.interp pv.1 p pv.2

/-- Exact semantic agreement between `ModalPred.denote` and `Semitopology3Valued.Formula.eval`
across the entire embedded fragment (including `T`, `TB`, `2`, `3`, `□·`, `♢·`, and
all derived connectives `→`, `⇀`, `TF`, `B`, `⊕`, `≡`). -/
theorem denote_formulaToModalPred_eq_eval {Var : Type*} [DecidableEq Var]
    (μ : ModalModel V PredSymb Value) (env : ℕ → Value) (fenv : Var → V → ThreeVal)
    (φ : Formula (PredSymb × Value) Var) (hEmb : EmbeddableInModalPred φ) (p : V) :
    denote μ env (formulaToModalPred φ) p =
      Formula.eval μ.T (modelAtomVal μ) fenv φ p := by
  induction φ generalizing p with
  | const v =>
    rcases hEmb with rfl | rfl <;> rfl
  | atom pv => rfl
  | negAtom pv => rfl
  | var _ => cases hEmb
  | and φ ψ ih₁ ih₂ =>
    simp only [formulaToModalPred, denote, ← ThreeVal.kAnd_eq_inf]
    rw [ih₁ hEmb.1 p, ih₂ hEmb.2 p]
    rfl
  | or φ ψ ih₁ ih₂ =>
    simp only [formulaToModalPred, denote_or]
    rw [ih₁ hEmb.1 p, ih₂ hEmb.2 p]
    rfl
  | isTrue φ ih =>
    simp only [formulaToModalPred, denote_tMod]
    rw [ih hEmb p]
    rfl
  | isValid φ ih =>
    simp only [formulaToModalPred, denote_tbMod]
    rw [ih hEmb p]
    rfl
  | boxAll φ ih =>
    simp only [formulaToModalPred, denote]
    have hfun : denote μ env (formulaToModalPred φ) =
        Formula.eval μ.T (modelAtomVal μ) fenv φ := funext fun q => ih hEmb q
    rw [hfun]; rfl
  | diaSome φ ih =>
    simp only [formulaToModalPred, denote_diaSome]
    have hfun : denote μ env (formulaToModalPred φ) =
        Formula.eval μ.T (modelAtomVal μ) fenv φ := funext fun q => ih hEmb q
    rw [hfun]; rfl
  | existsQuorum φ ih =>
    simp only [formulaToModalPred, denote]
    have hfun : denote μ env (formulaToModalPred φ) =
        Formula.eval μ.T (modelAtomVal μ) fenv φ := funext fun q => ih hEmb q
    rw [hfun]; rfl
  | contraQuorum φ ih =>
    simp only [formulaToModalPred, denote_diaContra]
    have hfun : denote μ env (formulaToModalPred φ) =
        Formula.eval μ.T (modelAtomVal μ) fenv φ := funext fun q => ih hEmb q
    rw [hfun]; rfl
  | localBox _ | localDia _ | mu _ _ | nu _ _ => cases hEmb

/-- Global validity agreement between `ModalPred.ValidIn` and
`Semitopology3Valued.Formula.ValidEverywhere`. -/
theorem validIn_formulaToModalPred_iff_validEverywhere {Var : Type*} [DecidableEq Var]
    (μ : ModalModel V PredSymb Value) (fenv : Var → V → ThreeVal)
    (φ : Formula (PredSymb × Value) Var) (hEmb : EmbeddableInModalPred φ) :
    ValidIn μ (formulaToModalPred φ) ↔
      Formula.ValidEverywhere μ.T (modelAtomVal μ) fenv φ := by
  constructor
  · intro h p
    have hp := h p
    unfold ValidAt denoteClosed at hp
    rwa [denote_formulaToModalPred_eq_eval μ _ fenv φ hEmb p] at hp
  · intro h p
    unfold ValidAt denoteClosed
    rw [denote_formulaToModalPred_eq_eval μ _ fenv φ hEmb p]
    exact h p

/-- Syntactic dual commutes semantically with `ModalPred.neg` under
`formulaToModalPred` on embeddable (hence closed) formulas. -/
theorem denote_formulaToModalPred_dual {Var : Type*} [DecidableEq Var]
    (μ : ModalModel V PredSymb Value) (env : ℕ → Value)
    (φ : Formula (PredSymb × Value) Var) (hEmb : EmbeddableInModalPred φ) (p : V) :
    denote μ env (formulaToModalPred (Formula.dual φ)) p =
      denote μ env (.neg (formulaToModalPred φ)) p := by
  let fenv : Var → V → ThreeVal := fun _ _ => .b
  rw [denote_formulaToModalPred_eq_eval μ env fenv (Formula.dual φ) (embeddable_dual hEmb) p,
      Formula.eval_dual_of_closed μ.T (modelAtomVal μ) fenv (embeddable_closed hEmb),
      denote, denote_formulaToModalPred_eq_eval μ env fenv φ hEmb p]
  rfl

/-- Embedded weak implication agrees semantically with `ModalPred.imp`. -/
theorem denote_formulaToModalPred_imp {Var : Type*} [DecidableEq Var]
    (μ : ModalModel V PredSymb Value) (env : ℕ → Value)
    {φ ψ : Formula (PredSymb × Value) Var}
    (hφ : EmbeddableInModalPred φ) (p : V) :
    denote μ env (formulaToModalPred (Formula.imp φ ψ)) p =
      denote μ env (ModalPred.imp (formulaToModalPred φ) (formulaToModalPred ψ)) p := by
  simp only [Formula.imp, formulaToModalPred, ModalPred.imp, denote_or,
    denote_formulaToModalPred_dual μ env φ hφ p]

/-- Embedded strong implication agrees semantically with `ModalPred.strongImp`. -/
theorem denote_formulaToModalPred_strongImp {Var : Type*} [DecidableEq Var]
    (μ : ModalModel V PredSymb Value) (env : ℕ → Value)
    {φ ψ : Formula (PredSymb × Value) Var}
    (hφ : EmbeddableInModalPred φ) (p : V) :
    denote μ env (formulaToModalPred (Formula.strongImp φ ψ)) p =
      denote μ env (ModalPred.strongImp (formulaToModalPred φ) (formulaToModalPred ψ)) p :=
  denote_formulaToModalPred_imp μ env hφ p

/-- Embedded `Formula.isCrisp` agrees semantically with `ModalPred.tf`. -/
theorem denote_formulaToModalPred_isCrisp {Var : Type*} [DecidableEq Var]
    (μ : ModalModel V PredSymb Value) (env : ℕ → Value)
    {φ : Formula (PredSymb × Value) Var}
    (hφ : EmbeddableInModalPred φ) (p : V) :
    denote μ env (formulaToModalPred (Formula.isCrisp φ)) p =
      denote μ env (.tf (formulaToModalPred φ)) p := by
  let fenv : Var → V → ThreeVal := fun _ _ => .b
  have hEmb : EmbeddableInModalPred (Formula.isCrisp φ) := ⟨hφ, embeddable_dual hφ⟩
  rw [denote_formulaToModalPred_eq_eval μ env fenv (Formula.isCrisp φ) hEmb p,
      Formula.eval_isCrisp μ.T (modelAtomVal μ) fenv (embeddable_closed hφ) p,
      denote, denote_formulaToModalPred_eq_eval μ env fenv φ hφ p]

/-- Validity equivalence between `formulaToModalPred (Formula.imp φ ψ)` and
`ModalPred.imp (formulaToModalPred φ) (formulaToModalPred ψ)`. -/
theorem validIn_formulaToModalPred_imp {Var : Type*} [DecidableEq Var]
    (μ : ModalModel V PredSymb Value)
    {φ ψ : Formula (PredSymb × Value) Var}
    (hφ : EmbeddableInModalPred φ) :
    ValidIn μ (formulaToModalPred (Formula.imp φ ψ)) ↔
      ValidIn μ (ModalPred.imp (formulaToModalPred φ) (formulaToModalPred ψ)) :=
  forall_congr' fun p => by
    unfold ValidAt denoteClosed
    rw [denote_formulaToModalPred_imp μ _ hφ p]

/-- Validity equivalence between `formulaToModalPred (Formula.strongImp φ ψ)` and
`ModalPred.strongImp (formulaToModalPred φ) (formulaToModalPred ψ)`. -/
theorem validIn_formulaToModalPred_strongImp {Var : Type*} [DecidableEq Var]
    (μ : ModalModel V PredSymb Value)
    {φ ψ : Formula (PredSymb × Value) Var}
    (hφ : EmbeddableInModalPred φ) :
    ValidIn μ (formulaToModalPred (Formula.strongImp φ ψ)) ↔
      ValidIn μ (ModalPred.strongImp (formulaToModalPred φ) (formulaToModalPred ψ)) :=
  forall_congr' fun p => by
    unfold ValidAt denoteClosed
    rw [denote_formulaToModalPred_strongImp μ _ hφ p]

/-- Instantiate a universally valid `ModalPred.forallVal` formula at any concrete
value `v : Value`. -/
theorem validIn_substVal_of_forallVal {μ : ModalModel V PredSymb Value}
    {a : ℕ} {φ : ModalPred PredSymb Value}
    (h : ValidIn μ (ModalPred.forallVal a φ)) (v : Value) :
    ValidIn μ (φ.substVal a v) :=
  fun p => (validAt_forallVal_iff μ p a φ).mp (h p) v

end Semantics

/-! ## Section 3: Declarative Bracha Broadcast `ThyBB` (Fig. 10) and Five Properties (Fig. 11) -/

/-- Predicate symbols of Declarative Bracha Broadcast (`2512.21137v2`, Def. 3.2.1(1) & 4.1.2). -/
inductive BrachaPred : Type where
  | bcst : BrachaPred
  | echo : BrachaPred
  | ready : BrachaPred
  | dlvr : BrachaPred
  deriving DecidableEq, Repr

section ThyBBDefinition

variable {Value : Type w}

/-! ### Backward Rules of Figure 10 (names ending in `?`) -/

/-- `(BrDeliver?)`: `∀ a. dlvr(a) → □· ready(a)`. -/
def axBrDeliverBack : ModalPred BrachaPred Value :=
  ModalPred.forallVal 0 (ModalPred.imp (.pred .dlvr (.var 0)) (.boxQuorum (.pred .ready (.var 0))))

/-- `(BrReady?)`: `∀ a. ready(a) → □· echo(a)`. -/
def axBrReadyBack : ModalPred BrachaPred Value :=
  ModalPred.forallVal 0 (ModalPred.imp (.pred .ready (.var 0)) (.boxQuorum (.pred .echo (.var 0))))

/-- `(BrEcho?)`: `∀ a. echo(a) → 3 bcst(a)`. -/
def axBrEchoBack : ModalPred BrachaPred Value :=
  ModalPred.forallVal 0 (ModalPred.imp (.pred .echo (.var 0)) (ModalPred.diaSome (.pred .bcst (.var 0))))

/-! ### Forward Rules of Figure 10 (names ending in `!`) -/

/-- `(BrDeliver!)`: `∀ a. □· ready(a) → dlvr(a)`. -/
def axBrDeliverFwd : ModalPred BrachaPred Value :=
  ModalPred.forallVal 0 (ModalPred.imp (.boxQuorum (.pred .ready (.var 0))) (.pred .dlvr (.var 0)))

/-- `(BrReady!)`: `∀ a. □· echo(a) → ready(a)`. -/
def axBrReadyFwd : ModalPred BrachaPred Value :=
  ModalPred.forallVal 0 (ModalPred.imp (.boxQuorum (.pred .echo (.var 0))) (.pred .ready (.var 0)))

/-- `(BrReady!!)`: `∀ a. ♢· ready(a) → ready(a)`. -/
def axBrReadyAmp : ModalPred BrachaPred Value :=
  ModalPred.forallVal 0 (ModalPred.imp (ModalPred.diaContra (.pred .ready (.var 0))) (.pred .ready (.var 0)))

/-- `(BrEcho!)`: `∀ a. 3 bcst(a) → ∃ b. echo(b)`. -/
def axBrEchoFwd : ModalPred BrachaPred Value :=
  ModalPred.forallVal 0 (ModalPred.imp (ModalPred.diaSome (.pred .bcst (.var 0))) (.ex 1 (.pred .echo (.var 1))))

/-! ### Structural and Fault-Assumption Rules of Figure 10 -/

/-- `(BrEcho01)`: `∃01 a. echo(a)`. -/
def axBrEcho01 : ModalPred BrachaPred Value :=
  .ex01 0 (.pred .echo (.var 0))

/-- `(BrBroadcast1)`: `∃1 a. 3 bcst(a)`. -/
def axBrBroadcast1 : ModalPred BrachaPred Value :=
  ModalPred.ex1 0 (ModalPred.diaSome (.pred .bcst (.var 0)))

/-- `(BrCorrect)`: `□· TF[ready] ∧ □· TF[echo]`. -/
def axBrCorrect : ModalPred BrachaPred Value :=
  .and (.boxQuorum (ModalPred.tfPred .ready)) (.boxQuorum (ModalPred.tfPred .echo))

/-- `(BrCorrect')` for `echo`: `TF[echo] ∨ B[echo]`. -/
def axBrCorrectEcho : ModalPred BrachaPred Value :=
  ModalPred.or (ModalPred.tfPred .echo) (ModalPred.bPred .echo)

/-- `(BrCorrect')` for `ready`: `TF[ready] ∨ B[ready]`. -/
def axBrCorrectReady : ModalPred BrachaPred Value :=
  ModalPred.or (ModalPred.tfPred .ready) (ModalPred.bPred .ready)

/-- `(BrCorrect'')`: `2 TF[bcst] ∨ 2 B[bcst]`. -/
def axBrCorrectBcst : ModalPred BrachaPred Value :=
  ModalPred.or (.boxAll (ModalPred.tfPred .bcst)) (.boxAll (ModalPred.bPred .bcst))

/-- Backward rules of Figure 10: `{(BrDeliver?), (BrReady?), (BrEcho?)}`. -/
def ThyBBBackward (Value : Type w) : Set (ModalPred BrachaPred Value) :=
  {axBrDeliverBack, axBrReadyBack, axBrEchoBack}

/-- Forward rules of Figure 10: `{(BrDeliver!), (BrReady!), (BrReady!!), (BrEcho!)}`. -/
def ThyBBForward (Value : Type w) : Set (ModalPred BrachaPred Value) :=
  {axBrDeliverFwd, axBrReadyFwd, axBrReadyAmp, axBrEchoFwd}

/-- Reachable structural invariants (all "Other" rules except `(BrBroadcast1)`,
which holds once an honest sender broadcasts or when the sender is Byzantine). -/
def ThyBBStructuralReachable (Value : Type w) : Set (ModalPred BrachaPred Value) :=
  {axBrEcho01, axBrCorrect, axBrCorrectEcho, axBrCorrectReady, axBrCorrectBcst}

/-- All "Other" rules of Figure 10. -/
def ThyBBStructural (Value : Type w) : Set (ModalPred BrachaPred Value) :=
  insert axBrBroadcast1 (ThyBBStructuralReachable Value)

/-- Safety sub-theory holding in every reachable operational trace state:
backward rules plus reachable structural invariants. -/
def ThyBBSafety (Value : Type w) : Set (ModalPred BrachaPred Value) :=
  ThyBBBackward Value ∪ ThyBBStructuralReachable Value

/-- Full Declarative Bracha Broadcast theory `ThyBB` (`2512.21137v2`, Fig. 10). -/
def ThyBB (Value : Type w) : Set (ModalPred BrachaPred Value) :=
  ThyBBBackward Value ∪ ThyBBForward Value ∪ ThyBBStructural Value

/-! ### Closedness of Every Formula in `ThyBB` -/

theorem closed_thyBB (φ : ModalPred BrachaPred Value) (h : φ ∈ ThyBB Value) : φ.Closed := by
  intro a ha
  rcases h with (hBack | hFwd) | hStruct
  · rcases hBack with rfl | rfl | rfl
    · simp [axBrDeliverBack, ModalPred.forallVal, ModalPred.imp, ModalPred.or,
        ModalPred.FreeVar, Term.FreeVar] at ha
    · simp [axBrReadyBack, ModalPred.forallVal, ModalPred.imp, ModalPred.or,
        ModalPred.FreeVar, Term.FreeVar] at ha
    · simp [axBrEchoBack, ModalPred.forallVal, ModalPred.imp, ModalPred.or,
        ModalPred.diaSome, ModalPred.FreeVar, Term.FreeVar] at ha
  · rcases hFwd with rfl | rfl | rfl | rfl
    · simp [axBrDeliverFwd, ModalPred.forallVal, ModalPred.imp, ModalPred.or,
        ModalPred.FreeVar, Term.FreeVar] at ha
    · simp [axBrReadyFwd, ModalPred.forallVal, ModalPred.imp, ModalPred.or,
        ModalPred.FreeVar, Term.FreeVar] at ha
    · simp [axBrReadyAmp, ModalPred.forallVal, ModalPred.imp, ModalPred.or,
        ModalPred.diaContra, ModalPred.FreeVar, Term.FreeVar] at ha
    · simp [axBrEchoFwd, ModalPred.forallVal, ModalPred.imp, ModalPred.or,
        ModalPred.diaSome, ModalPred.FreeVar, Term.FreeVar] at ha
  · rcases hStruct with rfl | hReach
    · simp [axBrBroadcast1, ModalPred.ex1, ModalPred.diaSome, ModalPred.FreeVar, Term.FreeVar] at ha
    · rcases hReach with rfl | rfl | rfl | rfl | rfl
      · simp [axBrEcho01, ModalPred.FreeVar, Term.FreeVar] at ha
      · simp [axBrCorrect, ModalPred.tfPred, ModalPred.forallVal, ModalPred.FreeVar, Term.FreeVar] at ha
      · simp [axBrCorrectEcho, ModalPred.or, ModalPred.tfPred, ModalPred.bPred, ModalPred.bMod,
          ModalPred.forallVal, ModalPred.FreeVar, Term.FreeVar] at ha
      · simp [axBrCorrectReady, ModalPred.or, ModalPred.tfPred, ModalPred.bPred, ModalPred.bMod,
          ModalPred.forallVal, ModalPred.FreeVar, Term.FreeVar] at ha
      · simp [axBrCorrectBcst, ModalPred.or, ModalPred.tfPred, ModalPred.bPred, ModalPred.bMod,
          ModalPred.forallVal, ModalPred.FreeVar, Term.FreeVar] at ha

/-! ### Direct `Semitopology3Valued.Formula` Formulations of Fixed-Value Bracha Rules & Properties -/

/-- `(BrDeliver?)` at fixed `v` as a `Semitopology3Valued.Formula`. -/
def brachaFormula_deliverBack (v : Value) : Formula (BrachaPred × Value) Empty :=
  Formula.imp (.atom (.dlvr, v)) (.existsQuorum (.atom (.ready, v)))

/-- `(BrReady?)` at fixed `v` as a `Semitopology3Valued.Formula`. -/
def brachaFormula_readyBack (v : Value) : Formula (BrachaPred × Value) Empty :=
  Formula.imp (.atom (.ready, v)) (.existsQuorum (.atom (.echo, v)))

/-- `(BrEcho?)` at fixed `v` as a `Semitopology3Valued.Formula`. -/
def brachaFormula_echoBack (v : Value) : Formula (BrachaPred × Value) Empty :=
  Formula.imp (.atom (.echo, v)) (.diaSome (.atom (.bcst, v)))

/-- `(BrDeliver!)` at fixed `v` as a `Semitopology3Valued.Formula`. -/
def brachaFormula_deliverFwd (v : Value) : Formula (BrachaPred × Value) Empty :=
  Formula.imp (.existsQuorum (.atom (.ready, v))) (.atom (.dlvr, v))

/-- `(BrReady!)` at fixed `v` as a `Semitopology3Valued.Formula`. -/
def brachaFormula_readyFwd (v : Value) : Formula (BrachaPred × Value) Empty :=
  Formula.imp (.existsQuorum (.atom (.echo, v))) (.atom (.ready, v))

/-- `(BrReady!!)` at fixed `v` as a `Semitopology3Valued.Formula`. -/
def brachaFormula_readyAmp (v : Value) : Formula (BrachaPred × Value) Empty :=
  Formula.imp (.contraQuorum (.atom (.ready, v))) (.atom (.ready, v))

/-- `(BrValidity)` at fixed `v` as a `Semitopology3Valued.Formula`. -/
def brachaFormula_validity (v : Value) : Formula (BrachaPred × Value) Empty :=
  Formula.imp (.diaSome (.atom (.bcst, v))) (.boxAll (.atom (.dlvr, v)))

/-- `(BrIntegrity)` at fixed `v` as a `Semitopology3Valued.Formula`. -/
def brachaFormula_integrity (v : Value) : Formula (BrachaPred × Value) Empty :=
  Formula.imp (.atom (.dlvr, v)) (.diaSome (.atom (.bcst, v)))

/-- `(BrTotality)` at fixed `v` as a `Semitopology3Valued.Formula`. -/
def brachaFormula_totality (v : Value) : Formula (BrachaPred × Value) Empty :=
  Formula.imp (.diaSome (.atom (.dlvr, v))) (.boxAll (.atom (.dlvr, v)))

/-- `3μQL` least-fixpoint formula expressing spatially-seeded crisp global
ready-amplification closure:
`μ X. (T(echo(v)) ∧ T(ready(v))) ∨ T(♢· X)`.
Starting from participants that honestly both echoed and readied `v`, any
contraquorum of seeded members amplifies `X` globally to all participants.
Because `T(♢· _)` is a crisp global modality, this least fixpoint stabilizes in
one unfolding (`brachaFormula_readyAmpClosure_eq_oneStep`), while still strictly
exceeding both its base seed and `T(□· echo(v))`
(`brachaFormula_readyAmpClosure_strictly_exceeds_base`) and remaining spatially
varying when no contraquorum is seeded
(`brachaFormula_readyAmpClosure_spatially_varying`). -/
def brachaFormula_readyAmpClosure (v : Value) : Formula (BrachaPred × Value) Unit :=
  .mu () (.or (.and (.isTrue (.atom (.echo, v))) (.isTrue (.atom (.ready, v))))
    (.isTrue (.contraQuorum (.var ()))))

end ThyBBDefinition

/-! ### Correctness Proofs for `ThyBB` (`2512.21137v2` §4.2, Lemmas 4.2.4–4.2.11, Props. 4.2.10–4.2.14) -/

section ThyBBProofs

variable {V : Type u} {Value : Type w} [DecidableEq Value]

private theorem TF_inf_TF_le_TF_inf (x y : ThreeVal) :
    ThreeVal.TF x ⊓ ThreeVal.TF y ≤ ThreeVal.TF (x ⊓ y) := by
  cases x <;> cases y <;> decide

private theorem valid_E_TF_of_axBrCorrect {μ : ModalModel V BrachaPred Value}
    (hCorr : ValidIn μ (axBrCorrect (Value := Value))) (v : Value) :
    ThreeVal.Valid (E μ.T (ThreeVal.TF ∘ fun p => μ.interp .ready p v)) ∧
    ThreeVal.Valid (E μ.T (ThreeVal.TF ∘ fun p => μ.interp .echo p v)) := by
  have hp₀ : ValidAt μ (Classical.choice μ.nonemptyV) axBrCorrect := hCorr _
  unfold ValidAt axBrCorrect denoteClosed at hp₀
  simp only [denote, ← ThreeVal.kAnd_eq_inf, ThreeVal.valid_kAnd_iff] at hp₀
  constructor
  · refine ThreeVal.valid_mono (E_mono μ.T ?_) hp₀.1
    intro p
    rw [denote_tfPred]
    exact iInf_le (fun w => ThreeVal.TF (μ.interp .ready p w)) v
  · refine ThreeVal.valid_mono (E_mono μ.T ?_) hp₀.2
    intro p
    rw [denote_tfPred]
    exact iInf_le (fun w => ThreeVal.TF (μ.interp .echo p w)) v

private theorem valid_E_TF_inf_of_axBrCorrect {μ : ModalModel V BrachaPred Value}
    (hCorr : ValidIn μ (axBrCorrect (Value := Value))) (v w : Value) :
    ThreeVal.Valid (E μ.T (ThreeVal.TF ∘ fun p => μ.interp .ready p v ⊓ μ.interp .ready p w)) ∧
    ThreeVal.Valid (E μ.T (ThreeVal.TF ∘ fun p => μ.interp .echo p v ⊓ μ.interp .echo p w)) := by
  have hp₀ : ValidAt μ (Classical.choice μ.nonemptyV) axBrCorrect := hCorr _
  unfold ValidAt axBrCorrect denoteClosed at hp₀
  simp only [denote, ← ThreeVal.kAnd_eq_inf, ThreeVal.valid_kAnd_iff] at hp₀
  constructor
  · refine ThreeVal.valid_mono (E_mono μ.T ?_) hp₀.1
    intro p
    rw [denote_tfPred]
    have h1 : forall3 (fun u => ThreeVal.TF (μ.interp .ready p u)) ≤
        ThreeVal.TF (μ.interp .ready p v) :=
      iInf_le (fun u => ThreeVal.TF (μ.interp .ready p u)) v
    have h2 : forall3 (fun u => ThreeVal.TF (μ.interp .ready p u)) ≤
        ThreeVal.TF (μ.interp .ready p w) :=
      iInf_le (fun u => ThreeVal.TF (μ.interp .ready p u)) w
    exact le_trans (le_inf h1 h2) (TF_inf_TF_le_TF_inf _ _)
  · refine ThreeVal.valid_mono (E_mono μ.T ?_) hp₀.2
    intro p
    rw [denote_tfPred]
    have h1 : forall3 (fun u => ThreeVal.TF (μ.interp .echo p u)) ≤
        ThreeVal.TF (μ.interp .echo p v) :=
      iInf_le (fun u => ThreeVal.TF (μ.interp .echo p u)) v
    have h2 : forall3 (fun u => ThreeVal.TF (μ.interp .echo p u)) ≤
        ThreeVal.TF (μ.interp .echo p w) :=
      iInf_le (fun u => ThreeVal.TF (μ.interp .echo p u)) w
    exact le_trans (le_inf h1 h2) (TF_inf_TF_le_TF_inf _ _)

private theorem some_eq_t_of_valid_and_no_b {f : V → ThreeVal}
    (hValid : ThreeVal.Valid (some f)) (hnob : ∀ p, f p ≠ .b) :
    some f = .t := by
  rcases (some_ne_f_iff f).mp hValid with ⟨p, hp⟩
  refine (some_eq_t_iff f).mpr ⟨p, ?_⟩
  cases h : f p with
  | f => exact (hp h).elim
  | b => exact (hnob p h).elim
  | t => rfl

private theorem some_const_b [Nonempty V] : some (fun _ : V => ThreeVal.b) = .b := by
  have hne : some (fun _ : V => ThreeVal.b) ≠ .f :=
    (some_ne_f_iff _).mpr ⟨Classical.arbitrary V, by decide⟩
  have hnt : some (fun _ : V => ThreeVal.b) ≠ .t := by
    intro ht
    rcases (some_eq_t_iff _).mp ht with ⟨_, h⟩
    cases h
  cases h : some (fun _ : V => ThreeVal.b) with
  | f => exact (hne h).elim
  | b => rfl
  | t => exact (hnt h).elim

/-! ### Semantic Unpacking Lemmas for Figure 10 and Figure 11 Formulas -/

theorem validAt_axBrDeliverBack_iff {μ : ModalModel V BrachaPred Value} (p : V) :
    ValidAt μ p axBrDeliverBack ↔
      ∀ v : Value, μ.interp .dlvr p v = .t → ThreeVal.Valid (E μ.T fun q => μ.interp .ready q v) := by
  unfold axBrDeliverBack
  rw [validAt_forallVal_iff]
  refine forall_congr' fun v => ?_
  rw [ModalPred.substVal_imp, validAt_imp_iff]
  rfl

theorem validAt_axBrReadyBack_iff {μ : ModalModel V BrachaPred Value} (p : V) :
    ValidAt μ p axBrReadyBack ↔
      ∀ v : Value, μ.interp .ready p v = .t → ThreeVal.Valid (E μ.T fun q => μ.interp .echo q v) := by
  unfold axBrReadyBack
  rw [validAt_forallVal_iff]
  refine forall_congr' fun v => ?_
  rw [ModalPred.substVal_imp, validAt_imp_iff]
  rfl

theorem validAt_axBrEchoBack_iff {μ : ModalModel V BrachaPred Value} (p : V) :
    ValidAt μ p axBrEchoBack ↔
      ∀ v : Value, μ.interp .echo p v = .t → ThreeVal.Valid (some fun q => μ.interp .bcst q v) := by
  unfold axBrEchoBack
  rw [validAt_forallVal_iff]
  refine forall_congr' fun v => ?_
  rw [ModalPred.substVal_imp, ModalPred.substVal_diaSome, validAt_imp_iff]
  unfold ValidAt
  rw [denoteClosed_diaSome]
  rfl

theorem validAt_axBrDeliverFwd_iff {μ : ModalModel V BrachaPred Value} (p : V) :
    ValidAt μ p axBrDeliverFwd ↔
      ∀ v : Value, E μ.T (fun q => μ.interp .ready q v) = .t → ThreeVal.Valid (μ.interp .dlvr p v) := by
  unfold axBrDeliverFwd
  rw [validAt_forallVal_iff]
  refine forall_congr' fun v => ?_
  rw [ModalPred.substVal_imp, validAt_imp_iff]
  rfl

theorem validAt_axBrReadyFwd_iff {μ : ModalModel V BrachaPred Value} (p : V) :
    ValidAt μ p axBrReadyFwd ↔
      ∀ v : Value, E μ.T (fun q => μ.interp .echo q v) = .t → ThreeVal.Valid (μ.interp .ready p v) := by
  unfold axBrReadyFwd
  rw [validAt_forallVal_iff]
  refine forall_congr' fun v => ?_
  rw [ModalPred.substVal_imp, validAt_imp_iff]
  rfl

theorem validAt_axBrReadyAmp_iff {μ : ModalModel V BrachaPred Value} (p : V) :
    ValidAt μ p axBrReadyAmp ↔
      ∀ v : Value, D μ.T (fun q => μ.interp .ready q v) = .t → ThreeVal.Valid (μ.interp .ready p v) := by
  unfold axBrReadyAmp
  rw [validAt_forallVal_iff]
  refine forall_congr' fun v => ?_
  rw [ModalPred.substVal_imp, ModalPred.substVal_diaContra, validAt_imp_iff, denoteClosed_diaContra]
  rfl

theorem validAt_axBrEchoFwd_iff {μ : ModalModel V BrachaPred Value} (p : V) :
    ValidAt μ p axBrEchoFwd ↔
      ∀ v : Value, some (fun q => μ.interp .bcst q v) = .t →
        ∃ w : Value, ThreeVal.Valid (μ.interp .echo p w) := by
  unfold axBrEchoFwd
  rw [validAt_forallVal_iff]
  refine forall_congr' fun v => ?_
  rw [ModalPred.substVal_imp, ModalPred.substVal_diaSome, validAt_imp_iff, denoteClosed_diaSome]
  have hEx : (ModalPred.ex 1 (.pred BrachaPred.echo (.var 1))).substVal 0 v =
      .ex 1 (.pred BrachaPred.echo (.var 1)) := by
    simp [ModalPred.substVal, Term.substVal]
  rw [hEx]
  unfold ValidAt
  rw [denoteClosed_ex_eq_substVal, valid_exists3_iff]
  rfl

theorem validAt_axBrEcho01_iff {μ : ModalModel V BrachaPred Value} (p : V) :
    ValidAt μ p axBrEcho01 ↔
      ∀ v w : Value, μ.interp .echo p v = .t → μ.interp .echo p w = .t → v = w := by
  unfold ValidAt axBrEcho01
  rw [denoteClosed_ex01_eq_substVal, valid_exists01_iff]
  rfl

theorem validAt_axBrBroadcast1_iff {μ : ModalModel V BrachaPred Value} (p : V) :
    ValidAt μ p axBrBroadcast1 ↔
      (∃ v : Value, ThreeVal.Valid (some fun q => μ.interp .bcst q v)) ∧
      (∀ v w : Value, some (fun q => μ.interp .bcst q v) = .t →
        some (fun q => μ.interp .bcst q w) = .t → v = w) := by
  unfold ValidAt axBrBroadcast1
  rw [denoteClosed_ex1_eq_substVal]
  have hFun : (fun v => denoteClosed μ ((ModalPred.diaSome (.pred .bcst (.var 0))).substVal 0 v) p) =
      fun v => some (fun q => μ.interp .bcst q v) := by
    funext v
    rw [ModalPred.substVal_diaSome, denoteClosed_diaSome]
    rfl
  rw [hFun, valid_exists1_iff, valid_exists01_iff]

theorem validAt_consistency_iff {μ : ModalModel V BrachaPred Value} (p : V) :
    ValidAt μ p (.ex01 0 (ModalPred.diaSome (.pred .dlvr (.var 0)))) ↔
      ∀ v w : Value, some (fun q => μ.interp .dlvr q v) = .t →
        some (fun q => μ.interp .dlvr q w) = .t → v = w := by
  unfold ValidAt
  rw [denoteClosed_ex01_eq_substVal]
  have hFun : (fun v => denoteClosed μ ((ModalPred.diaSome (.pred .dlvr (.var 0))).substVal 0 v) p) =
      fun v => some (fun q => μ.interp .dlvr q v) := by
    funext v
    rw [ModalPred.substVal_diaSome, denoteClosed_diaSome]
    rfl
  rw [hFun, valid_exists01_iff]

theorem validAt_noDup_iff {μ : ModalModel V BrachaPred Value} (p : V) :
    ValidAt μ p (.ex01 0 (.pred .dlvr (.var 0))) ↔
      ∀ v w : Value, μ.interp .dlvr p v = .t → μ.interp .dlvr p w = .t → v = w := by
  unfold ValidAt
  rw [denoteClosed_ex01_eq_substVal, valid_exists01_iff]
  rfl

/-- `2512.21137v2` Lemma 4.2.4: in any model of `ThyBB`, either every participant
has crisp `bcst` and there is a unique value `v` with `T (3 bcst(v))` valid
everywhere, or `B bcst(v)` holds for all `v` and all participants; and the two
cases are mutually exclusive. -/
theorem lemma_4_2_4 {μ : ModalModel V BrachaPred Value}
    (hBB : ValidTheory μ (ThyBB Value)) :
    ((∀ p, ValidAt μ p (ModalPred.tfPred .bcst)) ∧
      ∃! v : Value, ∀ p, ValidAt μ p (ModalPred.tMod (ModalPred.diaSome (.pred .bcst (.val v))))) ∨
    (∀ v : Value, ∀ p, ValidAt μ p (ModalPred.bMod (.pred .bcst (.val v)))) := by
  have hBcstCorr : ValidIn μ (axBrCorrectBcst (Value := Value)) :=
    hBB axBrCorrectBcst (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl))))))
  have hBcst1 : ValidIn μ (axBrBroadcast1 (Value := Value)) :=
    hBB axBrBroadcast1 (Or.inr (Or.inl rfl))
  have hp₀ : ValidAt μ (Classical.choice μ.nonemptyV) axBrCorrectBcst := hBcstCorr _
  unfold ValidAt axBrCorrectBcst at hp₀
  rw [denoteClosed_or, ThreeVal.valid_kOr_iff] at hp₀
  rcases hp₀ with hAllTF | hAllB
  · left
    have hTF : ∀ p, ValidAt μ p (ModalPred.tfPred .bcst) := fun p =>
      (all_ne_f_iff _).mp hAllTF p
    have hnob : ∀ p v, μ.interp .bcst p v ≠ .b := fun p =>
      (validAt_tfPred_iff μ p .bcst).mp (hTF p)
    rcases (validAt_axBrBroadcast1_iff (Classical.choice μ.nonemptyV)).mp
        (hBcst1 (Classical.choice μ.nonemptyV)) with ⟨⟨v, hv⟩, h01⟩
    have hvEqT : some (fun q => μ.interp .bcst q v) = .t :=
      some_eq_t_of_valid_and_no_b hv (fun q => hnob q v)
    refine ⟨hTF, ⟨v, ?_, ?_⟩⟩
    · intro p
      rw [validAt_tMod_iff, denoteClosed_diaSome]
      exact hvEqT
    · intro w hw
      have hwT : some (fun q => μ.interp .bcst q w) = .t := by
        have hwp := hw (Classical.choice μ.nonemptyV)
        rw [validAt_tMod_iff, denoteClosed_diaSome] at hwp
        exact hwp
      exact h01 w v hwT hvEqT
  · right
    intro v p
    have hpB : ValidAt μ p (ModalPred.bPred .bcst) := (all_ne_f_iff _).mp hAllB p
    have hb := (validAt_bPred_iff μ p .bcst).mp hpB v
    unfold ValidAt
    rw [denoteClosed_bMod, ThreeVal.valid_B_iff]
    exact hb

/-- Mutual exclusivity of the two branches of `lemma_4_2_4` (using nonemptiness
of `V` and `Value`). -/
theorem lemma_4_2_4_exclusive {μ : ModalModel V BrachaPred Value} :
    ¬ ((∀ p, ValidAt μ p (ModalPred.tfPred .bcst)) ∧
        (∀ v : Value, ∀ p, ValidAt μ p (ModalPred.bMod (.pred .bcst (.val v))))) := by
  rintro ⟨hTF, hB⟩
  let p₀ : V := Classical.choice μ.nonemptyV
  let v₀ : Value := Classical.choice μ.nonemptyValue
  have h1 : μ.interp .bcst p₀ v₀ ≠ .b := (validAt_tfPred_iff μ p₀ .bcst).mp (hTF p₀) v₀
  have h2 : μ.interp .bcst p₀ v₀ = .b := by
    have h := hB v₀ p₀
    unfold ValidAt at h
    rw [denoteClosed_bMod, ThreeVal.valid_B_iff] at h
    exact h
  exact h1 h2

/-- `2512.21137v2` Lemma 4.2.6. -/
theorem lemma_4_2_6 {μ : ModalModel V BrachaPred Value}
    (h : ∃! v : Value, ∀ p, ValidAt μ p (ModalPred.tMod (ModalPred.diaSome (.pred .bcst (.val v))))) :
    ∀ p, ∃! v : Value, ValidAt μ p (ModalPred.tMod (ModalPred.diaSome (.pred .bcst (.val v)))) := by
  rcases h with ⟨v, hv, huniq⟩
  intro p
  refine ⟨v, hv p, fun w hw => ?_⟩
  apply huniq w
  intro q
  dsimp only at hw
  rw [validAt_tMod_iff, denoteClosed_diaSome] at hw ⊢
  exact hw

/-- `2512.21137v2` Lemma 4.2.7(1)–(4). -/
theorem lemma_4_2_7 {μ : ModalModel V BrachaPred Value}
    (hBB : ValidTheory μ (ThyBB Value)) (v : Value) :
    ValidIn μ (ModalPred.imp (ModalPred.diaSome (.pred .bcst (.val v))) (.pred .echo (.val v))) ∧
    ValidIn μ (ModalPred.imp (ModalPred.diaSome (.pred .bcst (.val v))) (.boxAll (.pred .echo (.val v)))) ∧
    ValidIn μ (ModalPred.imp (.boxQuorum (.pred .echo (.val v))) (.boxAll (.pred .ready (.val v)))) ∧
    ValidIn μ (ModalPred.imp (.boxQuorum (.pred .ready (.val v))) (.boxAll (.pred .dlvr (.val v)))) := by
  have hEchoFwd : ValidIn μ (axBrEchoFwd (Value := Value)) :=
    hBB axBrEchoFwd (Or.inl (Or.inr (Or.inr (Or.inr (Or.inr rfl)))))
  have hEchoBack : ValidIn μ (axBrEchoBack (Value := Value)) :=
    hBB axBrEchoBack (Or.inl (Or.inl (Or.inr (Or.inr rfl))))
  have hCorrEcho : ValidIn μ (axBrCorrectEcho (Value := Value)) :=
    hBB axBrCorrectEcho (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))
  have hReadyFwd : ValidIn μ (axBrReadyFwd (Value := Value)) :=
    hBB axBrReadyFwd (Or.inl (Or.inr (Or.inr (Or.inl rfl))))
  have hDeliverFwd : ValidIn μ (axBrDeliverFwd (Value := Value)) :=
    hBB axBrDeliverFwd (Or.inl (Or.inr (Or.inl rfl)))
  have hPart1 :
      ValidIn μ (ModalPred.imp (ModalPred.diaSome (.pred .bcst (.val v))) (.pred .echo (.val v))) := by
    intro p
    rw [validAt_imp_iff, denoteClosed_diaSome]
    intro hBcstT
    have hBcstT' : some (fun q => μ.interp .bcst q v) = .t := hBcstT
    rcases (validAt_axBrEchoFwd_iff p).mp (hEchoFwd p) v hBcstT' with ⟨w, hwValid⟩
    have hCE := hCorrEcho p
    unfold ValidAt axBrCorrectEcho at hCE
    rw [denoteClosed_or, ThreeVal.valid_kOr_iff] at hCE
    rcases hCE with hTFecho | hBecho
    · have hnobEcho : μ.interp .echo p w ≠ .b :=
        (validAt_tfPred_iff μ p .echo).mp hTFecho w
      have hwT : μ.interp .echo p w = .t := by
        cases hEq : μ.interp .echo p w with
        | f => exact (hwValid hEq).elim
        | b => exact (hnobEcho hEq).elim
        | t => rfl
      have hBcstWValid : ThreeVal.Valid (some fun q => μ.interp .bcst q w) :=
        (validAt_axBrEchoBack_iff p).mp (hEchoBack p) w hwT
      rcases lemma_4_2_4 hBB with ⟨hTFbcst, hUniqBcst⟩ | hAllB
      · have hnobBcst : ∀ q, μ.interp .bcst q w ≠ .b := fun q =>
          (validAt_tfPred_iff μ q .bcst).mp (hTFbcst q) w
        have hBcstWT : some (fun q => μ.interp .bcst q w) = .t :=
          some_eq_t_of_valid_and_no_b hBcstWValid hnobBcst
        rcases lemma_4_2_6 hUniqBcst p with ⟨u, _, huUniq⟩
        have hvu : v = u := huUniq v (by
          dsimp only; rw [validAt_tMod_iff, denoteClosed_diaSome]; exact hBcstT')
        have hwu : w = u := huUniq w (by
          dsimp only; rw [validAt_tMod_iff, denoteClosed_diaSome]; exact hBcstWT)
        have hvw : w = v := hwu.trans hvu.symm
        subst hvw
        exact hwValid
      · have hAllBv : (fun q => μ.interp .bcst q v) = fun _ => .b := by
          funext q
          have h := hAllB v q
          unfold ValidAt at h
          rw [denoteClosed_bMod, ThreeVal.valid_B_iff] at h
          exact h
        have : Nonempty V := μ.nonemptyV
        rw [hAllBv, some_const_b] at hBcstT'
        cases hBcstT'
    · have hbv : μ.interp .echo p v = .b := (validAt_bPred_iff μ p .echo).mp hBecho v
      unfold ValidAt denoteClosed
      simp [denote, Term.eval, hbv, ThreeVal.Valid]
  refine ⟨hPart1, ?_, ?_, ?_⟩
  · intro p
    rw [validAt_imp_iff, denoteClosed_diaSome]
    intro hBcstT
    unfold ValidAt denoteClosed
    simp only [denote]
    refine (all_ne_f_iff _).mpr fun q => ?_
    have hq := (validAt_imp_iff μ q _ _).mp (hPart1 q)
    rw [denoteClosed_diaSome] at hq
    exact hq hBcstT
  · intro p
    rw [validAt_imp_iff]
    intro hEchoQ
    unfold ValidAt denoteClosed
    simp only [denote]
    refine (all_ne_f_iff _).mpr fun q => (validAt_axBrReadyFwd_iff q).mp (hReadyFwd q) v hEchoQ
  · intro p
    rw [validAt_imp_iff]
    intro hReadyQ
    unfold ValidAt denoteClosed
    simp only [denote]
    refine (all_ne_f_iff _).mpr fun q => (validAt_axBrDeliverFwd_iff q).mp (hDeliverFwd q) v hReadyQ

/-- `2512.21137v2` Lemma 4.2.9(1)–(2). -/
theorem lemma_4_2_9 {μ : ModalModel V BrachaPred Value}
    (hCorr : ValidIn μ (axBrCorrect (Value := Value))) (v : Value) :
    (ValidIn μ (.boxAll (.pred .echo (.val v))) →
      ValidIn μ (ModalPred.tMod (.boxQuorum (.pred .echo (.val v))))) ∧
    (ValidIn μ (.boxAll (.pred .ready (.val v))) →
      ValidIn μ (ModalPred.tMod (.boxQuorum (.pred .ready (.val v))))) := by
  have ⟨hTFReady, hTFEcho⟩ := valid_E_TF_of_axBrCorrect hCorr v
  constructor
  · intro hAll p
    have hAll' : ThreeVal.Valid (all fun q => μ.interp .echo q v) := hAll p
    have hT := valid_T_E_of_valid_all_and_E_TF μ.T hAll' hTFEcho
    rw [validAt_tMod_iff]
    exact (ThreeVal.valid_T_iff _).mp hT
  · intro hAll p
    have hAll' : ThreeVal.Valid (all fun q => μ.interp .ready q v) := hAll p
    have hT := valid_T_E_of_valid_all_and_E_TF μ.T hAll' hTFReady
    rw [validAt_tMod_iff]
    exact (ThreeVal.valid_T_iff _).mp hT

/-- `2512.21137v2` Proposition 4.2.10 (**Validity**): `ThyBB ⊨_μ 3 bcst(v) → 2 dlvr(v)`. -/
theorem thyBB_validity {μ : ModalModel V BrachaPred Value}
    (hBB : ValidTheory μ (ThyBB Value)) (v : Value) :
    ValidIn μ (ModalPred.imp (ModalPred.diaSome (.pred .bcst (.val v)))
      (.boxAll (.pred .dlvr (.val v)))) := by
  have hCorr : ValidIn μ (axBrCorrect (Value := Value)) :=
    hBB axBrCorrect (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
  have ⟨_, h7_2, h7_3, h7_4⟩ := lemma_4_2_7 hBB v
  have ⟨h9_1, h9_2⟩ := lemma_4_2_9 hCorr v
  intro p
  rw [validAt_imp_iff]
  intro hBcstT
  have hAllEcho : ValidIn μ (.boxAll (.pred .echo (.val v))) := fun q =>
    (validAt_imp_iff μ q _ _).mp (h7_2 q) hBcstT
  have hTEchoQ : ValidIn μ (ModalPred.tMod (.boxQuorum (.pred .echo (.val v)))) :=
    h9_1 hAllEcho
  have hAllReady : ValidIn μ (.boxAll (.pred .ready (.val v))) := fun q =>
    (validAt_imp_iff μ q _ _).mp (h7_3 q) ((validAt_tMod_iff μ q _).mp (hTEchoQ q))
  have hTReadyQ : ValidIn μ (ModalPred.tMod (.boxQuorum (.pred .ready (.val v)))) :=
    h9_2 hAllReady
  exact (validAt_imp_iff μ p _ _).mp (h7_4 p) ((validAt_tMod_iff μ p _).mp (hTReadyQ p))

/-- `2512.21137v2` Lemma 4.2.11(1)–(3) in any 3-twined model satisfying `(BrCorrect)`. -/
theorem lemma_4_2_11 {μ : ModalModel V BrachaPred Value}
    (h3 : μ.T.Is3Twined) (hCorr : ValidIn μ (axBrCorrect (Value := Value))) (v w : Value) :
    (ValidIn μ (.boxQuorum (.pred .ready (.val v))) →
      ValidIn μ (ModalPred.tMod (ModalPred.diaContra (.pred .ready (.val v))))) ∧
    (ValidIn μ (.and (.boxQuorum (.pred .echo (.val v))) (.boxQuorum (.pred .echo (.val w)))) →
      ValidIn μ (ModalPred.tMod (ModalPred.diaSome
        (.and (.pred .echo (.val v)) (.pred .echo (.val w)))))) ∧
    (ValidIn μ (.and (.boxQuorum (.pred .ready (.val v))) (.boxQuorum (.pred .ready (.val w)))) →
      ValidIn μ (ModalPred.tMod (ModalPred.diaSome
        (.and (.pred .ready (.val v)) (.pred .ready (.val w)))))) := by
  have ⟨hTFReady, _⟩ := valid_E_TF_of_axBrCorrect hCorr v
  have ⟨hTFReadyInf, hTFEchoInf⟩ := valid_E_TF_inf_of_axBrCorrect hCorr v w
  refine ⟨?_, ?_, ?_⟩
  · intro hReadyQ p
    have hReadyQ' : ThreeVal.Valid (E μ.T fun q => μ.interp .ready q v) := hReadyQ p
    have hD := valid_D_inf_of_is3Twined h3 hReadyQ' hTFReady
    have hEq : (fun q => μ.interp .ready q v ⊓ (ThreeVal.TF ∘ fun r => μ.interp .ready r v) q) =
        ThreeVal.T ∘ fun q => μ.interp .ready q v := by
      funext q
      exact ThreeVal.inf_TF_eq_T (μ.interp .ready q v)
    rw [hEq, ← T_D] at hD
    rw [validAt_tMod_iff, denoteClosed_diaContra]
    exact (ThreeVal.valid_T_iff _).mp hD
  · intro hEchoBoth p
    have hBoth := hEchoBoth p
    unfold ValidAt denoteClosed at hBoth
    simp only [denote, ← ThreeVal.kAnd_eq_inf, ThreeVal.valid_kAnd_iff] at hBoth
    have hD := valid_D_inf_of_is3Twined h3 hBoth.1 hBoth.2
    have hT := valid_T_some_of_valid_E_TF_and_D μ.T hTFEchoInf hD
    rw [validAt_tMod_iff, denoteClosed_diaSome]
    exact (ThreeVal.valid_T_iff _).mp hT
  · intro hReadyBoth p
    have hBoth := hReadyBoth p
    unfold ValidAt denoteClosed at hBoth
    simp only [denote, ← ThreeVal.kAnd_eq_inf, ThreeVal.valid_kAnd_iff] at hBoth
    have hD := valid_D_inf_of_is3Twined h3 hBoth.1 hBoth.2
    have hT := valid_T_some_of_valid_E_TF_and_D μ.T hTFReadyInf hD
    rw [validAt_tMod_iff, denoteClosed_diaSome]
    exact (ThreeVal.valid_T_iff _).mp hT

/-- `2512.21137v2` Proposition 4.2.12 (**Consistency**), proved from the
safety sub-theory `ThyBBSafety` alone (no forward rules needed). -/
theorem thyBB_consistency_of_safety {μ : ModalModel V BrachaPred Value}
    (h3 : μ.T.Is3Twined) (hSafe : ValidTheory μ (ThyBBSafety Value)) :
    ValidIn μ (.ex01 0 (ModalPred.diaSome (.pred .dlvr (.var 0)))) := by
  have hDelBack : ValidIn μ (axBrDeliverBack (Value := Value)) :=
    hSafe axBrDeliverBack (Or.inl (Or.inl rfl))
  have hReadyBack : ValidIn μ (axBrReadyBack (Value := Value)) :=
    hSafe axBrReadyBack (Or.inl (Or.inr (Or.inl rfl)))
  have hEcho01 : ValidIn μ (axBrEcho01 (Value := Value)) :=
    hSafe axBrEcho01 (Or.inr (Or.inl rfl))
  have hCorr : ValidIn μ (axBrCorrect (Value := Value)) :=
    hSafe axBrCorrect (Or.inr (Or.inr (Or.inl rfl)))
  intro p
  rw [validAt_consistency_iff]
  intro v w hvT hwT
  rcases (some_eq_t_iff _).mp hvT with ⟨p₁, hp₁⟩
  rcases (some_eq_t_iff _).mp hwT with ⟨p₂, hp₂⟩
  have hReadyQv : ThreeVal.Valid (E μ.T fun q => μ.interp .ready q v) :=
    (validAt_axBrDeliverBack_iff p₁).mp (hDelBack p₁) v hp₁
  have hReadyQw : ThreeVal.Valid (E μ.T fun q => μ.interp .ready q w) :=
    (validAt_axBrDeliverBack_iff p₂).mp (hDelBack p₂) w hp₂
  have hReadyBoth : ValidIn μ (.and (.boxQuorum (.pred .ready (.val v)))
      (.boxQuorum (.pred .ready (.val w)))) := by
    intro q
    unfold ValidAt denoteClosed
    simp only [denote, ← ThreeVal.kAnd_eq_inf, ThreeVal.valid_kAnd_iff]
    exact ⟨hReadyQv, hReadyQw⟩
  have hSomeReady := (lemma_4_2_11 h3 hCorr v w).2.2 hReadyBoth p
  rw [validAt_tMod_iff, denoteClosed_diaSome] at hSomeReady
  rcases (some_eq_t_iff _).mp hSomeReady with ⟨q, hq⟩
  change μ.interp .ready q v ⊓ μ.interp .ready q w = .t at hq
  rw [← ThreeVal.kAnd_eq_inf, ThreeVal.kAnd_eq_t_iff] at hq
  have hEchoQv : ThreeVal.Valid (E μ.T fun r => μ.interp .echo r v) :=
    (validAt_axBrReadyBack_iff q).mp (hReadyBack q) v hq.1
  have hEchoQw : ThreeVal.Valid (E μ.T fun r => μ.interp .echo r w) :=
    (validAt_axBrReadyBack_iff q).mp (hReadyBack q) w hq.2
  have hEchoBoth : ValidIn μ (.and (.boxQuorum (.pred .echo (.val v)))
      (.boxQuorum (.pred .echo (.val w)))) := by
    intro r
    unfold ValidAt denoteClosed
    simp only [denote, ← ThreeVal.kAnd_eq_inf, ThreeVal.valid_kAnd_iff]
    exact ⟨hEchoQv, hEchoQw⟩
  have hSomeEcho := (lemma_4_2_11 h3 hCorr v w).2.1 hEchoBoth p
  rw [validAt_tMod_iff, denoteClosed_diaSome] at hSomeEcho
  rcases (some_eq_t_iff _).mp hSomeEcho with ⟨r, hr⟩
  change μ.interp .echo r v ⊓ μ.interp .echo r w = .t at hr
  have hE01r : ThreeVal.Valid (exists01 fun u => μ.interp .echo r u) :=
    (valid_exists01_iff _).mpr ((validAt_axBrEcho01_iff r).mp (hEcho01 r))
  exact eq_of_valid_exists01_and_T_inf (Or.inl hE01r) ((ThreeVal.valid_T_iff _).mpr hr)

/-- `2512.21137v2` Proposition 4.2.12 (**No Duplication**), derived directly
from Consistency on `ThyBBSafety`. -/
theorem thyBB_noDup_of_safety {μ : ModalModel V BrachaPred Value}
    (h3 : μ.T.Is3Twined) (hSafe : ValidTheory μ (ThyBBSafety Value)) :
    ValidIn μ (.ex01 0 (.pred .dlvr (.var 0))) := by
  have hCons := thyBB_consistency_of_safety h3 hSafe
  intro p
  rw [validAt_noDup_iff]
  intro v w hv hw
  exact (validAt_consistency_iff p).mp (hCons p) v w
    ((some_eq_t_iff fun q => μ.interp .dlvr q v).mpr ⟨p, hv⟩)
    ((some_eq_t_iff fun q => μ.interp .dlvr q w).mpr ⟨p, hw⟩)

/-- `2512.21137v2` Proposition 4.2.13 (**Integrity**), proved from `ThyBBSafety` alone. -/
theorem thyBB_integrity_of_safety {μ : ModalModel V BrachaPred Value}
    (h3 : μ.T.Is3Twined) (hSafe : ValidTheory μ (ThyBBSafety Value)) (v : Value) :
    ValidIn μ (ModalPred.imp (.pred .dlvr (.val v)) (ModalPred.diaSome (.pred .bcst (.val v)))) := by
  have hDelBack : ValidIn μ (axBrDeliverBack (Value := Value)) :=
    hSafe axBrDeliverBack (Or.inl (Or.inl rfl))
  have hReadyBack : ValidIn μ (axBrReadyBack (Value := Value)) :=
    hSafe axBrReadyBack (Or.inl (Or.inr (Or.inl rfl)))
  have hEchoBack : ValidIn μ (axBrEchoBack (Value := Value)) :=
    hSafe axBrEchoBack (Or.inl (Or.inr (Or.inr rfl)))
  have hCorr : ValidIn μ (axBrCorrect (Value := Value)) :=
    hSafe axBrCorrect (Or.inr (Or.inr (Or.inl rfl)))
  intro p
  rw [validAt_imp_iff]
  intro hpDlvr
  have hReadyQv : ThreeVal.Valid (E μ.T fun q => μ.interp .ready q v) :=
    (validAt_axBrDeliverBack_iff p).mp (hDelBack p) v hpDlvr
  have hReadyBoth : ValidIn μ (.and (.boxQuorum (.pred .ready (.val v)))
      (.boxQuorum (.pred .ready (.val v)))) := by
    intro q
    unfold ValidAt denoteClosed
    simp only [denote, ← ThreeVal.kAnd_eq_inf, ThreeVal.valid_kAnd_iff]
    exact ⟨hReadyQv, hReadyQv⟩
  have hSomeReady := (lemma_4_2_11 h3 hCorr v v).2.2 hReadyBoth p
  rw [validAt_tMod_iff, denoteClosed_diaSome] at hSomeReady
  rcases (some_eq_t_iff _).mp hSomeReady with ⟨q, hq⟩
  change μ.interp .ready q v ⊓ μ.interp .ready q v = .t at hq
  rw [inf_idem] at hq
  have hEchoQv : ThreeVal.Valid (E μ.T fun r => μ.interp .echo r v) :=
    (validAt_axBrReadyBack_iff q).mp (hReadyBack q) v hq
  have hEchoBoth : ValidIn μ (.and (.boxQuorum (.pred .echo (.val v)))
      (.boxQuorum (.pred .echo (.val v)))) := by
    intro r
    unfold ValidAt denoteClosed
    simp only [denote, ← ThreeVal.kAnd_eq_inf, ThreeVal.valid_kAnd_iff]
    exact ⟨hEchoQv, hEchoQv⟩
  have hSomeEcho := (lemma_4_2_11 h3 hCorr v v).2.1 hEchoBoth p
  rw [validAt_tMod_iff, denoteClosed_diaSome] at hSomeEcho
  rcases (some_eq_t_iff _).mp hSomeEcho with ⟨r, hr⟩
  change μ.interp .echo r v ⊓ μ.interp .echo r v = .t at hr
  rw [inf_idem] at hr
  unfold ValidAt
  rw [denoteClosed_diaSome]
  exact (validAt_axBrEchoBack_iff r).mp (hEchoBack r) v hr

theorem validTheory_safety_of_thyBB {μ : ModalModel V BrachaPred Value}
    (hBB : ValidTheory μ (ThyBB Value)) : ValidTheory μ (ThyBBSafety Value) := by
  intro φ hφ
  rcases hφ with hBack | hStruct
  · exact hBB φ (Or.inl (Or.inl hBack))
  · exact hBB φ (Or.inr (Or.inr hStruct))

/-- `2512.21137v2` Proposition 4.2.12 (**Consistency**): `ThyBB ⊨_μ ∃01 a. 3 dlvr(a)`. -/
theorem thyBB_consistency {μ : ModalModel V BrachaPred Value}
    (h3 : μ.T.Is3Twined) (hBB : ValidTheory μ (ThyBB Value)) :
    ValidIn μ (.ex01 0 (ModalPred.diaSome (.pred .dlvr (.var 0)))) :=
  thyBB_consistency_of_safety h3 (validTheory_safety_of_thyBB hBB)

/-- `2512.21137v2` Proposition 4.2.12 (**No Duplication**): `ThyBB ⊨_μ ∃01 a. dlvr(a)`. -/
theorem thyBB_noDup {μ : ModalModel V BrachaPred Value}
    (h3 : μ.T.Is3Twined) (hBB : ValidTheory μ (ThyBB Value)) :
    ValidIn μ (.ex01 0 (.pred .dlvr (.var 0))) :=
  thyBB_noDup_of_safety h3 (validTheory_safety_of_thyBB hBB)

/-- `2512.21137v2` Proposition 4.2.13 (**Integrity**): `ThyBB ⊨_μ dlvr(v) → 3 bcst(v)`. -/
theorem thyBB_integrity {μ : ModalModel V BrachaPred Value}
    (h3 : μ.T.Is3Twined) (hBB : ValidTheory μ (ThyBB Value)) (v : Value) :
    ValidIn μ (ModalPred.imp (.pred .dlvr (.val v)) (ModalPred.diaSome (.pred .bcst (.val v)))) :=
  thyBB_integrity_of_safety h3 (validTheory_safety_of_thyBB hBB) v

/-- `2512.21137v2` Proposition 4.2.14 (**Totality**): `ThyBB ⊨_μ 3 dlvr(v) → 2 dlvr(v)`. -/
theorem thyBB_totality {μ : ModalModel V BrachaPred Value}
    (h3 : μ.T.Is3Twined) (hBB : ValidTheory μ (ThyBB Value)) (v : Value) :
    ValidIn μ (ModalPred.imp (ModalPred.diaSome (.pred .dlvr (.val v)))
      (.boxAll (.pred .dlvr (.val v)))) := by
  have hDelBack : ValidIn μ (axBrDeliverBack (Value := Value)) :=
    hBB axBrDeliverBack (Or.inl (Or.inl (Or.inl rfl)))
  have hReadyAmp : ValidIn μ (axBrReadyAmp (Value := Value)) :=
    hBB axBrReadyAmp (Or.inl (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))
  have hDelFwd : ValidIn μ (axBrDeliverFwd (Value := Value)) :=
    hBB axBrDeliverFwd (Or.inl (Or.inr (Or.inl rfl)))
  have hCorr : ValidIn μ (axBrCorrect (Value := Value)) :=
    hBB axBrCorrect (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
  intro p
  rw [validAt_imp_iff, denoteClosed_diaSome]
  intro hSomeDlvr
  rcases (some_eq_t_iff _).mp hSomeDlvr with ⟨p₀, hp₀⟩
  have hReadyQ : ValidIn μ (.boxQuorum (.pred .ready (.val v))) := fun _ =>
    (validAt_axBrDeliverBack_iff p₀).mp (hDelBack p₀) v hp₀
  have hTDReady := (lemma_4_2_11 h3 hCorr v v).1 hReadyQ
  have hAllReady : ValidIn μ (.boxAll (.pred .ready (.val v))) := by
    intro q
    unfold ValidAt denoteClosed
    simp only [denote]
    refine (all_ne_f_iff _).mpr fun r => ?_
    have hD : D μ.T (fun s => μ.interp .ready s v) = .t := by
      have h := hTDReady r
      rw [validAt_tMod_iff, denoteClosed_diaContra] at h
      exact h
    exact (validAt_axBrReadyAmp_iff r).mp (hReadyAmp r) v hD
  have hTReadyQ := (lemma_4_2_9 hCorr v).2 hAllReady
  unfold ValidAt denoteClosed
  simp only [denote]
  refine (all_ne_f_iff _).mpr fun q => ?_
  have hE : E μ.T (fun s => μ.interp .ready s v) = .t := (validAt_tMod_iff μ q _).mp (hTReadyQ q)
  exact (validAt_axBrDeliverFwd_iff q).mp (hDelFwd q) v hE

/-! ### Active Connection to `Semitopology3Valued.Formula` (Embedding & `3μQL` Fixpoint) -/

/-- Fixed-value Bracha rules and properties validate directly as
`Semitopology3Valued.Formula.ValidEverywhere` in every 3-twined model of `ThyBB`,
routed through `validIn_formulaToModalPred_iff_validEverywhere`. -/
theorem thyBB_formula_validEverywhere {μ : ModalModel V BrachaPred Value}
    (h3 : μ.T.Is3Twined) (hBB : ValidTheory μ (ThyBB Value)) (v : Value)
    (fenv : Empty → V → ThreeVal) :
    Formula.ValidEverywhere μ.T (modelAtomVal μ) fenv (brachaFormula_deliverBack v) ∧
    Formula.ValidEverywhere μ.T (modelAtomVal μ) fenv (brachaFormula_readyBack v) ∧
    Formula.ValidEverywhere μ.T (modelAtomVal μ) fenv (brachaFormula_echoBack v) ∧
    Formula.ValidEverywhere μ.T (modelAtomVal μ) fenv (brachaFormula_deliverFwd v) ∧
    Formula.ValidEverywhere μ.T (modelAtomVal μ) fenv (brachaFormula_readyFwd v) ∧
    Formula.ValidEverywhere μ.T (modelAtomVal μ) fenv (brachaFormula_readyAmp v) ∧
    Formula.ValidEverywhere μ.T (modelAtomVal μ) fenv (brachaFormula_validity v) ∧
    Formula.ValidEverywhere μ.T (modelAtomVal μ) fenv (brachaFormula_integrity v) ∧
    Formula.ValidEverywhere μ.T (modelAtomVal μ) fenv (brachaFormula_totality v) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact (validIn_formulaToModalPred_iff_validEverywhere μ fenv (brachaFormula_deliverBack v)
      ⟨trivial, trivial⟩).mp <|
      (validIn_formulaToModalPred_imp μ (φ := .atom (.dlvr, v)) trivial).mpr <|
      validIn_substVal_of_forallVal (hBB axBrDeliverBack (Or.inl (Or.inl (Or.inl rfl)))) v
  · exact (validIn_formulaToModalPred_iff_validEverywhere μ fenv (brachaFormula_readyBack v)
      ⟨trivial, trivial⟩).mp <|
      (validIn_formulaToModalPred_imp μ (φ := .atom (.ready, v)) trivial).mpr <|
      validIn_substVal_of_forallVal (hBB axBrReadyBack (Or.inl (Or.inl (Or.inr (Or.inl rfl))))) v
  · exact (validIn_formulaToModalPred_iff_validEverywhere μ fenv (brachaFormula_echoBack v)
      ⟨trivial, trivial⟩).mp <|
      (validIn_formulaToModalPred_imp μ (φ := .atom (.echo, v)) trivial).mpr <|
      validIn_substVal_of_forallVal (hBB axBrEchoBack (Or.inl (Or.inl (Or.inr (Or.inr rfl))))) v
  · exact (validIn_formulaToModalPred_iff_validEverywhere μ fenv (brachaFormula_deliverFwd v)
      ⟨trivial, trivial⟩).mp <|
      (validIn_formulaToModalPred_imp μ (φ := .existsQuorum (.atom (.ready, v))) trivial).mpr <|
      validIn_substVal_of_forallVal (hBB axBrDeliverFwd (Or.inl (Or.inr (Or.inl rfl)))) v
  · exact (validIn_formulaToModalPred_iff_validEverywhere μ fenv (brachaFormula_readyFwd v)
      ⟨trivial, trivial⟩).mp <|
      (validIn_formulaToModalPred_imp μ (φ := .existsQuorum (.atom (.echo, v))) trivial).mpr <|
      validIn_substVal_of_forallVal (hBB axBrReadyFwd (Or.inl (Or.inr (Or.inr (Or.inl rfl))))) v
  · exact (validIn_formulaToModalPred_iff_validEverywhere μ fenv (brachaFormula_readyAmp v)
      ⟨trivial, trivial⟩).mp <|
      (validIn_formulaToModalPred_imp μ (φ := .contraQuorum (.atom (.ready, v))) trivial).mpr <|
      validIn_substVal_of_forallVal (hBB axBrReadyAmp (Or.inl (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))) v
  · exact (validIn_formulaToModalPred_iff_validEverywhere μ fenv (brachaFormula_validity v)
      ⟨trivial, trivial⟩).mp <|
      (validIn_formulaToModalPred_imp μ (φ := .diaSome (.atom (.bcst, v))) trivial).mpr <|
      thyBB_validity hBB v
  · exact (validIn_formulaToModalPred_iff_validEverywhere μ fenv (brachaFormula_integrity v)
      ⟨trivial, trivial⟩).mp <|
      (validIn_formulaToModalPred_imp μ (φ := .atom (.dlvr, v)) trivial).mpr <|
      thyBB_integrity h3 hBB v
  · exact (validIn_formulaToModalPred_iff_validEverywhere μ fenv (brachaFormula_totality v)
      ⟨trivial, trivial⟩).mp <|
      (validIn_formulaToModalPred_imp μ (φ := .diaSome (.atom (.dlvr, v))) trivial).mpr <|
      thyBB_totality h3 hBB v

private theorem kAnd_T_T_le_TB (x y : ThreeVal) :
    ThreeVal.kAnd (ThreeVal.T x) (ThreeVal.T y) ≤ ThreeVal.TB y := by
  cases x <;> cases y <;> decide

omit [DecidableEq Value] in
/-- Exact one-round stabilization of `brachaFormula_readyAmpClosure`: because
`T(♢· _)` is a crisp global modality, on every `ModalModel` the least fixpoint
`μ X. (T(echo(v)) ∧ T(ready(v))) ∨ T(♢· X)` evaluates identically to its
fixpoint-free one-step unfolding
`(T(echo(v)) ∧ T(ready(v))) ∨ T(♢· (T(echo(v)) ∧ T(ready(v))))`. -/
theorem brachaFormula_readyAmpClosure_eq_oneStep {μ : ModalModel V BrachaPred Value}
    (v : Value) (fenv : Unit → V → ThreeVal) :
    Formula.eval μ.T (modelAtomVal μ) fenv (brachaFormula_readyAmpClosure v) =
      Formula.eval μ.T (modelAtomVal μ) fenv
        (.or (.and (.isTrue (.atom (.echo, v))) (.isTrue (.atom (.ready, v))))
          (.isTrue (.contraQuorum
            (.and (.isTrue (.atom (.echo, v))) (.isTrue (.atom (.ready, v))))))) := by
  let S : V → ThreeVal := fun p =>
    ThreeVal.kAnd (ThreeVal.T (μ.interp .echo p v)) (ThreeVal.T (μ.interp .ready p v))
  apply le_antisymm
  · apply Formula.eval_mu_induction
    intro p
    change ThreeVal.kOr (S p)
        (ThreeVal.T (D μ.T fun q => ThreeVal.kOr (S q) (ThreeVal.T (D μ.T S)))) ≤
      ThreeVal.kOr (S p) (ThreeVal.T (D μ.T S))
    cases hDS : D μ.T S with
    | t =>
      have hRHS : ThreeVal.kOr (S p) (ThreeVal.T ThreeVal.t) = .t := by cases S p <;> rfl
      rw [hRHS]
      exact ThreeVal.le_t _
    | f =>
      have hEq : (fun q => ThreeVal.kOr (S q) (ThreeVal.T ThreeVal.f)) = S := by
        funext q; cases S q <;> rfl
      rw [hEq, hDS]
    | b =>
      have hEq : (fun q => ThreeVal.kOr (S q) (ThreeVal.T ThreeVal.b)) = S := by
        funext q; cases S q <;> rfl
      rw [hEq, hDS]
  · let X := Formula.eval μ.T (modelAtomVal μ) fenv (brachaFormula_readyAmpClosure v)
    have hS_le_X : S ≤ X := by
      intro p
      have hunf := congrFun (Formula.eval_mu_unfold μ.T (modelAtomVal μ) fenv ()
        (.or (.and (.isTrue (.atom (.echo, v))) (.isTrue (.atom (.ready, v))))
          (.isTrue (.contraQuorum (.var ()))))) p
      change S p ≤ Formula.eval μ.T (modelAtomVal μ) fenv (brachaFormula_readyAmpClosure v) p
      unfold brachaFormula_readyAmpClosure
      rw [← hunf]
      change S p ≤ ThreeVal.kOr (S p) _
      rw [ThreeVal.kOr_eq_sup]
      exact le_sup_left
    intro p
    change ThreeVal.kOr (S p) (ThreeVal.T (D μ.T S)) ≤ X p
    rw [ThreeVal.kOr_eq_sup]
    refine sup_le (hS_le_X p) ?_
    have hunf := congrFun (Formula.eval_mu_unfold μ.T (modelAtomVal μ) fenv ()
      (.or (.and (.isTrue (.atom (.echo, v))) (.isTrue (.atom (.ready, v))))
        (.isTrue (.contraQuorum (.var ()))))) p
    change ThreeVal.T (D μ.T S) ≤
      Formula.eval μ.T (modelAtomVal μ) fenv (brachaFormula_readyAmpClosure v) p
    unfold brachaFormula_readyAmpClosure
    rw [← hunf]
    change ThreeVal.T (D μ.T S) ≤ ThreeVal.kOr (S p) (ThreeVal.T (D μ.T X))
    rw [ThreeVal.kOr_eq_sup]
    exact le_trans (ThreeVal.T_monotone (D_mono μ.T hS_le_X)) le_sup_right

/-- Soundness of `brachaFormula_readyAmpClosure` on `(BrReady!!)`: in every
model of `(BrReady!!)`, the crisp ready-amplification closure
`μ X. (T(echo(v)) ∧ T(ready(v))) ∨ T(♢· X)` is upper-bounded by `TB(ready(v))`,
proved via `brachaFormula_readyAmpClosure_eq_oneStep` (which itself applies
`Formula.eval_mu_induction` to the exact pre-fixpoint). -/
theorem brachaFormula_readyAmpClosure_le_TB_ready {μ : ModalModel V BrachaPred Value}
    (hReadyAmp : ValidIn μ (axBrReadyAmp (Value := Value)))
    (v : Value) (fenv : Unit → V → ThreeVal) :
    Formula.eval μ.T (modelAtomVal μ) fenv (brachaFormula_readyAmpClosure v) ≤
      Formula.eval μ.T (modelAtomVal μ) fenv (.isValid (.atom (.ready, v))) := by
  rw [brachaFormula_readyAmpClosure_eq_oneStep]
  intro p
  let S : V → ThreeVal := fun q =>
    ThreeVal.kAnd (ThreeVal.T (μ.interp .echo q v)) (ThreeVal.T (μ.interp .ready q v))
  change ThreeVal.kOr (S p) (ThreeVal.T (D μ.T S)) ≤ ThreeVal.TB (μ.interp .ready p v)
  rw [ThreeVal.kOr_eq_sup]
  refine sup_le (kAnd_T_T_le_TB _ _) ?_
  have hDle : D μ.T S ≤ D μ.T (fun q => μ.interp .ready q v) := by
    refine D_mono μ.T fun q => ?_
    change ThreeVal.kAnd (ThreeVal.T (μ.interp .echo q v)) (ThreeVal.T (μ.interp .ready q v)) ≤
      μ.interp .ready q v
    cases μ.interp .echo q v <;> cases μ.interp .ready q v <;> decide
  cases hDS : D μ.T S with
  | f => exact ThreeVal.f_le _
  | b => exact ThreeVal.f_le _
  | t =>
    rw [hDS] at hDle
    have hDr : D μ.T (fun q => μ.interp .ready q v) = .t := le_antisymm (ThreeVal.le_t _) hDle
    have hV : μ.interp .ready p v ≠ .f := (validAt_axBrReadyAmp_iff p).mp (hReadyAmp p) v hDr
    have hTB : ThreeVal.TB (μ.interp .ready p v) = .t := (ThreeVal.TB_eq_t_iff _).mpr hV
    rw [hTB]
    exact ThreeVal.le_t _

/-- Explicit 3-twined `Fin 4` model of full `ThyBB Bool` witnessing genuine
ready-amplification: Byzantine sender `0` causes honest nodes `1, 2` to echo
and ready `true` (forming a contraquorum `{1, 2}`), amplifying honest node `3`
(which never echoed `true`) to ready and deliver `true`, while no honest echo
quorum exists (`E(echo(true)) = b`, so `T(□· echo(true)) = f`). -/
def readyAmpWitnessModel : ModalModel (Fin 4) BrachaPred Bool where
  nonemptyV := ⟨0⟩
  nonemptyValue := ⟨true⟩
  T := thresholdSemitopology (Fin 4) 3 (by decide) (by decide)
  interp
    | .bcst, _, _ => .b
    | .echo, p, v =>
        if p = 0 then .b
        else if (p = 1 ∨ p = 2) ∧ v = true then .t
        else .f
    | .ready, p, v =>
        if p = 0 then .b
        else if v = true then .t
        else .f
    | .dlvr, p, v =>
        if p = 0 then .b
        else if v = true then .t
        else .f

/-- Strict-separation witness for `brachaFormula_readyAmpClosure`: on the
3-twined `Fin 4` model `readyAmpWitnessModel` (which satisfies full
`ValidTheory _ (ThyBB Bool)`), at node `3`:
- `brachaFormula_readyAmpClosure true` evaluates to `t` via the contraquorum
  amplification step from `{1, 2}`,
- the base seed `T(echo(true)) ∧ T(ready(true))` evaluates to `f` at node `3`,
- `T(□· echo(true))` also evaluates to `f` at node `3`.
Thus the `μ` fixpoint strictly exceeds both its base seed and `T(□· echo(v))`. -/
theorem brachaFormula_readyAmpClosure_strictly_exceeds_base (fenv : Unit → Fin 4 → ThreeVal) :
    readyAmpWitnessModel.T.Is3Twined ∧
    ValidTheory readyAmpWitnessModel (ThyBB Bool) ∧
    Formula.eval readyAmpWitnessModel.T (modelAtomVal readyAmpWitnessModel) fenv
      (brachaFormula_readyAmpClosure true) 3 = .t ∧
    Formula.eval readyAmpWitnessModel.T (modelAtomVal readyAmpWitnessModel) fenv
      (.and (.isTrue (.atom (.echo, true))) (.isTrue (.atom (.ready, true)))) 3 = .f ∧
    Formula.eval readyAmpWitnessModel.T (modelAtomVal readyAmpWitnessModel) fenv
      (.isTrue (.existsQuorum (.atom (.echo, true)))) 3 = .f := by
  let μ := readyAmpWitnessModel
  have h3 : μ.T.Is3Twined :=
    (thresholdSemitopology_is3Twined_iff (by decide) (by decide)).mpr (by decide)
  have hQ012 : μ.T.Quorum (({0, 1, 2} : Finset (Fin 4)) : Set (Fin 4)) :=
    (thresholdSemitopology_quorum_finset_iff (by decide) (by decide) {0, 1, 2}).mpr (by decide)
  have hQ123 : μ.T.Quorum (({1, 2, 3} : Finset (Fin 4)) : Set (Fin 4)) :=
    (thresholdSemitopology_quorum_finset_iff (by decide) (by decide) {1, 2, 3}).mpr (by decide)
  have hCard3 : ∀ Q : Set (Fin 4), μ.T.Quorum Q → 3 ≤ (Set.toFinite Q).toFinset.card := by
    intro Q hQ
    have hEq : ((Set.toFinite Q).toFinset : Set (Fin 4)) = Q := by ext x; simp
    have hQ' : μ.T.Quorum ((Set.toFinite Q).toFinset : Set (Fin 4)) := by rwa [hEq]
    exact (thresholdSemitopology_quorum_finset_iff (by decide) (by decide)
      (Set.toFinite Q).toFinset).mp hQ'
  have hEchoTrueValid : ThreeVal.Valid (E μ.T fun q => μ.interp .echo q true) := by
    refine (E_ne_f_iff μ.T _).mpr ⟨_, hQ012, fun q hq => ?_⟩
    have : q = 0 ∨ q = 1 ∨ q = 2 := by simpa using hq
    rcases this with rfl | rfl | rfl <;> decide
  have hEchoNotT : ∀ v : Bool, E μ.T (fun q => μ.interp .echo q v) ≠ .t := by
    intro v hE
    rcases (E_eq_t_iff μ.T _).mp hE with ⟨Q, hQ, hall⟩
    have hCard := hCard3 Q hQ
    have hSub : (Set.toFinite Q).toFinset ⊆ ({1, 2} : Finset (Fin 4)) := by
      intro x hx
      have hxt := hall x ((Set.Finite.mem_toFinset _).mp hx)
      fin_cases x
      · simp [μ, readyAmpWitnessModel] at hxt
      · decide
      · decide
      · simp [μ, readyAmpWitnessModel] at hxt
    have hLe := Finset.card_le_card hSub
    have h2 : ({1, 2} : Finset (Fin 4)).card = 2 := by decide
    omega
  have hReadyTrueE : E μ.T (fun q => μ.interp .ready q true) = .t := by
    refine (E_eq_t_iff μ.T _).mpr ⟨_, hQ123, fun q hq => ?_⟩
    have : q = 1 ∨ q = 2 ∨ q = 3 := by simpa using hq
    rcases this with rfl | rfl | rfl <;> decide
  have hReadyFalseE : E μ.T (fun q => μ.interp .ready q false) ≠ .t := by
    intro hE
    rcases (E_eq_t_iff μ.T _).mp hE with ⟨Q, hQ, hall⟩
    have hCard := hCard3 Q hQ
    have hSub : (Set.toFinite Q).toFinset ⊆ ({0} : Finset (Fin 4)) := by
      intro x hx
      have hxt := hall x ((Set.Finite.mem_toFinset _).mp hx)
      fin_cases x <;> simp [μ, readyAmpWitnessModel] at hxt ⊢
    have hLe := Finset.card_le_card hSub
    have h1 : ({0} : Finset (Fin 4)).card = 1 := by decide
    omega
  have hReadyFalseD : D μ.T (fun q => μ.interp .ready q false) ≠ .t := by
    intro hD
    rcases (D_eq_t_iff μ.T _).mp hD _ hQ123 with ⟨q, hq, hqt⟩
    have : q = 1 ∨ q = 2 ∨ q = 3 := by simpa using hq
    rcases this with rfl | rfl | rfl <;> simp [μ, readyAmpWitnessModel] at hqt
  have hBcstNotT : ∀ v : Bool, some (fun q => μ.interp .bcst q v) ≠ .t := by
    intro v hS
    rcases (some_eq_t_iff _).mp hS with ⟨_, hq⟩
    cases hq
  have hBB : ValidTheory μ (ThyBB Bool) := by
    intro φ hφ
    rcases hφ with (hBack | hFwd) | hStruct
    · rcases hBack with rfl | rfl | rfl
      · intro p; rw [validAt_axBrDeliverBack_iff]; intro v hT
        cases v with
        | false => fin_cases p <;> simp [μ, readyAmpWitnessModel] at hT
        | true => rw [hReadyTrueE]; exact ThreeVal.valid_t
      · intro p; rw [validAt_axBrReadyBack_iff]; intro v hT
        cases v with
        | false => fin_cases p <;> simp [μ, readyAmpWitnessModel] at hT
        | true => exact hEchoTrueValid
      · intro p; rw [validAt_axBrEchoBack_iff]; intro v _
        exact (some_ne_f_iff _).mpr ⟨0, by change ThreeVal.b ≠ ThreeVal.f; decide⟩
    · rcases hFwd with rfl | rfl | rfl | rfl
      · intro p; rw [validAt_axBrDeliverFwd_iff]; intro v hE
        cases v with
        | false => exact (hReadyFalseE hE).elim
        | true => fin_cases p <;> decide
      · intro p; rw [validAt_axBrReadyFwd_iff]; intro v hE
        exact (hEchoNotT v hE).elim
      · intro p; rw [validAt_axBrReadyAmp_iff]; intro v hD
        cases v with
        | false => exact (hReadyFalseD hD).elim
        | true => fin_cases p <;> decide
      · intro p; rw [validAt_axBrEchoFwd_iff]; intro v hS
        exact (hBcstNotT v hS).elim
    · rcases hStruct with rfl | hReach
      · intro p; rw [validAt_axBrBroadcast1_iff]
        refine ⟨⟨true, (some_ne_f_iff _).mpr ⟨0, by decide⟩⟩,
          fun v _ hv _ => (hBcstNotT v hv).elim⟩
      · rcases hReach with rfl | rfl | rfl | rfl | rfl
        · intro p; rw [validAt_axBrEcho01_iff]; intro v w hv hw
          fin_cases p <;> cases v <;> cases w <;> simp [μ, readyAmpWitnessModel] at hv hw ⊢
        · intro p; unfold ValidAt axBrCorrect denoteClosed
          simp only [denote, ← ThreeVal.kAnd_eq_inf, ThreeVal.valid_kAnd_iff]
          constructor
          · refine (E_ne_f_iff μ.T _).mpr ⟨_, hQ123, fun q hq => ?_⟩
            change ValidAt μ q (ModalPred.tfPred .ready)
            rw [validAt_tfPred_iff]; intro v
            have : q = 1 ∨ q = 2 ∨ q = 3 := by simpa using hq
            rcases this with rfl | rfl | rfl <;> cases v <;> decide
          · refine (E_ne_f_iff μ.T _).mpr ⟨_, hQ123, fun q hq => ?_⟩
            change ValidAt μ q (ModalPred.tfPred .echo)
            rw [validAt_tfPred_iff]; intro v
            have : q = 1 ∨ q = 2 ∨ q = 3 := by simpa using hq
            rcases this with rfl | rfl | rfl <;> cases v <;> decide
        · intro p; unfold ValidAt axBrCorrectEcho
          rw [denoteClosed_or, ThreeVal.valid_kOr_iff]
          fin_cases p
          · right; change ValidAt μ 0 (ModalPred.bPred .echo)
            rw [validAt_bPred_iff]; intro v; cases v <;> decide
          · left; change ValidAt μ 1 (ModalPred.tfPred .echo)
            rw [validAt_tfPred_iff]; intro v; cases v <;> decide
          · left; change ValidAt μ 2 (ModalPred.tfPred .echo)
            rw [validAt_tfPred_iff]; intro v; cases v <;> decide
          · left; change ValidAt μ 3 (ModalPred.tfPred .echo)
            rw [validAt_tfPred_iff]; intro v; cases v <;> decide
        · intro p; unfold ValidAt axBrCorrectReady
          rw [denoteClosed_or, ThreeVal.valid_kOr_iff]
          fin_cases p
          · right; change ValidAt μ 0 (ModalPred.bPred .ready)
            rw [validAt_bPred_iff]; intro v; cases v <;> decide
          · left; change ValidAt μ 1 (ModalPred.tfPred .ready)
            rw [validAt_tfPred_iff]; intro v; cases v <;> decide
          · left; change ValidAt μ 2 (ModalPred.tfPred .ready)
            rw [validAt_tfPred_iff]; intro v; cases v <;> decide
          · left; change ValidAt μ 3 (ModalPred.tfPred .ready)
            rw [validAt_tfPred_iff]; intro v; cases v <;> decide
        · intro p; unfold ValidAt axBrCorrectBcst
          rw [denoteClosed_or, ThreeVal.valid_kOr_iff]; right
          change ThreeVal.Valid (all (denoteClosed μ (ModalPred.bPred .bcst)))
          refine (all_ne_f_iff _).mpr fun q => ?_
          change ValidAt μ q (ModalPred.bPred .bcst)
          rw [validAt_bPred_iff]; intro v; rfl
  -- Evaluate `brachaFormula_readyAmpClosure true` at node `3` via one-round stabilization:
  -- Nodes `1` and `2` form a contraquorum of the seed `T(echo(true)) ∧ T(ready(true))`,
  -- lifting node `3` to `.t`.
  have hD : D μ.T (fun q =>
      ThreeVal.kAnd (ThreeVal.T (μ.interp .echo q true))
        (ThreeVal.T (μ.interp .ready q true))) = .t := by
    refine (D_eq_t_iff μ.T _).mpr fun Q hQ => ?_
    have hCard := hCard3 Q hQ
    have h12 : (1 : Fin 4) ∈ Q ∨ (2 : Fin 4) ∈ Q := by
      by_contra h
      push Not at h
      have hSub : (Set.toFinite Q).toFinset ⊆ ({0, 3} : Finset (Fin 4)) := by
        intro x hx
        have hxQ : x ∈ Q := (Set.Finite.mem_toFinset _).mp hx
        fin_cases x
        · decide
        · exact (h.1 hxQ).elim
        · exact (h.2 hxQ).elim
        · decide
      have hLe := Finset.card_le_card hSub
      have h2 : ({0, 3} : Finset (Fin 4)).card = 2 := by decide
      omega
    rcases h12 with h1 | h2
    · exact ⟨1, h1, by decide⟩
    · exact ⟨2, h2, by decide⟩
  have hX3 : Formula.eval μ.T (modelAtomVal μ) fenv (brachaFormula_readyAmpClosure true) 3 = .t := by
    rw [brachaFormula_readyAmpClosure_eq_oneStep]
    change ThreeVal.kOr _ (ThreeVal.T (D μ.T fun q =>
      ThreeVal.kAnd (ThreeVal.T (μ.interp .echo q true))
        (ThreeVal.T (μ.interp .ready q true)))) = .t
    rw [hD]
    apply le_antisymm (ThreeVal.le_t _)
    rw [ThreeVal.kOr_eq_sup]
    exact le_sup_right
  have hTEcho3 : Formula.eval μ.T (modelAtomVal μ) fenv
      (.isTrue (.existsQuorum (.atom (.echo, true)))) 3 = .f := by
    change ThreeVal.T (E μ.T fun q => μ.interp .echo q true) = .f
    cases hE : E μ.T (fun q => μ.interp .echo q true) with
    | f => rfl
    | b => rfl
    | t => exact (hEchoNotT true hE).elim
  exact ⟨h3, hBB, hX3, rfl, hTEcho3⟩

/-- Spatial-variation witness for `brachaFormula_readyAmpClosure`: when only a
single honest node `1` (too small to form a 3-of-4 contraquorum) has
`echo(true) = ready(true) = t`, the one-round closure evaluates to `t` at node
`1` and `f` at node `3`. -/
theorem brachaFormula_readyAmpClosure_spatially_varying (fenv : Unit → Fin 4 → ThreeVal) :
    let μ : ModalModel (Fin 4) BrachaPred Bool :=
      { nonemptyV := ⟨0⟩
        nonemptyValue := ⟨true⟩
        T := thresholdSemitopology (Fin 4) 3 (by decide) (by decide)
        interp
          | .bcst, _, _ => .b
          | .echo, p, v => if p = 1 ∧ v = true then .t else .f
          | .ready, p, v => if p = 1 ∧ v = true then .t else .f
          | .dlvr, _, _ => .f }
    Formula.eval μ.T (modelAtomVal μ) fenv (brachaFormula_readyAmpClosure true) 1 = .t ∧
    Formula.eval μ.T (modelAtomVal μ) fenv (brachaFormula_readyAmpClosure true) 3 = .f := by
  intro μ
  have hQ023 : μ.T.Quorum (({0, 2, 3} : Finset (Fin 4)) : Set (Fin 4)) :=
    (thresholdSemitopology_quorum_finset_iff (by decide) (by decide) {0, 2, 3}).mpr (by decide)
  have hDneT : D μ.T (fun q =>
      ThreeVal.kAnd (ThreeVal.T (μ.interp .echo q true))
        (ThreeVal.T (μ.interp .ready q true))) ≠ .t := by
    intro hD
    rcases (D_eq_t_iff μ.T _).mp hD _ hQ023 with ⟨q, hq, hqt⟩
    have : q = 0 ∨ q = 2 ∨ q = 3 := by simpa using hq
    rcases this with rfl | rfl | rfl <;> simp [μ, ThreeVal.T, ThreeVal.kAnd] at hqt
  have hTD : ThreeVal.T (D μ.T fun q =>
      ThreeVal.kAnd (ThreeVal.T (μ.interp .echo q true))
        (ThreeVal.T (μ.interp .ready q true))) = .f := by
    cases hD : D μ.T (fun q =>
        ThreeVal.kAnd (ThreeVal.T (μ.interp .echo q true))
          (ThreeVal.T (μ.interp .ready q true))) with
    | f => rfl
    | b => rfl
    | t => exact (hDneT hD).elim
  constructor
  · rw [brachaFormula_readyAmpClosure_eq_oneStep]
    change ThreeVal.kOr
      (ThreeVal.kAnd (ThreeVal.T (μ.interp .echo 1 true)) (ThreeVal.T (μ.interp .ready 1 true)))
      (ThreeVal.T (D μ.T fun q =>
        ThreeVal.kAnd (ThreeVal.T (μ.interp .echo q true))
          (ThreeVal.T (μ.interp .ready q true)))) = .t
    rw [hTD]
    decide
  · rw [brachaFormula_readyAmpClosure_eq_oneStep]
    change ThreeVal.kOr
      (ThreeVal.kAnd (ThreeVal.T (μ.interp .echo 3 true)) (ThreeVal.T (μ.interp .ready 3 true)))
      (ThreeVal.T (D μ.T fun q =>
        ThreeVal.kAnd (ThreeVal.T (μ.interp .echo q true))
          (ThreeVal.T (μ.interp .ready q true)))) = .f
    rw [hTD]
    decide

/-- Strong-implication (`⇀`) formulation of Validity for crisp/honest delivery
via `Semitopology3Valued.Formula.strongImp` and `Formula.isCrisp`, routed
through `validIn_formulaToModalPred_iff_validEverywhere`:
`(3 bcst(v) ∧ TF(dlvr(v))) ⇀ dlvr(v)` holds everywhere in every model of `ThyBB`. -/
theorem thyBB_formula_honest_validity_strongImp {μ : ModalModel V BrachaPred Value}
    (hBB : ValidTheory μ (ThyBB Value)) (v : Value) (fenv : Empty → V → ThreeVal) :
    Formula.ValidEverywhere μ.T (modelAtomVal μ) fenv
      (Formula.strongImp
        (.and (.diaSome (.atom (.bcst, v))) (Formula.isCrisp (.atom (.dlvr, v))))
        (.atom (.dlvr, v))) := by
  let ant : Formula (BrachaPred × Value) Empty :=
    .and (.diaSome (.atom (.bcst, v))) (Formula.isCrisp (.atom (.dlvr, v)))
  have hEmbAnt : EmbeddableInModalPred ant := ⟨trivial, ⟨trivial, trivial⟩⟩
  refine (validIn_formulaToModalPred_iff_validEverywhere μ fenv
    (Formula.strongImp ant (.atom (.dlvr, v))) ⟨embeddable_dual hEmbAnt, trivial⟩).mp ?_
  rw [validIn_formulaToModalPred_strongImp μ hEmbAnt]
  intro p
  rw [validAt_strongImp_iff]
  intro hAnt
  have hAnt' : denoteClosed μ (.and (ModalPred.diaSome (.pred .bcst (.val v)))
      (formulaToModalPred (Formula.isCrisp (.atom (.dlvr, v))))) p = .t := hAnt
  unfold denoteClosed at hAnt'
  simp only [denote, ← ThreeVal.kAnd_eq_inf, ThreeVal.kAnd_eq_t_iff] at hAnt'
  rw [denote_formulaToModalPred_isCrisp μ _ (φ := .atom (.dlvr, v)) trivial p] at hAnt'
  have hVal := (validAt_imp_iff μ p _ _).mp (thyBB_validity hBB v p)
  rw [denoteClosed_diaSome] at hVal
  have hBcstT : some (fun q => μ.interp .bcst q v) = .t := by
    have := hAnt'.1
    rwa [denote_diaSome] at this
  have hpValid : ThreeVal.Valid (μ.interp .dlvr p v) := (all_ne_f_iff _).mp (hVal hBcstT) p
  have hTF : ThreeVal.TF (μ.interp .dlvr p v) = .t := hAnt'.2
  have hpCorrect : ThreeVal.Correct (μ.interp .dlvr p v) :=
    (ThreeVal.valid_TF_iff _).mp (by rw [hTF]; exact ThreeVal.valid_t)
  exact (ThreeVal.correct_and_valid_iff_eq_t _).mp ⟨hpCorrect, hpValid⟩

end ThyBBProofs

/-! ## Section 4: Operational Bracha Trace Model with Designated Sender and `ThyBB` Bridge -/

/-- Asynchronous message-history state for Bracha reliable broadcast with a
per-recipient `bcst` channel (`2512.21137v2`, Fig. 9):
- `bcst` stores per-recipient delivery triples `(from, to, v)` so that a
  Byzantine sender can selectively send `v` to a strict subset of honest
  participants while omitting others.
- `echo`, `ready`, and `deliver` store `(participant, value)` pairs; in
  particular `echo` and `ready` are modeled as shared message pools (which is
  sound for `ThyBB` in quiescent states, though it does not realize `ThyBB`
  models arising from per-recipient Byzantine `echo` omission). -/
structure SenderBrachaState (V : Type u) (Value : Type w) where
  bcst : Set (V × V × Value)
  echo : Set (V × Value)
  ready : Set (V × Value)
  deliver : Set (V × Value)

section OperationalTrace

variable {V : Type u} {Value : Type w}

/-- Crisp indicator of received `echo(v)` messages in state `s`. -/
noncomputable def senderEchoVal (s : SenderBrachaState V Value) (v : Value) : V → ThreeVal :=
  fun p => ThreeVal.ofProp ((p, v) ∈ s.echo)

/-- Crisp indicator of received `ready(v)` messages in state `s`. -/
noncomputable def senderReadyVal (s : SenderBrachaState V Value) (v : Value) : V → ThreeVal :=
  fun p => ThreeVal.ofProp ((p, v) ∈ s.ready)

theorem E_senderEchoVal_eq_t_iff (T : ArbitrarySemitopology V)
    (s : SenderBrachaState V Value) (v : Value) :
    E T (senderEchoVal s v) = .t ↔ ∃ Q, T.Quorum Q ∧ ∀ p ∈ Q, (p, v) ∈ s.echo := by
  simp [E_eq_t_iff, senderEchoVal]

theorem E_senderReadyVal_eq_t_iff (T : ArbitrarySemitopology V)
    (s : SenderBrachaState V Value) (v : Value) :
    E T (senderReadyVal s v) = .t ↔ ∃ Q, T.Quorum Q ∧ ∀ p ∈ Q, (p, v) ∈ s.ready := by
  simp [E_eq_t_iff, senderReadyVal]

theorem D_senderReadyVal_eq_t_iff_contraquorum (T : ArbitrarySemitopology V)
    (s : SenderBrachaState V Value) (v : Value) :
    D T (senderReadyVal s v) = .t ↔ T.IsContraquorum { p | (p, v) ∈ s.ready } := by
  have hset : { p | senderReadyVal s v p = .t } = { p | (p, v) ∈ s.ready } := by
    ext p; simp [senderReadyVal]
  rw [D_eq_t_iff_contraquorum, hset]

theorem E_senderEchoVal_mono {T : ArbitrarySemitopology V}
    {s₁ s₂ : SenderBrachaState V Value} {v : Value}
    (hsub : s₁.echo ⊆ s₂.echo) (hE : E T (senderEchoVal s₁ v) = .t) :
    E T (senderEchoVal s₂ v) = .t := by
  rw [E_senderEchoVal_eq_t_iff] at hE ⊢
  rcases hE with ⟨Q, hQ, hall⟩
  exact ⟨Q, hQ, fun p hp => hsub (hall p hp)⟩

theorem E_senderReadyVal_mono {T : ArbitrarySemitopology V}
    {s₁ s₂ : SenderBrachaState V Value} {v : Value}
    (hsub : s₁.ready ⊆ s₂.ready) (hE : E T (senderReadyVal s₁ v) = .t) :
    E T (senderReadyVal s₂ v) = .t := by
  rw [E_senderReadyVal_eq_t_iff] at hE ⊢
  rcases hE with ⟨Q, hQ, hall⟩
  exact ⟨Q, hQ, fun p hp => hsub (hall p hp)⟩

/-- Asynchronous causal execution traces of Bracha reliable broadcast with a
designated `sender` and initial value `initVal`, parameterized by the
ready-amplification predicate `ampPred` (`2512.21137v2`, Fig. 9).
- An honest `sender` broadcasts `initVal` uniformly to every recipient `p : V`;
  honest non-senders never broadcast.
- A Byzantine node `p ∈ faulty` may insert arbitrary per-recipient broadcast
  triples `(p, to, v)` (modeling selective omission as well as equivocation),
  as well as arbitrary `echo`, `ready`, and `deliver` messages.
- An honest node `p ∉ faulty` echoes `v` only after receiving `(sender, p, v) ∈ s.bcst`
  (unforgeable sender identity and per-recipient delivery) and echoes at most
  one value.
- Faithfulness to `2512.21137v2` Fig. 9 on `honest_deliver`: no local once-only
  delivery guard is imposed, matching Gabbay's Fig. 9 where `(BrNoDup)` is
  derived from 3-twining (`reachable_noDup` / `thyBB_noDup`), while storing
  `deliver : Set (V × Value)` prevents same-value repetition. -/
inductive SenderBrachaReachableWithAmp
    (T : ArbitrarySemitopology V) (sender : V) (initVal : Value)
    (ampPred : Set V → Prop) (faulty : Set V) :
    SenderBrachaState V Value → Prop where
  | init :
      SenderBrachaReachableWithAmp T sender initVal ampPred faulty ⟨∅, ∅, ∅, ∅⟩
  | honest_bcst {s : SenderBrachaState V Value} :
      SenderBrachaReachableWithAmp T sender initVal ampPred faulty s →
      sender ∉ faulty →
      SenderBrachaReachableWithAmp T sender initVal ampPred faulty
        { s with bcst := s.bcst ∪ Set.range (fun p : V => (sender, p, initVal)) }
  | byzantine_bcst {s : SenderBrachaState V Value} {p dst : V} {v : Value} :
      SenderBrachaReachableWithAmp T sender initVal ampPred faulty s →
      p ∈ faulty →
      SenderBrachaReachableWithAmp T sender initVal ampPred faulty
        { s with bcst := insert (p, dst, v) s.bcst }
  | byzantine_echo {s : SenderBrachaState V Value} {p : V} {v : Value} :
      SenderBrachaReachableWithAmp T sender initVal ampPred faulty s →
      p ∈ faulty →
      SenderBrachaReachableWithAmp T sender initVal ampPred faulty
        { s with echo := insert (p, v) s.echo }
  | byzantine_ready {s : SenderBrachaState V Value} {p : V} {v : Value} :
      SenderBrachaReachableWithAmp T sender initVal ampPred faulty s →
      p ∈ faulty →
      SenderBrachaReachableWithAmp T sender initVal ampPred faulty
        { s with ready := insert (p, v) s.ready }
  | byzantine_deliver {s : SenderBrachaState V Value} {p : V} {v : Value} :
      SenderBrachaReachableWithAmp T sender initVal ampPred faulty s →
      p ∈ faulty →
      SenderBrachaReachableWithAmp T sender initVal ampPred faulty
        { s with deliver := insert (p, v) s.deliver }
  | honest_echo {s : SenderBrachaState V Value} {p : V} {v : Value} :
      SenderBrachaReachableWithAmp T sender initVal ampPred faulty s →
      p ∉ faulty →
      (sender, p, v) ∈ s.bcst →
      (∀ w, (p, w) ∈ s.echo → w = v) →
      SenderBrachaReachableWithAmp T sender initVal ampPred faulty
        { s with echo := insert (p, v) s.echo }
  | honest_ready_of_echo {s : SenderBrachaState V Value} {p : V} {v : Value} :
      SenderBrachaReachableWithAmp T sender initVal ampPred faulty s →
      p ∉ faulty →
      (∀ w, (p, w) ∈ s.ready → w = v) →
      E T (senderEchoVal s v) = .t →
      SenderBrachaReachableWithAmp T sender initVal ampPred faulty
        { s with ready := insert (p, v) s.ready }
  | honest_ready_of_amp {s : SenderBrachaState V Value} {p : V} {v : Value} :
      SenderBrachaReachableWithAmp T sender initVal ampPred faulty s →
      p ∉ faulty →
      (∀ w, (p, w) ∈ s.ready → w = v) →
      ampPred { q | (q, v) ∈ s.ready } →
      SenderBrachaReachableWithAmp T sender initVal ampPred faulty
        { s with ready := insert (p, v) s.ready }
  | honest_deliver {s : SenderBrachaState V Value} {p : V} {v : Value} :
      SenderBrachaReachableWithAmp T sender initVal ampPred faulty s →
      p ∉ faulty →
      E T (senderReadyVal s v) = .t →
      SenderBrachaReachableWithAmp T sender initVal ampPred faulty
        { s with deliver := insert (p, v) s.deliver }

/-- Standard Bracha reliable broadcast trace with designated sender: ready
amplification triggers on a contraquorum (`T.IsContraquorum`). -/
abbrev SenderBrachaTrace (T : ArbitrarySemitopology V) (sender : V) (initVal : Value)
    (faulty : Set V) : SenderBrachaState V Value → Prop :=
  SenderBrachaReachableWithAmp T sender initVal T.IsContraquorum faulty

/-- Quiescence predicate: no honest step (`honest_bcst`, `honest_echo`,
`honest_ready_of_echo`, `honest_ready_of_amp`, `honest_deliver`) can add a
new message to `s`. -/
def NoHonestStepEnabled (T : ArbitrarySemitopology V) (sender : V) (initVal : Value)
    (faulty : Set V) (s : SenderBrachaState V Value) : Prop :=
  (sender ∉ faulty → ∀ p : V, (sender, p, initVal) ∈ s.bcst) ∧
  (∀ p v, p ∉ faulty → (sender, p, v) ∈ s.bcst →
    (∀ w, (p, w) ∈ s.echo → w = v) → (p, v) ∈ s.echo) ∧
  (∀ p v, p ∉ faulty → (∀ w, (p, w) ∈ s.ready → w = v) →
    E T (senderEchoVal s v) = .t → (p, v) ∈ s.ready) ∧
  (∀ p v, p ∉ faulty → (∀ w, (p, w) ∈ s.ready → w = v) →
    T.IsContraquorum { q | (q, v) ∈ s.ready } → (p, v) ∈ s.ready) ∧
  (∀ p v, p ∉ faulty → E T (senderReadyVal s v) = .t → (p, v) ∈ s.deliver)

/-! ### Operational Trace Invariants -/

/-- An honest sender broadcasts uniformly to all recipients and only its unique
`initVal`. -/
theorem sender_bracha_honest_sender_bcst_uniform
    {T : ArbitrarySemitopology V} {sender : V} {initVal : Value}
    {ampPred : Set V → Prop} {faulty : Set V} {s : SenderBrachaState V Value}
    (htr : SenderBrachaReachableWithAmp T sender initVal ampPred faulty s)
    (hHonestSender : sender ∉ faulty) :
    ∀ q v, (sender, q, v) ∈ s.bcst → v = initVal ∧ ∀ r : V, (sender, r, v) ∈ s.bcst := by
  induction htr with
  | init => intro _ _ h; cases h
  | honest_bcst _ _ ih =>
    intro q v hv
    rcases Set.mem_union _ _ _ |>.mp hv with hPrev | hRange
    · rcases ih q v hPrev with ⟨rfl, hAll⟩
      exact ⟨rfl, fun r => Set.mem_union_left _ (hAll r)⟩
    · rcases hRange with ⟨r₀, hEq⟩
      rcases Prod.mk.inj hEq with ⟨_, hEq2⟩
      rcases Prod.mk.inj hEq2 with ⟨_, rfl⟩
      exact ⟨rfl, fun r => Set.mem_union_right _ ⟨r, rfl⟩⟩
  | byzantine_bcst _ hpf ih =>
    intro q v hv
    rcases Set.mem_insert_iff.mp hv with hEq | hPrev
    · exact (hHonestSender ((Prod.mk.inj hEq).1 ▸ hpf)).elim
    · rcases ih q v hPrev with ⟨rfl, hAll⟩
      exact ⟨rfl, fun r => Set.mem_insert_of_mem _ (hAll r)⟩
  | byzantine_echo _ _ ih => exact ih
  | byzantine_ready _ _ ih => exact ih
  | byzantine_deliver _ _ ih => exact ih
  | honest_echo _ _ _ _ ih => exact ih
  | honest_ready_of_echo _ _ _ _ ih => exact ih
  | honest_ready_of_amp _ _ _ _ ih => exact ih
  | honest_deliver _ _ _ ih => exact ih

/-- An honest sender can only ever have broadcast its unique `initVal`. -/
theorem sender_bracha_honest_sender_bcst_eq_initVal
    {T : ArbitrarySemitopology V} {sender : V} {initVal : Value}
    {ampPred : Set V → Prop} {faulty : Set V} {s : SenderBrachaState V Value}
    (htr : SenderBrachaReachableWithAmp T sender initVal ampPred faulty s)
    (hHonestSender : sender ∉ faulty) :
    ∀ q v, (sender, q, v) ∈ s.bcst → v = initVal := fun q v hv =>
  (sender_bracha_honest_sender_bcst_uniform htr hHonestSender q v hv).1

/-- Every honest `echo(v)` by `p` is causally preceded by `(sender, p, v) ∈ s.bcst`. -/
theorem sender_bracha_honest_echo_implies_sender_bcst
    {T : ArbitrarySemitopology V} {sender : V} {initVal : Value}
    {ampPred : Set V → Prop} {faulty : Set V} {s : SenderBrachaState V Value}
    (htr : SenderBrachaReachableWithAmp T sender initVal ampPred faulty s) :
    ∀ p, p ∉ faulty → ∀ v, (p, v) ∈ s.echo → (sender, p, v) ∈ s.bcst := by
  induction htr with
  | init => intro _ _ _ h; cases h
  | honest_bcst _ _ ih =>
    intro p hp v he; exact Set.mem_union_left _ (ih p hp v he)
  | byzantine_bcst _ _ ih =>
    intro p hp v he; exact Set.mem_insert_of_mem _ (ih p hp v he)
  | byzantine_echo _ hpf ih =>
    intro p hp v he
    rcases Set.mem_insert_iff.mp he with hEq | hPrev
    · exact (hp ((Prod.mk.inj hEq).1 ▸ hpf)).elim
    · exact ih p hp v hPrev
  | byzantine_ready _ _ ih => exact ih
  | byzantine_deliver _ _ ih => exact ih
  | honest_echo _ _ hbcst _ ih =>
    intro p hp v he
    rcases Set.mem_insert_iff.mp he with hEq | hPrev
    · rcases Prod.mk.inj hEq with ⟨rfl, rfl⟩
      exact hbcst
    · exact ih p hp v hPrev
  | honest_ready_of_echo _ _ _ _ ih => exact ih
  | honest_ready_of_amp _ _ _ _ ih => exact ih
  | honest_deliver _ _ _ ih => exact ih

/-- Honest participants never equivocate on `echo`. -/
theorem sender_bracha_honest_echo_no_equiv
    {T : ArbitrarySemitopology V} {sender : V} {initVal : Value}
    {ampPred : Set V → Prop} {faulty : Set V} {s : SenderBrachaState V Value}
    (htr : SenderBrachaReachableWithAmp T sender initVal ampPred faulty s) :
    ∀ p, p ∉ faulty → ∀ v₁ v₂, (p, v₁) ∈ s.echo → (p, v₂) ∈ s.echo → v₁ = v₂ := by
  induction htr with
  | init => intro _ _ _ _ h; cases h
  | honest_bcst _ _ ih => exact ih
  | byzantine_bcst _ _ ih => exact ih
  | byzantine_echo _ hpf ih =>
    intro p hp v₁ v₂ h₁ h₂
    rcases Set.mem_insert_iff.mp h₁ with hEq₁ | h₁'
    · exact (hp ((Prod.mk.inj hEq₁).1 ▸ hpf)).elim
    · rcases Set.mem_insert_iff.mp h₂ with hEq₂ | h₂'
      · exact (hp ((Prod.mk.inj hEq₂).1 ▸ hpf)).elim
      · exact ih p hp v₁ v₂ h₁' h₂'
  | byzantine_ready _ _ ih => exact ih
  | byzantine_deliver _ _ ih => exact ih
  | honest_echo _ _ _ huniq ih =>
    intro p hp v₁ v₂ h₁ h₂
    rcases Set.mem_insert_iff.mp h₁ with hEq₁ | h₁'
    · rcases Prod.mk.inj hEq₁ with ⟨rfl, rfl⟩
      rcases Set.mem_insert_iff.mp h₂ with hEq₂ | h₂'
      · exact (Prod.mk.inj hEq₂).2.symm
      · exact (huniq v₂ h₂').symm
    · rcases Set.mem_insert_iff.mp h₂ with hEq₂ | h₂'
      · rcases Prod.mk.inj hEq₂ with ⟨rfl, rfl⟩
        exact huniq v₁ h₁'
      · exact ih p hp v₁ v₂ h₁' h₂'
  | honest_ready_of_echo _ _ _ _ ih => exact ih
  | honest_ready_of_amp _ _ _ _ ih => exact ih
  | honest_deliver _ _ _ ih => exact ih

/-- Under `SafeIntersect`, any two echo quorums in a reachable trace must agree on the value. -/
theorem sender_bracha_echo_quorums_agree
    {T : ArbitrarySemitopology V} {sender : V} {initVal : Value}
    {ampPred : Set V → Prop} {Faults : Set (Set V)} {faulty : Set V}
    (hfaulty : faulty ∈ Faults) (hSafe : T.SafeIntersect Faults)
    {s : SenderBrachaState V Value}
    (htr : SenderBrachaReachableWithAmp T sender initVal ampPred faulty s)
    {v₁ v₂ : Value}
    (hE₁ : E T (senderEchoVal s v₁) = .t) (hE₂ : E T (senderEchoVal s v₂) = .t) :
    v₁ = v₂ := by
  rw [E_senderEchoVal_eq_t_iff] at hE₁ hE₂
  rcases hE₁ with ⟨Q₁, hQ₁, hall₁⟩
  rcases hE₂ with ⟨Q₂, hQ₂, hall₂⟩
  rcases hSafe Q₁ Q₂ hQ₁ hQ₂ faulty hfaulty with ⟨p, ⟨hp₁, hp₂⟩, hpHonest⟩
  exact sender_bracha_honest_echo_no_equiv htr p hpHonest v₁ v₂ (hall₁ p hp₁) (hall₂ p hp₂)

/-- Causal ready ancestry (induction on the asynchronous trace): whenever an
honest quorum exists outside `faulty`, every honest `ready(v)` is causally
preceded by an echo quorum for `v`. -/
theorem sender_bracha_ready_ancestry
    {T : ArbitrarySemitopology V} {sender : V} {initVal : Value} {faulty : Set V}
    (hHonestQ : ∃ Q, T.Quorum Q ∧ Disjoint Q faulty)
    {s : SenderBrachaState V Value}
    (htr : SenderBrachaTrace T sender initVal faulty s) :
    ∀ p, p ∉ faulty → ∀ v, (p, v) ∈ s.ready → E T (senderEchoVal s v) = .t := by
  induction htr with
  | init => intro _ _ _ h; cases h
  | honest_bcst _ _ ih => exact ih
  | byzantine_bcst _ _ ih => exact ih
  | byzantine_echo _ _ ih =>
    intro p hp v hr
    exact E_senderEchoVal_mono (Set.subset_insert _ _) (ih p hp v hr)
  | byzantine_ready _ hpf ih =>
    intro p hp v hr
    rcases Set.mem_insert_iff.mp hr with hEq | hPrev
    · exact (hp ((Prod.mk.inj hEq).1 ▸ hpf)).elim
    · exact ih p hp v hPrev
  | byzantine_deliver _ _ ih => exact ih
  | honest_echo _ _ _ _ ih =>
    intro p hp v hr
    exact E_senderEchoVal_mono (Set.subset_insert _ _) (ih p hp v hr)
  | honest_ready_of_echo _ _ _ hE ih =>
    intro p hp v hr
    rcases Set.mem_insert_iff.mp hr with hEq | hPrev
    · rcases Prod.mk.inj hEq with ⟨rfl, rfl⟩
      exact hE
    · exact ih p hp v hPrev
  | honest_ready_of_amp _ _ _ hContra ih =>
    intro p hp v hr
    rcases Set.mem_insert_iff.mp hr with hEq | hPrev
    · rcases Prod.mk.inj hEq with ⟨rfl, rfl⟩
      rcases T.contraquorum_has_honest hHonestQ hContra with ⟨q, hqReady, hqHonest⟩
      exact ih q hqHonest v hqReady
    · exact ih p hp v hPrev
  | honest_deliver _ _ _ ih => exact ih

/-- Every honest delivery in any reachable state is supported by a ready quorum. -/
theorem sender_bracha_deliver_implies_ready_quorum
    {T : ArbitrarySemitopology V} {sender : V} {initVal : Value}
    {ampPred : Set V → Prop} {faulty : Set V} {s : SenderBrachaState V Value}
    (htr : SenderBrachaReachableWithAmp T sender initVal ampPred faulty s) :
    ∀ p, p ∉ faulty → ∀ v, (p, v) ∈ s.deliver → E T (senderReadyVal s v) = .t := by
  induction htr with
  | init => intro _ _ _ h; cases h
  | honest_bcst _ _ ih => exact ih
  | byzantine_bcst _ _ ih => exact ih
  | byzantine_echo _ _ ih => exact ih
  | byzantine_ready _ _ ih =>
    intro p hp v hd
    exact E_senderReadyVal_mono (Set.subset_insert _ _) (ih p hp v hd)
  | byzantine_deliver _ hpf ih =>
    intro p hp v hd
    rcases Set.mem_insert_iff.mp hd with hEq | hPrev
    · exact (hp ((Prod.mk.inj hEq).1 ▸ hpf)).elim
    · exact ih p hp v hPrev
  | honest_echo _ _ _ _ ih => exact ih
  | honest_ready_of_echo _ _ _ _ ih =>
    intro p hp v hd
    exact E_senderReadyVal_mono (Set.subset_insert _ _) (ih p hp v hd)
  | honest_ready_of_amp _ _ _ _ ih =>
    intro p hp v hd
    exact E_senderReadyVal_mono (Set.subset_insert _ _) (ih p hp v hd)
  | honest_deliver _ _ hReadyQ ih =>
    intro p hp v hd
    rcases Set.mem_insert_iff.mp hd with hEq | hPrev
    · rcases Prod.mk.inj hEq with ⟨rfl, rfl⟩
      exact hReadyQ
    · exact ih p hp v hPrev

/-- Explicit refutation of senderless delivery: in any intertwined semitopology
with an honest quorum, if the sender has not broadcast any value to any recipient
(`∀ p v, (sender, p, v) ∉ s.bcst`, in particular when `s.bcst = ∅`), no honest
participant can echo, ready, or deliver any value. -/
theorem no_delivery_without_broadcast
    {T : ArbitrarySemitopology V} {sender : V} {initVal : Value} {faulty : Set V}
    (hInter : T.Intertwined)
    (hHonestQ : ∃ Q, T.Quorum Q ∧ Disjoint Q faulty)
    {s : SenderBrachaState V Value}
    (htr : SenderBrachaTrace T sender initVal faulty s)
    (hNoBcst : ∀ p v, (sender, p, v) ∉ s.bcst) :
    ∀ p, p ∉ faulty → ∀ v, (p, v) ∉ s.echo ∧ (p, v) ∉ s.ready ∧ (p, v) ∉ s.deliver := by
  have hNoHonestEcho : ∀ q, q ∉ faulty → ∀ v, (q, v) ∉ s.echo := fun q hq v he =>
    hNoBcst q v (sender_bracha_honest_echo_implies_sender_bcst htr q hq v he)
  have hNoEchoQuorum : ∀ v, E T (senderEchoVal s v) ≠ .t := by
    intro v hE
    rcases (E_senderEchoVal_eq_t_iff T s v).mp hE with ⟨Q, hQ, hall⟩
    rcases hHonestQ with ⟨Q_H, hQH, hDisj⟩
    rcases hInter Q Q_H hQ hQH with ⟨q, hqQ, hqQH⟩
    exact hNoHonestEcho q (Set.disjoint_left.mp hDisj hqQH) v (hall q hqQ)
  have hNoHonestReady : ∀ q, q ∉ faulty → ∀ v, (q, v) ∉ s.ready := fun q hq v hr =>
    hNoEchoQuorum v (sender_bracha_ready_ancestry hHonestQ htr q hq v hr)
  have hNoReadyQuorum : ∀ v, E T (senderReadyVal s v) ≠ .t := by
    intro v hE
    rcases (E_senderReadyVal_eq_t_iff T s v).mp hE with ⟨Q, hQ, hall⟩
    rcases hHonestQ with ⟨Q_H, hQH, hDisj⟩
    rcases hInter Q Q_H hQ hQH with ⟨q, hqQ, hqQH⟩
    exact hNoHonestReady q (Set.disjoint_left.mp hDisj hqQH) v (hall q hqQ)
  intro p hp v
  refine ⟨hNoHonestEcho p hp v, hNoHonestReady p hp v, fun hd => ?_⟩
  exact hNoReadyQuorum v (sender_bracha_deliver_implies_ready_quorum htr p hp v hd)

/-- Fault-free corollary on `Fin 4` directly contrasting with the senderless model:
when `faulty = ∅` and `s.bcst = ∅`, no node can deliver any value. -/
theorem no_delivery_without_broadcast_fin4 (sender : Fin 4) (initVal : Bool)
    {s : SenderBrachaState (Fin 4) Bool}
    (htr : SenderBrachaTrace (thresholdSemitopology (Fin 4) 3 (by decide) (by decide))
      sender initVal (∅ : Set (Fin 4)) s)
    (hEmpty : s.bcst = ∅) (p : Fin 4) (v : Bool) :
    (p, v) ∉ s.deliver := by
  let T := thresholdSemitopology (Fin 4) 3 (by decide) (by decide)
  have h3 : T.Is3Twined :=
    (thresholdSemitopology_is3Twined_iff (by decide) (by decide)).mpr (by decide)
  have hHonestQ : ∃ Q, T.Quorum Q ∧ Disjoint Q (∅ : Set (Fin 4)) :=
    ⟨Set.univ, ⟨Set.univ_nonempty, T.actionable_univ⟩, Set.disjoint_empty _⟩
  exact (no_delivery_without_broadcast h3.intertwined hHonestQ htr
    (fun q w hw => by rw [hEmpty] at hw; exact hw) p (fun h => h) v).2.2

/-! ### Bridge from Operational States to Gabbay's Three-Valued Models (`2512.21137v2` Remark 4.1.5) -/

/-- Three-valued model `toGabbayModel` induced by an operational state `s`,
designated `sender`, and Byzantine set `faulty`:
- Faulty participants take `ThreeVal.b` (Byzantine/ambivalent) on `echo`, `ready`, `dlvr`.
- Honest participants take `t` iff the message is present in `s`, else `f`.
- If `sender ∈ faulty`, `bcst` is `b` everywhere; if `sender ∉ faulty`, `bcst(v)`
  is `t` at `sender` iff `∀ q, (sender, q, v) ∈ s.bcst`, and `f` otherwise. -/
noncomputable def toGabbayModel [Nonempty V] [Nonempty Value]
    (T : ArbitrarySemitopology V) (sender : V) (faulty : Set V)
    (s : SenderBrachaState V Value) : ModalModel V BrachaPred Value where
  nonemptyV := inferInstance
  nonemptyValue := inferInstance
  T := T
  interp
    | .bcst, p, v =>
        by classical exact if sender ∈ faulty then .b else
          if p = sender ∧ ∀ q : V, (sender, q, v) ∈ s.bcst then .t else .f
    | .echo, p, v =>
        by classical exact if p ∈ faulty then .b else
          if (p, v) ∈ s.echo then .t else .f
    | .ready, p, v =>
        by classical exact if p ∈ faulty then .b else
          if (p, v) ∈ s.ready then .t else .f
    | .dlvr, p, v =>
        by classical exact if p ∈ faulty then .b else
          if (p, v) ∈ s.deliver then .t else .f

section ModelBridge

variable [Nonempty V] [Nonempty Value]

private theorem toGabbayModel_echo_eq_t_iff
    (T : ArbitrarySemitopology V) (sender : V) (faulty : Set V)
    (s : SenderBrachaState V Value) (p : V) (v : Value) :
    (toGabbayModel T sender faulty s).interp .echo p v = .t ↔
      p ∉ faulty ∧ (p, v) ∈ s.echo := by
  classical
  simp only [toGabbayModel]
  by_cases hpf : p ∈ faulty
  · simp [hpf]
  · by_cases hm : (p, v) ∈ s.echo <;> simp [hpf, hm]

private theorem toGabbayModel_ready_eq_t_iff
    (T : ArbitrarySemitopology V) (sender : V) (faulty : Set V)
    (s : SenderBrachaState V Value) (p : V) (v : Value) :
    (toGabbayModel T sender faulty s).interp .ready p v = .t ↔
      p ∉ faulty ∧ (p, v) ∈ s.ready := by
  classical
  simp only [toGabbayModel]
  by_cases hpf : p ∈ faulty
  · simp [hpf]
  · by_cases hm : (p, v) ∈ s.ready <;> simp [hpf, hm]

private theorem toGabbayModel_dlvr_eq_t_iff
    (T : ArbitrarySemitopology V) (sender : V) (faulty : Set V)
    (s : SenderBrachaState V Value) (p : V) (v : Value) :
    (toGabbayModel T sender faulty s).interp .dlvr p v = .t ↔
      p ∉ faulty ∧ (p, v) ∈ s.deliver := by
  classical
  simp only [toGabbayModel]
  by_cases hpf : p ∈ faulty
  · simp [hpf]
  · by_cases hm : (p, v) ∈ s.deliver <;> simp [hpf, hm]

private theorem toGabbayModel_bcst_eq_t_iff
    (T : ArbitrarySemitopology V) (sender : V) (faulty : Set V)
    (s : SenderBrachaState V Value) (p : V) (v : Value) :
    (toGabbayModel T sender faulty s).interp .bcst p v = .t ↔
      sender ∉ faulty ∧ p = sender ∧ ∀ q : V, (sender, q, v) ∈ s.bcst := by
  classical
  simp only [toGabbayModel]
  by_cases hsf : sender ∈ faulty
  · simp [hsf]
  · by_cases hm : p = sender ∧ ∀ q : V, (sender, q, v) ∈ s.bcst <;> simp [hsf, hm]

private theorem toGabbayModel_echo_valid_of_mem
    (T : ArbitrarySemitopology V) (sender : V) (faulty : Set V)
    (s : SenderBrachaState V Value) {p : V} {v : Value} (hm : (p, v) ∈ s.echo) :
    ThreeVal.Valid ((toGabbayModel T sender faulty s).interp .echo p v) := by
  classical
  simp only [toGabbayModel, ThreeVal.Valid]
  by_cases hpf : p ∈ faulty <;> simp [hpf, hm]

private theorem toGabbayModel_ready_valid_of_mem
    (T : ArbitrarySemitopology V) (sender : V) (faulty : Set V)
    (s : SenderBrachaState V Value) {p : V} {v : Value} (hm : (p, v) ∈ s.ready) :
    ThreeVal.Valid ((toGabbayModel T sender faulty s).interp .ready p v) := by
  classical
  simp only [toGabbayModel, ThreeVal.Valid]
  by_cases hpf : p ∈ faulty <;> simp [hpf, hm]

private theorem toGabbayModel_dlvr_valid_of_honest_iff
    (T : ArbitrarySemitopology V) (sender : V) (faulty : Set V)
    (s : SenderBrachaState V Value) {p : V} (hp : p ∉ faulty) (v : Value) :
    ThreeVal.Valid ((toGabbayModel T sender faulty s).interp .dlvr p v) ↔ (p, v) ∈ s.deliver := by
  classical
  simp only [toGabbayModel, ThreeVal.Valid, hp, ↓reduceIte]
  by_cases hm : (p, v) ∈ s.deliver <;> simp [hm]

variable [DecidableEq Value]

/-- Every reachable operational state validates all three backward rules
`{(BrDeliver?), (BrReady?), (BrEcho?)}` of Figure 10. -/
theorem reachable_satisfies_backward_axioms
    {T : ArbitrarySemitopology V} {sender : V} {initVal : Value} {faulty : Set V}
    (hHonestQ : ∃ Q, T.Quorum Q ∧ Disjoint Q faulty)
    {s : SenderBrachaState V Value}
    (htr : SenderBrachaTrace T sender initVal faulty s) :
    ValidTheory (toGabbayModel T sender faulty s) (ThyBBBackward Value) := by
  intro φ hφ
  rcases hφ with rfl | rfl | rfl
  · -- (BrDeliver?)
    intro p
    rw [validAt_axBrDeliverBack_iff]
    intro v hDlvrT
    rcases (toGabbayModel_dlvr_eq_t_iff T sender faulty s p v).mp hDlvrT with ⟨hp, hmem⟩
    have hRQ := sender_bracha_deliver_implies_ready_quorum htr p hp v hmem
    rcases (E_senderReadyVal_eq_t_iff T s v).mp hRQ with ⟨Q, hQ, hall⟩
    exact (E_ne_f_iff T _).mpr ⟨Q, hQ, fun q hq =>
      toGabbayModel_ready_valid_of_mem T sender faulty s (hall q hq)⟩
  · -- (BrReady?)
    intro p
    rw [validAt_axBrReadyBack_iff]
    intro v hReadyT
    rcases (toGabbayModel_ready_eq_t_iff T sender faulty s p v).mp hReadyT with ⟨hp, hmem⟩
    have hEQ := sender_bracha_ready_ancestry hHonestQ htr p hp v hmem
    rcases (E_senderEchoVal_eq_t_iff T s v).mp hEQ with ⟨Q, hQ, hall⟩
    exact (E_ne_f_iff T _).mpr ⟨Q, hQ, fun q hq =>
      toGabbayModel_echo_valid_of_mem T sender faulty s (hall q hq)⟩
  · -- (BrEcho?)
    intro p
    rw [validAt_axBrEchoBack_iff]
    intro v hEchoT
    rcases (toGabbayModel_echo_eq_t_iff T sender faulty s p v).mp hEchoT with ⟨hp, hmem⟩
    have hbcst := sender_bracha_honest_echo_implies_sender_bcst htr p hp v hmem
    refine (some_ne_f_iff _).mpr ⟨sender, ?_⟩
    classical
    simp only [toGabbayModel]
    by_cases hsf : sender ∈ faulty
    · simp [hsf]
    · have hAll := (sender_bracha_honest_sender_bcst_uniform htr hsf p v hbcst).2
      simp [hsf, hAll]

/-- Every reachable operational state validates the five reachable structural
rules `{(BrEcho01), (BrCorrect), (BrCorrect'-echo), (BrCorrect'-ready), (BrCorrect'')}`. -/
theorem reachable_satisfies_structural_reachable
    {T : ArbitrarySemitopology V} {sender : V} {initVal : Value} {faulty : Set V}
    (hHonestQ : ∃ Q, T.Quorum Q ∧ Disjoint Q faulty)
    {s : SenderBrachaState V Value}
    (htr : SenderBrachaTrace T sender initVal faulty s) :
    ValidTheory (toGabbayModel T sender faulty s) (ThyBBStructuralReachable Value) := by
  let μ := toGabbayModel T sender faulty s
  intro φ hφ
  rcases hφ with rfl | rfl | rfl | rfl | rfl
  · -- (BrEcho01)
    intro p
    have h01 : ThreeVal.Valid (exists01 fun v => μ.interp .echo p v) := by
      rw [valid_exists01_iff]
      intro v w hv hw
      rcases (toGabbayModel_echo_eq_t_iff T sender faulty s p v).mp hv with ⟨hp, hmv⟩
      rcases (toGabbayModel_echo_eq_t_iff T sender faulty s p w).mp hw with ⟨_, hmw⟩
      exact sender_bracha_honest_echo_no_equiv htr p hp v w hmv hmw
    simpa [ValidAt, axBrEcho01, denoteClosed, denote, Term.eval] using h01
  · -- (BrCorrect)
    rcases hHonestQ with ⟨Q_H, hQH, hDisj⟩
    intro p
    unfold ValidAt axBrCorrect denoteClosed
    simp only [denote, ← ThreeVal.kAnd_eq_inf, ThreeVal.valid_kAnd_iff]
    constructor
    · refine (E_ne_f_iff T _).mpr ⟨Q_H, hQH, fun q hq => ?_⟩
      have hqHon : q ∉ faulty := Set.disjoint_left.mp hDisj hq
      have hValid : ValidAt μ q (ModalPred.tfPred .ready) := by
        rw [validAt_tfPred_iff]
        intro v
        classical
        simp only [μ, toGabbayModel, hqHon, ↓reduceIte]
        by_cases hm : (q, v) ∈ s.ready <;> simp [hm]
      exact hValid
    · refine (E_ne_f_iff T _).mpr ⟨Q_H, hQH, fun q hq => ?_⟩
      have hqHon : q ∉ faulty := Set.disjoint_left.mp hDisj hq
      have hValid : ValidAt μ q (ModalPred.tfPred .echo) := by
        rw [validAt_tfPred_iff]
        intro v
        classical
        simp only [μ, toGabbayModel, hqHon, ↓reduceIte]
        by_cases hm : (q, v) ∈ s.echo <;> simp [hm]
      exact hValid
  · -- (BrCorrect'-echo)
    intro p
    unfold ValidAt axBrCorrectEcho
    rw [denoteClosed_or, ThreeVal.valid_kOr_iff]
    by_cases hpf : p ∈ faulty
    · right
      change ValidAt μ p (ModalPred.bPred .echo)
      rw [validAt_bPred_iff]
      intro v; classical simp [μ, toGabbayModel, hpf]
    · left
      change ValidAt μ p (ModalPred.tfPred .echo)
      rw [validAt_tfPred_iff]
      intro v; classical
      simp only [μ, toGabbayModel, hpf, ↓reduceIte]
      by_cases hm : (p, v) ∈ s.echo <;> simp [hm]
  · -- (BrCorrect'-ready)
    intro p
    unfold ValidAt axBrCorrectReady
    rw [denoteClosed_or, ThreeVal.valid_kOr_iff]
    by_cases hpf : p ∈ faulty
    · right
      change ValidAt μ p (ModalPred.bPred .ready)
      rw [validAt_bPred_iff]
      intro v; classical simp [μ, toGabbayModel, hpf]
    · left
      change ValidAt μ p (ModalPred.tfPred .ready)
      rw [validAt_tfPred_iff]
      intro v; classical
      simp only [μ, toGabbayModel, hpf, ↓reduceIte]
      by_cases hm : (p, v) ∈ s.ready <;> simp [hm]
  · -- (BrCorrect'')
    intro p
    unfold ValidAt axBrCorrectBcst
    rw [denoteClosed_or, ThreeVal.valid_kOr_iff]
    by_cases hsf : sender ∈ faulty
    · right
      change ThreeVal.Valid (all (denoteClosed μ (ModalPred.bPred .bcst)))
      refine (all_ne_f_iff _).mpr fun q => ?_
      change ValidAt μ q (ModalPred.bPred .bcst)
      rw [validAt_bPred_iff]
      intro v; classical simp [μ, toGabbayModel, hsf]
    · left
      change ThreeVal.Valid (all (denoteClosed μ (ModalPred.tfPred .bcst)))
      refine (all_ne_f_iff _).mpr fun q => ?_
      change ValidAt μ q (ModalPred.tfPred .bcst)
      rw [validAt_tfPred_iff]
      intro v; classical
      simp only [μ, toGabbayModel, hsf, ↓reduceIte]
      by_cases hm : q = sender ∧ ∀ r : V, (sender, r, v) ∈ s.bcst <;> simp [hm]

/-- Every reachable operational state validates the full safety sub-theory `ThyBBSafety`. -/
theorem reachable_satisfies_safety_theory
    {T : ArbitrarySemitopology V} {sender : V} {initVal : Value} {faulty : Set V}
    (hHonestQ : ∃ Q, T.Quorum Q ∧ Disjoint Q faulty)
    {s : SenderBrachaState V Value}
    (htr : SenderBrachaTrace T sender initVal faulty s) :
    ValidTheory (toGabbayModel T sender faulty s) (ThyBBSafety Value) := by
  intro φ hφ
  rcases hφ with hBack | hStruct
  · exact reachable_satisfies_backward_axioms hHonestQ htr φ hBack
  · exact reachable_satisfies_structural_reachable hHonestQ htr φ hStruct

/-- Every quiescent reachable operational state validates all four forward rules
`{(BrDeliver!), (BrReady!), (BrReady!!), (BrEcho!)}` of Figure 10. -/
theorem quiescent_satisfies_forward_axioms
    {T : ArbitrarySemitopology V} {sender : V} {initVal : Value} {faulty : Set V}
    (h3 : T.Is3Twined)
    (hHonestQ : ∃ Q, T.Quorum Q ∧ Disjoint Q faulty)
    {s : SenderBrachaState V Value}
    (htr : SenderBrachaTrace T sender initVal faulty s)
    (hQuiesc : NoHonestStepEnabled T sender initVal faulty s) :
    ValidTheory (toGabbayModel T sender faulty s) (ThyBBForward Value) := by
  have hSafe : T.SafeIntersect {faulty} :=
    h3.safeIntersect_of_honest_quorum fun B hB => by
      rw [Set.mem_singleton_iff.mp hB]; exact hHonestQ
  intro φ hφ
  rcases hφ with rfl | rfl | rfl | rfl
  · -- (BrDeliver!)
    intro p
    rw [validAt_axBrDeliverFwd_iff]
    intro v hReadyQT
    by_cases hpf : p ∈ faulty
    · classical simp [toGabbayModel, hpf, ThreeVal.Valid]
    · rcases (E_eq_t_iff T _).mp hReadyQT with ⟨Q, hQ, hall⟩
      have hRQ : E T (senderReadyVal s v) = .t :=
        (E_senderReadyVal_eq_t_iff T s v).mpr ⟨Q, hQ, fun q hq =>
          ((toGabbayModel_ready_eq_t_iff T sender faulty s q v).mp (hall q hq)).2⟩
      have hDel : (p, v) ∈ s.deliver := hQuiesc.2.2.2.2 p v hpf hRQ
      exact (toGabbayModel_dlvr_valid_of_honest_iff T sender faulty s hpf v).mpr hDel
  · -- (BrReady!)
    intro p
    rw [validAt_axBrReadyFwd_iff]
    intro v hEchoQT
    by_cases hpf : p ∈ faulty
    · classical simp [toGabbayModel, hpf, ThreeVal.Valid]
    · rcases (E_eq_t_iff T _).mp hEchoQT with ⟨Q, hQ, hall⟩
      have hEQ : E T (senderEchoVal s v) = .t :=
        (E_senderEchoVal_eq_t_iff T s v).mpr ⟨Q, hQ, fun q hq =>
          ((toGabbayModel_echo_eq_t_iff T sender faulty s q v).mp (hall q hq)).2⟩
      have hGuard : ∀ w, (p, w) ∈ s.ready → w = v := fun w hw =>
        sender_bracha_echo_quorums_agree (Set.mem_singleton faulty) hSafe htr
          (sender_bracha_ready_ancestry hHonestQ htr p hpf w hw) hEQ
      have hReady : (p, v) ∈ s.ready := hQuiesc.2.2.1 p v hpf hGuard hEQ
      exact toGabbayModel_ready_valid_of_mem T sender faulty s hReady
  · -- (BrReady!!)
    intro p
    rw [validAt_axBrReadyAmp_iff]
    intro v hContraT
    by_cases hpf : p ∈ faulty
    · classical simp [toGabbayModel, hpf, ThreeVal.Valid]
    · have hContraHon : T.IsContraquorum { q | (toGabbayModel T sender faulty s).interp .ready q v = .t } :=
        (D_eq_t_iff_contraquorum T _).mp hContraT
      have hContraAll : T.IsContraquorum { q | (q, v) ∈ s.ready } :=
        T.isContraquorum_mono (fun q hq =>
          ((toGabbayModel_ready_eq_t_iff T sender faulty s q v).mp hq).2) hContraHon
      rcases hHonestQ with ⟨Q_H, hQH, hDisj⟩
      rcases hContraHon Q_H hQH with ⟨q₀, hq₀T, _⟩
      rcases (toGabbayModel_ready_eq_t_iff T sender faulty s q₀ v).mp hq₀T with ⟨hq₀Hon, hq₀Mem⟩
      have hEv : E T (senderEchoVal s v) = .t :=
        sender_bracha_ready_ancestry ⟨Q_H, hQH, hDisj⟩ htr q₀ hq₀Hon v hq₀Mem
      have hGuard : ∀ w, (p, w) ∈ s.ready → w = v := fun w hw =>
        sender_bracha_echo_quorums_agree (Set.mem_singleton faulty) hSafe htr
          (sender_bracha_ready_ancestry ⟨Q_H, hQH, hDisj⟩ htr p hpf w hw) hEv
      have hReady : (p, v) ∈ s.ready := hQuiesc.2.2.2.1 p v hpf hGuard hContraAll
      exact toGabbayModel_ready_valid_of_mem T sender faulty s hReady
  · -- (BrEcho!)
    intro p
    rw [validAt_axBrEchoFwd_iff]
    intro v hBcstT
    rcases (some_eq_t_iff _).mp hBcstT with ⟨q, hqT⟩
    rcases (toGabbayModel_bcst_eq_t_iff T sender faulty s q v).mp hqT with ⟨_, _, hSenderBcst⟩
    by_cases hpf : p ∈ faulty
    · exact ⟨v, by classical simp [toGabbayModel, hpf, ThreeVal.Valid]⟩
    · by_cases hAny : ∃ w, (p, w) ∈ s.echo
      · rcases hAny with ⟨w, hw⟩
        exact ⟨w, toGabbayModel_echo_valid_of_mem T sender faulty s hw⟩
      · push Not at hAny
        have hEcho : (p, v) ∈ s.echo :=
          hQuiesc.2.1 p v hpf (hSenderBcst p) (fun w hw => (hAny w hw).elim)
        exact ⟨v, toGabbayModel_echo_valid_of_mem T sender faulty s hEcho⟩

/-- Every quiescent reachable operational state validates `(BrBroadcast1)`. -/
theorem quiescent_satisfies_broadcast1
    {T : ArbitrarySemitopology V} {sender : V} {initVal : Value} {faulty : Set V}
    {s : SenderBrachaState V Value}
    (htr : SenderBrachaTrace T sender initVal faulty s)
    (hQuiesc : NoHonestStepEnabled T sender initVal faulty s) :
    ValidIn (toGabbayModel T sender faulty s) (axBrBroadcast1 (Value := Value)) := by
  intro p
  rw [validAt_axBrBroadcast1_iff]
  by_cases hsf : sender ∈ faulty
  · constructor
    · refine ⟨initVal, (some_ne_f_iff _).mpr ⟨sender, ?_⟩⟩
      classical simp [toGabbayModel, hsf]
    · intro v _ hv _
      rcases (some_eq_t_iff _).mp hv with ⟨q, hq⟩
      have ⟨hns, _⟩ := (toGabbayModel_bcst_eq_t_iff T sender faulty s q v).mp hq
      exact (hns hsf).elim
  · constructor
    · refine ⟨initVal, (some_ne_f_iff _).mpr ⟨sender, ?_⟩⟩
      have hMem : ∀ q : V, (sender, q, initVal) ∈ s.bcst := hQuiesc.1 hsf
      classical simp [toGabbayModel, hsf, hMem]
    · intro v w hv hw
      rcases (some_eq_t_iff _).mp hv with ⟨q₁, hq₁⟩
      rcases (some_eq_t_iff _).mp hw with ⟨q₂, hq₂⟩
      rcases (toGabbayModel_bcst_eq_t_iff T sender faulty s q₁ v).mp hq₁ with ⟨_, _, hvMem⟩
      rcases (toGabbayModel_bcst_eq_t_iff T sender faulty s q₂ w).mp hq₂ with ⟨_, _, hwMem⟩
      exact (sender_bracha_honest_sender_bcst_eq_initVal htr hsf sender v (hvMem sender)).trans
        (sender_bracha_honest_sender_bcst_eq_initVal htr hsf sender w (hwMem sender)).symm

/-- **Main Bridge Theorem**: Every quiescent reachable operational state of
Bracha broadcast with a designated sender models the complete declarative
theory `ThyBB` (`2512.21137v2`, Fig. 10). -/
theorem quiescent_models_ThyBB
    {T : ArbitrarySemitopology V} {sender : V} {initVal : Value} {faulty : Set V}
    (h3 : T.Is3Twined)
    (hHonestQ : ∃ Q, T.Quorum Q ∧ Disjoint Q faulty)
    {s : SenderBrachaState V Value}
    (htr : SenderBrachaTrace T sender initVal faulty s)
    (hQuiesc : NoHonestStepEnabled T sender initVal faulty s) :
    ValidTheory (toGabbayModel T sender faulty s) (ThyBB Value) := by
  intro φ hφ
  rcases hφ with (hBack | hFwd) | hStruct
  · exact reachable_satisfies_backward_axioms hHonestQ htr φ hBack
  · exact quiescent_satisfies_forward_axioms h3 hHonestQ htr hQuiesc φ hFwd
  · rcases hStruct with rfl | hReach
    · exact quiescent_satisfies_broadcast1 htr hQuiesc
    · exact reachable_satisfies_structural_reachable hHonestQ htr φ hReach

/-! ### Safety Properties on Every Reachable State (Derived Directly via `ThyBB`) -/

/-- Reachable Consistency, derived directly by applying `thyBB_consistency_of_safety`
to `reachable_satisfies_safety_theory`. -/
theorem reachable_consistency
    {T : ArbitrarySemitopology V} {sender : V} {initVal : Value} {faulty : Set V}
    (h3 : T.Is3Twined)
    (hHonestQ : ∃ Q, T.Quorum Q ∧ Disjoint Q faulty)
    {s : SenderBrachaState V Value}
    (htr : SenderBrachaTrace T sender initVal faulty s)
    {p₁ p₂ : V} {v₁ v₂ : Value}
    (hp₁ : p₁ ∉ faulty) (hp₂ : p₂ ∉ faulty)
    (hd₁ : (p₁, v₁) ∈ s.deliver) (hd₂ : (p₂, v₂) ∈ s.deliver) :
    v₁ = v₂ := by
  have hCons := (validAt_consistency_iff (Classical.arbitrary V)).mp
    (thyBB_consistency_of_safety h3 (reachable_satisfies_safety_theory hHonestQ htr)
      (Classical.arbitrary V))
  exact hCons v₁ v₂
    ((some_eq_t_iff fun q => (toGabbayModel T sender faulty s).interp .dlvr q v₁).mpr
      ⟨p₁, (toGabbayModel_dlvr_eq_t_iff T sender faulty s p₁ v₁).mpr ⟨hp₁, hd₁⟩⟩)
    ((some_eq_t_iff fun q => (toGabbayModel T sender faulty s).interp .dlvr q v₂).mpr
      ⟨p₂, (toGabbayModel_dlvr_eq_t_iff T sender faulty s p₂ v₂).mpr ⟨hp₂, hd₂⟩⟩)

/-- Reachable No Duplication, derived directly by applying `thyBB_noDup_of_safety`
to `reachable_satisfies_safety_theory`. -/
theorem reachable_noDup
    {T : ArbitrarySemitopology V} {sender : V} {initVal : Value} {faulty : Set V}
    (h3 : T.Is3Twined)
    (hHonestQ : ∃ Q, T.Quorum Q ∧ Disjoint Q faulty)
    {s : SenderBrachaState V Value}
    (htr : SenderBrachaTrace T sender initVal faulty s)
    {p : V} {v₁ v₂ : Value}
    (hp : p ∉ faulty) (hd₁ : (p, v₁) ∈ s.deliver) (hd₂ : (p, v₂) ∈ s.deliver) :
    v₁ = v₂ := by
  have hND := (validAt_noDup_iff p).mp
    (thyBB_noDup_of_safety h3 (reachable_satisfies_safety_theory hHonestQ htr) p)
  exact hND v₁ v₂
    ((toGabbayModel_dlvr_eq_t_iff T sender faulty s p v₁).mpr ⟨hp, hd₁⟩)
    ((toGabbayModel_dlvr_eq_t_iff T sender faulty s p v₂).mpr ⟨hp, hd₂⟩)

/-- Reachable Integrity, derived directly by applying `thyBB_integrity_of_safety`
to `reachable_satisfies_safety_theory`. -/
theorem reachable_integrity
    {T : ArbitrarySemitopology V} {sender : V} {initVal : Value} {faulty : Set V}
    (h3 : T.Is3Twined)
    (hHonestQ : ∃ Q, T.Quorum Q ∧ Disjoint Q faulty)
    {s : SenderBrachaState V Value}
    (htr : SenderBrachaTrace T sender initVal faulty s)
    (hHonestSender : sender ∉ faulty)
    {p : V} {v : Value} (hp : p ∉ faulty) (hd : (p, v) ∈ s.deliver) :
    (∀ q : V, (sender, q, v) ∈ s.bcst) ∧ v = initVal := by
  have hInt := thyBB_integrity_of_safety h3 (reachable_satisfies_safety_theory hHonestQ htr) v p
  rw [validAt_imp_iff] at hInt
  have hpDlvr : denoteClosed (toGabbayModel T sender faulty s) (.pred .dlvr (.val v)) p = .t :=
    (toGabbayModel_dlvr_eq_t_iff T sender faulty s p v).mpr ⟨hp, hd⟩
  have hBcstV := hInt hpDlvr
  unfold ValidAt at hBcstV
  rw [denoteClosed_diaSome] at hBcstV
  rcases (some_ne_f_iff _).mp hBcstV with ⟨q, hq⟩
  have hMem : ∀ r : V, (sender, r, v) ∈ s.bcst := by
    classical
    simp only [toGabbayModel, hHonestSender, ↓reduceIte, denoteClosed, denote, Term.eval] at hq
    by_cases hm : q = sender ∧ ∀ r : V, (sender, r, v) ∈ s.bcst
    · exact hm.2
    · simp [hm] at hq
  exact ⟨hMem, sender_bracha_honest_sender_bcst_eq_initVal htr hHonestSender sender v (hMem sender)⟩

/-! ### All Five Figure 11 Properties on Quiescent Reachable States (Derived Directly via `ThyBB`) -/

/-- Quiescent Validity (modal + operational), derived directly from
`thyBB_validity` applied to `quiescent_models_ThyBB`. -/
theorem quiescent_validity
    {T : ArbitrarySemitopology V} {sender : V} {initVal : Value} {faulty : Set V}
    (h3 : T.Is3Twined)
    (hHonestQ : ∃ Q, T.Quorum Q ∧ Disjoint Q faulty)
    {s : SenderBrachaState V Value}
    (htr : SenderBrachaTrace T sender initVal faulty s)
    (hQuiesc : NoHonestStepEnabled T sender initVal faulty s) :
    (∀ v, ValidIn (toGabbayModel T sender faulty s)
      (ModalPred.imp (ModalPred.diaSome (.pred .bcst (.val v)))
        (.boxAll (.pred .dlvr (.val v))))) ∧
    (sender ∉ faulty → ∀ p, p ∉ faulty → (p, initVal) ∈ s.deliver) := by
  have hBB := quiescent_models_ThyBB h3 hHonestQ htr hQuiesc
  refine ⟨fun v => thyBB_validity hBB v, fun hsf p hp => ?_⟩
  have hVal := thyBB_validity hBB initVal p
  rw [validAt_imp_iff, denoteClosed_diaSome] at hVal
  have hBcstT : some (fun q => (toGabbayModel T sender faulty s).interp .bcst q initVal) = .t :=
    (some_eq_t_iff _).mpr ⟨sender,
      (toGabbayModel_bcst_eq_t_iff T sender faulty s sender initVal).mpr ⟨hsf, rfl, hQuiesc.1 hsf⟩⟩
  have hAll := hVal hBcstT
  have hpV : ThreeVal.Valid ((toGabbayModel T sender faulty s).interp .dlvr p initVal) :=
    (all_ne_f_iff _).mp hAll p
  exact (toGabbayModel_dlvr_valid_of_honest_iff T sender faulty s hp initVal).mp hpV

/-- Quiescent Consistency (modal + operational), derived directly from
`thyBB_consistency` applied to `quiescent_models_ThyBB`. -/
theorem quiescent_consistency
    {T : ArbitrarySemitopology V} {sender : V} {initVal : Value} {faulty : Set V}
    (h3 : T.Is3Twined)
    (hHonestQ : ∃ Q, T.Quorum Q ∧ Disjoint Q faulty)
    {s : SenderBrachaState V Value}
    (htr : SenderBrachaTrace T sender initVal faulty s)
    (hQuiesc : NoHonestStepEnabled T sender initVal faulty s) :
    ValidIn (toGabbayModel T sender faulty s)
      (.ex01 0 (ModalPred.diaSome (.pred .dlvr (.var 0)))) ∧
    (∀ p₁ p₂, p₁ ∉ faulty → p₂ ∉ faulty → ∀ v₁ v₂,
      (p₁, v₁) ∈ s.deliver → (p₂, v₂) ∈ s.deliver → v₁ = v₂) :=
  ⟨thyBB_consistency h3 (quiescent_models_ThyBB h3 hHonestQ htr hQuiesc),
    fun _ _ hp₁ hp₂ _ _ hd₁ hd₂ => reachable_consistency h3 hHonestQ htr hp₁ hp₂ hd₁ hd₂⟩

/-- Quiescent No Duplication (modal + operational), derived directly from
`thyBB_noDup` applied to `quiescent_models_ThyBB`. -/
theorem quiescent_noDup
    {T : ArbitrarySemitopology V} {sender : V} {initVal : Value} {faulty : Set V}
    (h3 : T.Is3Twined)
    (hHonestQ : ∃ Q, T.Quorum Q ∧ Disjoint Q faulty)
    {s : SenderBrachaState V Value}
    (htr : SenderBrachaTrace T sender initVal faulty s)
    (hQuiesc : NoHonestStepEnabled T sender initVal faulty s) :
    ValidIn (toGabbayModel T sender faulty s) (.ex01 0 (.pred .dlvr (.var 0))) ∧
    (∀ p, p ∉ faulty → ∀ v₁ v₂, (p, v₁) ∈ s.deliver → (p, v₂) ∈ s.deliver → v₁ = v₂) :=
  ⟨thyBB_noDup h3 (quiescent_models_ThyBB h3 hHonestQ htr hQuiesc),
    fun _ hp _ _ hd₁ hd₂ => reachable_noDup h3 hHonestQ htr hp hd₁ hd₂⟩

/-- Quiescent Integrity (modal + operational), derived directly from
`thyBB_integrity` applied to `quiescent_models_ThyBB`. -/
theorem quiescent_integrity
    {T : ArbitrarySemitopology V} {sender : V} {initVal : Value} {faulty : Set V}
    (h3 : T.Is3Twined)
    (hHonestQ : ∃ Q, T.Quorum Q ∧ Disjoint Q faulty)
    {s : SenderBrachaState V Value}
    (htr : SenderBrachaTrace T sender initVal faulty s)
    (hQuiesc : NoHonestStepEnabled T sender initVal faulty s) :
    (∀ v, ValidIn (toGabbayModel T sender faulty s)
      (ModalPred.imp (.pred .dlvr (.val v)) (ModalPred.diaSome (.pred .bcst (.val v))))) ∧
    (sender ∉ faulty → ∀ p, p ∉ faulty → ∀ v, (p, v) ∈ s.deliver →
      (∀ q : V, (sender, q, v) ∈ s.bcst) ∧ v = initVal) :=
  ⟨fun v => thyBB_integrity h3 (quiescent_models_ThyBB h3 hHonestQ htr hQuiesc) v,
    fun hsf _ hp _ hd => reachable_integrity h3 hHonestQ htr hsf hp hd⟩

/-- Quiescent Totality (modal + operational), derived directly from
`thyBB_totality` applied to `quiescent_models_ThyBB`. -/
theorem quiescent_totality
    {T : ArbitrarySemitopology V} {sender : V} {initVal : Value} {faulty : Set V}
    (h3 : T.Is3Twined)
    (hHonestQ : ∃ Q, T.Quorum Q ∧ Disjoint Q faulty)
    {s : SenderBrachaState V Value}
    (htr : SenderBrachaTrace T sender initVal faulty s)
    (hQuiesc : NoHonestStepEnabled T sender initVal faulty s) :
    (∀ v, ValidIn (toGabbayModel T sender faulty s)
      (ModalPred.imp (ModalPred.diaSome (.pred .dlvr (.val v)))
        (.boxAll (.pred .dlvr (.val v))))) ∧
    (∀ p₁, p₁ ∉ faulty → ∀ v, (p₁, v) ∈ s.deliver →
      ∀ p₂, p₂ ∉ faulty → (p₂, v) ∈ s.deliver) := by
  have hBB := quiescent_models_ThyBB h3 hHonestQ htr hQuiesc
  refine ⟨fun v => thyBB_totality h3 hBB v, fun p₁ hp₁ v hd₁ p₂ hp₂ => ?_⟩
  have hTot := thyBB_totality h3 hBB v p₂
  rw [validAt_imp_iff, denoteClosed_diaSome] at hTot
  have hSomeT : some (fun q => (toGabbayModel T sender faulty s).interp .dlvr q v) = .t :=
    (some_eq_t_iff _).mpr ⟨p₁, (toGabbayModel_dlvr_eq_t_iff T sender faulty s p₁ v).mpr ⟨hp₁, hd₁⟩⟩
  have hAll := hTot hSomeT
  have hp₂V : ThreeVal.Valid ((toGabbayModel T sender faulty s).interp .dlvr p₂ v) :=
    (all_ne_f_iff _).mp hAll p₂
  exact (toGabbayModel_dlvr_valid_of_honest_iff T sender faulty s hp₂ v).mp hp₂V

end ModelBridge

/-! ### Non-Vacuity: Finite Quiescent Extensions and Concrete Honest & Byzantine Witnesses -/

private noncomputable def stateRemainingMeasure [Fintype V] [Fintype Value]
    (s : SenderBrachaState V Value) : ℕ :=
  Fintype.card (V × V × Value) + 3 * Fintype.card (V × Value) -
    ((Set.toFinite s.bcst).toFinset.card +
     (Set.toFinite s.echo).toFinset.card +
     (Set.toFinite s.ready).toFinset.card +
     (Set.toFinite s.deliver).toFinset.card)

private theorem toFinset_insert_card_of_not_mem {α : Type*} [Fintype α]
    {S : Set α} {x : α} (hx : x ∉ S) :
    (Set.toFinite (insert x S)).toFinset.card = (Set.toFinite S).toFinset.card + 1 := by
  classical
  have hEq : (Set.toFinite (insert x S)).toFinset = insert x (Set.toFinite S).toFinset := by
    ext y; simp
  rw [hEq, Finset.card_insert_of_notMem]
  simpa using hx

private theorem toFinset_union_card_gt {α : Type*} [Fintype α]
    {S T : Set α} {x : α} (hxS : x ∉ S) (hxT : x ∈ T) :
    (Set.toFinite S).toFinset.card < (Set.toFinite (S ∪ T)).toFinset.card := by
  apply Finset.card_lt_card
  rw [Finset.ssubset_iff_subset_ne]
  refine ⟨fun y hy => ?_, fun hEq => ?_⟩
  · exact (Set.Finite.mem_toFinset _).mpr (Set.mem_union_left _ ((Set.Finite.mem_toFinset _).mp hy))
  · have hxIn : x ∈ (Set.toFinite (S ∪ T)).toFinset :=
      (Set.Finite.mem_toFinset _).mpr (Set.mem_union_right _ hxT)
    rw [← hEq] at hxIn
    exact hxS ((Set.Finite.mem_toFinset _).mp hxIn)

private theorem toFinset_card_le_univ {α : Type*} [Fintype α] (S : Set α) :
    (Set.toFinite S).toFinset.card ≤ Fintype.card α :=
  Finset.card_le_univ _

private theorem mem_of_toFinset_card_eq_univ {α : Type*} [Fintype α] {S : Set α}
    (hcard : (Set.toFinite S).toFinset.card = Fintype.card α) (x : α) : x ∈ S := by
  have hEq : (Set.toFinite S).toFinset = Finset.univ :=
    Finset.eq_univ_of_card _ hcard
  have hx : x ∈ (Set.toFinite S).toFinset := by rw [hEq]; exact Finset.mem_univ x
  exact (Set.Finite.mem_toFinset _).mp hx

/-- Non-vacuity of quiescence on any finite validator set and finite value domain:
every reachable `SenderBrachaTrace` state `s` extends (by honest steps only) to
a reachable quiescent state `s'` satisfying `NoHonestStepEnabled`. -/
theorem exists_quiescent_extension [Fintype V] [Fintype Value]
    {T : ArbitrarySemitopology V} {sender : V} {initVal : Value} {faulty : Set V}
    {s : SenderBrachaState V Value}
    (htr : SenderBrachaTrace T sender initVal faulty s) :
    ∃ s' : SenderBrachaState V Value,
      SenderBrachaTrace T sender initVal faulty s' ∧
      NoHonestStepEnabled T sender initVal faulty s' ∧
      s.bcst ⊆ s'.bcst ∧ s.echo ⊆ s'.echo ∧ s.ready ⊆ s'.ready ∧ s.deliver ⊆ s'.deliver := by
  suffices h : ∀ n : ℕ, ∀ s : SenderBrachaState V Value,
      stateRemainingMeasure s ≤ n →
      SenderBrachaTrace T sender initVal faulty s →
      ∃ s' : SenderBrachaState V Value,
        SenderBrachaTrace T sender initVal faulty s' ∧
        NoHonestStepEnabled T sender initVal faulty s' ∧
        s.bcst ⊆ s'.bcst ∧ s.echo ⊆ s'.echo ∧ s.ready ⊆ s'.ready ∧ s.deliver ⊆ s'.deliver from
    h (stateRemainingMeasure s) s le_rfl htr
  intro n
  induction n with
  | zero =>
    intro s hle htr
    have hb : (Set.toFinite s.bcst).toFinset.card ≤ Fintype.card (V × V × Value) :=
      toFinset_card_le_univ _
    have he : (Set.toFinite s.echo).toFinset.card ≤ Fintype.card (V × Value) :=
      toFinset_card_le_univ _
    have hr : (Set.toFinite s.ready).toFinset.card ≤ Fintype.card (V × Value) :=
      toFinset_card_le_univ _
    have hd : (Set.toFinite s.deliver).toFinset.card ≤ Fintype.card (V × Value) :=
      toFinset_card_le_univ _
    unfold stateRemainingMeasure at hle
    have hQ : NoHonestStepEnabled T sender initVal faulty s := by
      refine ⟨fun _ _ => mem_of_toFinset_card_eq_univ (by omega) _,
              fun _ _ _ _ _ => mem_of_toFinset_card_eq_univ (by omega) _,
              fun _ _ _ _ _ => mem_of_toFinset_card_eq_univ (by omega) _,
              fun _ _ _ _ _ => mem_of_toFinset_card_eq_univ (by omega) _,
              fun _ _ _ _ => mem_of_toFinset_card_eq_univ (by omega) _⟩
    exact ⟨s, htr, hQ, Set.Subset.rfl, Set.Subset.rfl, Set.Subset.rfl, Set.Subset.rfl⟩
  | succ n ih =>
    intro s hle htr
    by_cases hQ : NoHonestStepEnabled T sender initVal faulty s
    · exact ⟨s, htr, hQ, Set.Subset.rfl, Set.Subset.rfl, Set.Subset.rfl, Set.Subset.rfl⟩
    · have hb : (Set.toFinite s.bcst).toFinset.card ≤ Fintype.card (V × V × Value) :=
        toFinset_card_le_univ _
      have he : (Set.toFinite s.echo).toFinset.card ≤ Fintype.card (V × Value) :=
        toFinset_card_le_univ _
      have hr : (Set.toFinite s.ready).toFinset.card ≤ Fintype.card (V × Value) :=
        toFinset_card_le_univ _
      have hd : (Set.toFinite s.deliver).toFinset.card ≤ Fintype.card (V × Value) :=
        toFinset_card_le_univ _
      unfold NoHonestStepEnabled at hQ
      push Not at hQ
      have hStep : ∃ s₁ : SenderBrachaState V Value,
          SenderBrachaTrace T sender initVal faulty s₁ ∧
          stateRemainingMeasure s₁ ≤ n ∧
          s.bcst ⊆ s₁.bcst ∧ s.echo ⊆ s₁.echo ∧ s.ready ⊆ s₁.ready ∧ s.deliver ⊆ s₁.deliver := by
        by_cases h1 : sender ∉ faulty ∧ ∃ p₀ : V, (sender, p₀, initVal) ∉ s.bcst
        · rcases h1 with ⟨hsHon, p₀, hp₀⟩
          let s₁ : SenderBrachaState V Value :=
            { s with bcst := s.bcst ∪ Set.range (fun p : V => (sender, p, initVal)) }
          refine ⟨s₁, SenderBrachaReachableWithAmp.honest_bcst htr hsHon, ?_,
            Set.subset_union_left, Set.Subset.rfl, Set.Subset.rfl, Set.Subset.rfl⟩
          have hcard := toFinset_union_card_gt hp₀ (show (sender, p₀, initVal) ∈
            Set.range (fun p : V => (sender, p, initVal)) from ⟨p₀, rfl⟩)
          have hle1 := toFinset_card_le_univ s₁.bcst
          unfold stateRemainingMeasure at hle ⊢
          dsimp only [s₁] at hle1 ⊢
          omega
        · by_cases h2 : ∃ p v, p ∉ faulty ∧ (sender, p, v) ∈ s.bcst ∧
              (∀ w, (p, w) ∈ s.echo → w = v) ∧ (p, v) ∉ s.echo
          · rcases h2 with ⟨p, v, hp, hbcst, huniq, hnot⟩
            let s₁ : SenderBrachaState V Value := { s with echo := insert (p, v) s.echo }
            refine ⟨s₁, SenderBrachaReachableWithAmp.honest_echo htr hp hbcst huniq, ?_,
              Set.Subset.rfl, Set.subset_insert _ _, Set.Subset.rfl, Set.Subset.rfl⟩
            have hcard := toFinset_insert_card_of_not_mem hnot
            have hle1 := toFinset_card_le_univ s₁.echo
            unfold stateRemainingMeasure at hle ⊢
            dsimp only [s₁] at hle1 ⊢
            omega
          · by_cases h3 : ∃ p v, p ∉ faulty ∧ (∀ w, (p, w) ∈ s.ready → w = v) ∧
                E T (senderEchoVal s v) = .t ∧ (p, v) ∉ s.ready
            · rcases h3 with ⟨p, v, hp, huniq, hE, hnot⟩
              let s₁ : SenderBrachaState V Value := { s with ready := insert (p, v) s.ready }
              refine ⟨s₁, SenderBrachaReachableWithAmp.honest_ready_of_echo htr hp huniq hE, ?_,
                Set.Subset.rfl, Set.Subset.rfl, Set.subset_insert _ _, Set.Subset.rfl⟩
              have hcard := toFinset_insert_card_of_not_mem hnot
              have hle1 := toFinset_card_le_univ s₁.ready
              unfold stateRemainingMeasure at hle ⊢
              dsimp only [s₁] at hle1 ⊢
              omega
            · by_cases h4 : ∃ p v, p ∉ faulty ∧ (∀ w, (p, w) ∈ s.ready → w = v) ∧
                  T.IsContraquorum { q | (q, v) ∈ s.ready } ∧ (p, v) ∉ s.ready
              · rcases h4 with ⟨p, v, hp, huniq, hC, hnot⟩
                let s₁ : SenderBrachaState V Value := { s with ready := insert (p, v) s.ready }
                refine ⟨s₁, SenderBrachaReachableWithAmp.honest_ready_of_amp htr hp huniq hC, ?_,
                  Set.Subset.rfl, Set.Subset.rfl, Set.subset_insert _ _, Set.Subset.rfl⟩
                have hcard := toFinset_insert_card_of_not_mem hnot
                have hle1 := toFinset_card_le_univ s₁.ready
                unfold stateRemainingMeasure at hle ⊢
                dsimp only [s₁] at hle1 ⊢
                omega
              · have h5 : ∃ p v, p ∉ faulty ∧ E T (senderReadyVal s v) = .t ∧
                    (p, v) ∉ s.deliver := by
                  have h1' : sender ∉ faulty → ∀ p : V, (sender, p, initVal) ∈ s.bcst := by
                    intro hs p; by_contra hn; exact h1 ⟨hs, p, hn⟩
                  have h2' : ∀ p v, p ∉ faulty → (sender, p, v) ∈ s.bcst →
                      (∀ w, (p, w) ∈ s.echo → w = v) → (p, v) ∈ s.echo := by
                    intro p v hp hb hu; by_contra hn; exact h2 ⟨p, v, hp, hb, hu, hn⟩
                  have h3' : ∀ p v, p ∉ faulty → (∀ w, (p, w) ∈ s.ready → w = v) →
                      E T (senderEchoVal s v) = .t → (p, v) ∈ s.ready := by
                    intro p v hp hu hE; by_contra hn; exact h3 ⟨p, v, hp, hu, hE, hn⟩
                  have h4' : ∀ p v, p ∉ faulty → (∀ w, (p, w) ∈ s.ready → w = v) →
                      T.IsContraquorum { q | (q, v) ∈ s.ready } → (p, v) ∈ s.ready := by
                    intro p v hp hu hC; by_contra hn; exact h4 ⟨p, v, hp, hu, hC, hn⟩
                  exact hQ h1' h2' h3' h4'
                rcases h5 with ⟨p, v, hp, hR, hnot⟩
                let s₁ : SenderBrachaState V Value := { s with deliver := insert (p, v) s.deliver }
                refine ⟨s₁, SenderBrachaReachableWithAmp.honest_deliver htr hp hR, ?_,
                  Set.Subset.rfl, Set.Subset.rfl, Set.Subset.rfl, Set.subset_insert _ _⟩
                have hcard := toFinset_insert_card_of_not_mem hnot
                have hle1 := toFinset_card_le_univ s₁.deliver
                unfold stateRemainingMeasure at hle ⊢
                dsimp only [s₁] at hle1 ⊢
                omega
      rcases hStep with ⟨s₁, htr₁, hle₁, hb₁, he₁, hr₁, hd₁⟩
      rcases ih s₁ hle₁ htr₁ with ⟨s', htr', hQ', hb', he', hr', hd'⟩
      exact ⟨s', htr', hQ', Set.Subset.trans hb₁ hb', Set.Subset.trans he₁ he',
        Set.Subset.trans hr₁ hr', Set.Subset.trans hd₁ hd'⟩

/-- Concrete non-vacuity witness (honest sender): on `Fin 4` with `q = 3`,
faulty `{0}`, honest sender `1`, and `initVal = true`, there exists a quiescent
reachable trace modeling `ThyBB` in which faulty node `0` carries `ThreeVal.b`
and all honest nodes `{1, 2, 3}` deliver `true` (and never `false`). -/
theorem witness_fin4_honest_sender_quiescent :
    let T := thresholdSemitopology (Fin 4) 3 (by decide) (by decide)
    let faulty : Set (Fin 4) := {0}
    ∃ s : SenderBrachaState (Fin 4) Bool,
      SenderBrachaTrace T 1 true faulty s ∧
      NoHonestStepEnabled T 1 true faulty s ∧
      ValidTheory (toGabbayModel T 1 faulty s) (ThyBB Bool) ∧
      (toGabbayModel T 1 faulty s).interp .dlvr 0 true = .b ∧
      (∀ p : Fin 4, p ∉ faulty → (p, true) ∈ s.deliver ∧ (p, false) ∉ s.deliver) := by
  intro T faulty
  have h3 : T.Is3Twined :=
    (thresholdSemitopology_is3Twined_iff (by decide) (by decide)).mpr (by decide)
  have hHonestQ : ∃ Q, T.Quorum Q ∧ Disjoint Q faulty := by
    refine ⟨(({1, 2, 3} : Finset (Fin 4)) : Set (Fin 4)), ?_, ?_⟩
    · exact (thresholdSemitopology_quorum_finset_iff (by decide) (by decide) {1, 2, 3}).mpr
        (by decide)
    · refine Set.disjoint_left.mpr fun q hq hqf => ?_
      have hq' : q = 1 ∨ q = 2 ∨ q = 3 := by simpa using hq
      have h0 : q = 0 := hqf
      rcases hq' with rfl | rfl | rfl <;> cases h0
  rcases exists_quiescent_extension (T := T) (sender := (1 : Fin 4)) (initVal := true)
      (faulty := faulty) SenderBrachaReachableWithAmp.init with ⟨s, htr, hQ, _, _, _, _⟩
  have hBB := quiescent_models_ThyBB h3 hHonestQ htr hQ
  have hVal := (quiescent_validity h3 hHonestQ htr hQ).2 (by simp [faulty])
  have hInt := (quiescent_integrity h3 hHonestQ htr hQ).2 (by simp [faulty])
  refine ⟨s, htr, hQ, hBB, ?_, fun p hp => ⟨hVal p hp, fun hf => by
    have := (hInt p hp false hf).2; cases this⟩⟩
  classical simp [toGabbayModel, faulty]

/-- Concrete non-vacuity witness (Byzantine equivocating sender): on `Fin 4`
with `q = 3`, faulty sender `0 ∈ {0}`, the sender selectively sends `true` to
node `1` and `false` to node `2`, and honest nodes reach a quiescent trace
modeling `ThyBB` in which `bcst` is `ThreeVal.b` everywhere and honest
deliveries still satisfy Consistency and Totality. -/
theorem witness_fin4_byzantine_sender_quiescent :
    let T := thresholdSemitopology (Fin 4) 3 (by decide) (by decide)
    let faulty : Set (Fin 4) := {0}
    ∃ s : SenderBrachaState (Fin 4) Bool,
      SenderBrachaTrace T 0 true faulty s ∧
      NoHonestStepEnabled T 0 true faulty s ∧
      ValidTheory (toGabbayModel T 0 faulty s) (ThyBB Bool) ∧
      ((0 : Fin 4), (1 : Fin 4), true) ∈ s.bcst ∧
      ((0 : Fin 4), (2 : Fin 4), false) ∈ s.bcst ∧
      (∀ p : Fin 4, ∀ v : Bool, (toGabbayModel T 0 faulty s).interp .bcst p v = .b) ∧
      (∀ p₁ p₂ : Fin 4, p₁ ∉ faulty → p₂ ∉ faulty → ∀ v₁ v₂ : Bool,
        (p₁, v₁) ∈ s.deliver → (p₂, v₂) ∈ s.deliver → v₁ = v₂) := by
  intro T faulty
  have h3 : T.Is3Twined :=
    (thresholdSemitopology_is3Twined_iff (by decide) (by decide)).mpr (by decide)
  have hHonestQ : ∃ Q, T.Quorum Q ∧ Disjoint Q faulty := by
    refine ⟨(({1, 2, 3} : Finset (Fin 4)) : Set (Fin 4)), ?_, ?_⟩
    · exact (thresholdSemitopology_quorum_finset_iff (by decide) (by decide) {1, 2, 3}).mpr
        (by decide)
    · refine Set.disjoint_left.mpr fun q hq hqf => ?_
      have hq' : q = 1 ∨ q = 2 ∨ q = 3 := by simpa using hq
      have h0 : q = 0 := hqf
      rcases hq' with rfl | rfl | rfl <;> cases h0
  let s₀ : SenderBrachaState (Fin 4) Bool := ⟨∅, ∅, ∅, ∅⟩
  let s₁ : SenderBrachaState (Fin 4) Bool := { s₀ with bcst := insert (0, 1, true) s₀.bcst }
  let s₂ : SenderBrachaState (Fin 4) Bool := { s₁ with bcst := insert (0, 2, false) s₁.bcst }
  have htr₁ : SenderBrachaTrace T 0 true faulty s₁ :=
    SenderBrachaReachableWithAmp.byzantine_bcst (dst := 1) .init (by simp [faulty])
  have htr₂ : SenderBrachaTrace T 0 true faulty s₂ :=
    SenderBrachaReachableWithAmp.byzantine_bcst (dst := 2) htr₁ (by simp [faulty])
  rcases exists_quiescent_extension htr₂ with ⟨s, htr, hQ, hbcstSub, _, _, _⟩
  have hBB := quiescent_models_ThyBB h3 hHonestQ htr hQ
  have hCons := (quiescent_consistency h3 hHonestQ htr hQ).2
  refine ⟨s, htr, hQ, hBB, hbcstSub (by simp [s₂, s₁]), hbcstSub (by simp [s₂]), ?_, hCons⟩
  intro p v
  classical simp [toGabbayModel, faulty]

/-- Positive operational witness of Byzantine selective omission on `Fin 4`
(`q = 3`, `faulty = {0}`, `sender = 0`): Byzantine sender `0` delivers
`(0, 1, true)` ONLY to honest node `1`, honest node `1` echoes `true`, honest
nodes `2, 3` echo nothing, NO honest node delivers, the trace is quiescent
(`NoHonestStepEnabled`), and `toGabbayModel` satisfies full `ValidTheory _ (ThyBB Bool)`. -/
theorem byzantine_selective_omission_quiescent_no_delivery :
    let T := thresholdSemitopology (Fin 4) 3 (by decide) (by decide)
    let faulty : Set (Fin 4) := {0}
    ∃ s : SenderBrachaState (Fin 4) Bool,
      SenderBrachaTrace T 0 false faulty s ∧
      NoHonestStepEnabled T 0 false faulty s ∧
      s.bcst = {((0 : Fin 4), (1 : Fin 4), true)} ∧
      ((1 : Fin 4), true) ∈ s.echo ∧
      (∀ v : Bool, ((2 : Fin 4), v) ∉ s.echo ∧ ((3 : Fin 4), v) ∉ s.echo) ∧
      (∀ p : Fin 4, p ∉ faulty → ∀ v : Bool, (p, v) ∉ s.deliver) ∧
      ValidTheory (toGabbayModel T 0 faulty s) (ThyBB Bool) := by
  intro T faulty
  have h3 : T.Is3Twined :=
    (thresholdSemitopology_is3Twined_iff (by decide) (by decide)).mpr (by decide)
  have hHonestQ : ∃ Q, T.Quorum Q ∧ Disjoint Q faulty := by
    refine ⟨(({1, 2, 3} : Finset (Fin 4)) : Set (Fin 4)), ?_, ?_⟩
    · exact (thresholdSemitopology_quorum_finset_iff (by decide) (by decide) {1, 2, 3}).mpr
        (by decide)
    · refine Set.disjoint_left.mpr fun q hq hqf => ?_
      have hq' : q = 1 ∨ q = 2 ∨ q = 3 := by simpa using hq
      have h0 : q = 0 := hqf
      rcases hq' with rfl | rfl | rfl <;> cases h0
  let s₀ : SenderBrachaState (Fin 4) Bool := ⟨∅, ∅, ∅, ∅⟩
  let s₁ : SenderBrachaState (Fin 4) Bool := { s₀ with bcst := insert (0, 1, true) s₀.bcst }
  let s₂ : SenderBrachaState (Fin 4) Bool := { s₁ with echo := insert (1, true) s₁.echo }
  have htr₁ : SenderBrachaTrace T 0 false faulty s₁ :=
    SenderBrachaReachableWithAmp.byzantine_bcst (dst := 1) (v := true) .init (by simp [faulty])
  have htr₂ : SenderBrachaTrace T 0 false faulty s₂ :=
    SenderBrachaReachableWithAmp.honest_echo (p := 1) (v := true) htr₁
      (by simp [faulty]) (by simp [s₁]) (fun w hw => by simp [s₁, s₀] at hw)
  have hNoEchoQ : ∀ v : Bool, E T (senderEchoVal s₂ v) ≠ .t := by
    intro v hE
    rcases (E_senderEchoVal_eq_t_iff T s₂ v).mp hE with ⟨Q, hQ, hall⟩
    have hEq : ((Set.toFinite Q).toFinset : Set (Fin 4)) = Q := by ext x; simp
    have hQ' : T.Quorum ((Set.toFinite Q).toFinset : Set (Fin 4)) := by rwa [hEq]
    have hCard : 3 ≤ (Set.toFinite Q).toFinset.card :=
      (thresholdSemitopology_quorum_finset_iff (by decide) (by decide)
        (Set.toFinite Q).toFinset).mp hQ'
    have hSub : (Set.toFinite Q).toFinset ⊆ ({1} : Finset (Fin 4)) := by
      intro x hx
      have hxm := hall x ((Set.Finite.mem_toFinset _).mp hx)
      simp only [s₂, s₁, s₀, Set.mem_insert_iff, Set.mem_empty_iff_false, or_false, Prod.mk.injEq] at hxm
      simp [hxm.1]
    have hLe := Finset.card_le_card hSub
    have h1 : ({1} : Finset (Fin 4)).card = 1 := by decide
    omega
  have hNoReadyContra : ∀ v : Bool, ¬ T.IsContraquorum { q | (q, v) ∈ s₂.ready } := by
    intro v hC
    rcases hC Set.univ ⟨Set.univ_nonempty, T.actionable_univ⟩ with ⟨q, hq, _⟩
    exact hq
  have hNoReadyQ : ∀ v : Bool, E T (senderReadyVal s₂ v) ≠ .t := by
    intro v hE
    rcases (E_senderReadyVal_eq_t_iff T s₂ v).mp hE with ⟨Q, ⟨⟨q, hq⟩, _⟩, hall⟩
    exact hall q hq
  have hQuiesc : NoHonestStepEnabled T 0 false faulty s₂ := by
    refine ⟨fun h => (h (by simp [faulty])).elim, ?_, ?_, ?_, ?_⟩
    · intro p v _ hbcst _
      simp only [s₂, s₁, s₀, Set.mem_insert_iff, Set.mem_empty_iff_false, or_false, Prod.mk.injEq] at hbcst ⊢
      rcases hbcst with ⟨_, rfl, rfl⟩
      exact ⟨rfl, rfl⟩
    · intro _ v _ _ hE; exact (hNoEchoQ v hE).elim
    · intro _ v _ _ hC; exact (hNoReadyContra v hC).elim
    · intro _ v _ hR; exact (hNoReadyQ v hR).elim
  have hBB : ValidTheory (toGabbayModel T 0 faulty s₂) (ThyBB Bool) :=
    quiescent_models_ThyBB h3 hHonestQ htr₂ hQuiesc
  refine ⟨s₂, htr₂, hQuiesc, ?_, by simp [s₂], ?_, ?_, hBB⟩
  · ext t; simp [s₂, s₁, s₀]
  · intro v; constructor <;> simp [s₂, s₁, s₀]
  · intro p _ v; simp [s₂, s₁, s₀]

end OperationalTrace

/-! ## Section 5: Negative Controls (`2512.21137v2` §4.3 & Operational Threshold Forgery) -/

namespace Controls

/-- Weaker backward ready rule discussed in `2512.21137v2` §4.3:
`∀ a. ready(a) → (□· echo(a) ∨ ♢· ready(a))`. -/
def axBrReadyBackWeak {Value : Type w} : ModalPred BrachaPred Value :=
  ModalPred.forallVal 0 (ModalPred.imp (.pred .ready (.var 0))
    (ModalPred.or (.boxQuorum (.pred .echo (.var 0)))
      (ModalPred.diaContra (.pred .ready (.var 0)))))

/-- `ThyBB` with `(BrReady?)` replaced by the weaker `axBrReadyBackWeak`. -/
def ThyBBWeakReadyBack (Value : Type w) : Set (ModalPred BrachaPred Value) :=
  {axBrDeliverBack, axBrReadyBackWeak, axBrEchoBack} ∪
    ThyBBForward Value ∪ ThyBBStructural Value

/-- Declarative negative control (`2512.21137v2`, §4.3): replacing `(BrReady?)`
by `ready(a) → (□· echo(a) ∨ ♢· ready(a))` permits a 3-twined model on `Fin 4`
(`q = 3`, `Value = Bool`) with zero faulty nodes in which an honest sender
broadcasts only `true` and nobody echoes `false`, yet every node readies and
delivers both `true` and `false` via a self-supporting ready cycle, breaking
Integrity, Consistency, and No Duplication (and violating `(BrReady?)`). -/
theorem weak_ready_back_breaks_integrity :
    let T := thresholdSemitopology (Fin 4) 3 (by decide) (by decide)
    ∃ μ : ModalModel (Fin 4) BrachaPred Bool,
      μ.T = T ∧
      μ.T.Is3Twined ∧
      ValidTheory μ (ThyBBWeakReadyBack Bool) ∧
      (∀ p : Fin 4, μ.interp .bcst p false = .f ∧ μ.interp .echo p false = .f) ∧
      (∀ p : Fin 4, μ.interp .dlvr p false = .t) ∧
      ¬ ValidIn μ (ModalPred.imp (.pred .dlvr (.val false))
        (ModalPred.diaSome (.pred .bcst (.val false)))) ∧
      ¬ ValidIn μ (.ex01 0 (ModalPred.diaSome (.pred .dlvr (.var 0)))) ∧
      ¬ ValidIn μ (.ex01 0 (.pred .dlvr (.var 0))) ∧
      ¬ ValidIn μ (axBrReadyBack (Value := Bool)) := by
  intro T
  have h3 : T.Is3Twined :=
    (thresholdSemitopology_is3Twined_iff (by decide) (by decide)).mpr (by decide)
  have hUnivQ : T.Quorum (Set.univ : Set (Fin 4)) := ⟨Set.univ_nonempty, T.actionable_univ⟩
  let μ : ModalModel (Fin 4) BrachaPred Bool :=
    { nonemptyV := inferInstance
      nonemptyValue := inferInstance
      T := T
      interp
        | .bcst, p, v => if p = 0 ∧ v = true then .t else .f
        | .echo, _, v => if v = true then .t else .f
        | .ready, _, _ => .t
        | .dlvr, _, _ => .t }
  have hE_allT : E T (fun _ : Fin 4 => ThreeVal.t) = .t :=
    (E_eq_t_iff T _).mpr ⟨Set.univ, hUnivQ, fun _ _ => rfl⟩
  have hD_allT : D T (fun _ : Fin 4 => ThreeVal.t) = .t :=
    (D_eq_t_iff T _).mpr fun Q hQ => let ⟨q, hq⟩ := hQ.1; ⟨q, hq, rfl⟩
  have hWeakValid : ValidTheory μ (ThyBBWeakReadyBack Bool) := by
    intro φ hφ
    rcases hφ with (hBack | hFwd) | hStruct
    · rcases hBack with rfl | rfl | rfl
      · -- (BrDeliver?)
        intro p
        rw [validAt_axBrDeliverBack_iff]
        intro v _
        change ThreeVal.Valid (E T fun _ => .t)
        rw [hE_allT]; exact ThreeVal.valid_t
      · -- (BrReady?') weak
        intro p
        unfold axBrReadyBackWeak
        rw [validAt_forallVal_iff]
        intro v
        rw [ModalPred.substVal_imp, ModalPred.substVal_or, ModalPred.substVal_diaContra,
          validAt_imp_iff]
        intro _
        unfold ValidAt
        rw [denoteClosed_or, denoteClosed_diaContra, ThreeVal.valid_kOr_iff]
        right
        change ThreeVal.Valid (D T fun _ => .t)
        rw [hD_allT]; exact ThreeVal.valid_t
      · -- (BrEcho?)
        intro p
        rw [validAt_axBrEchoBack_iff]
        intro v hEcho
        cases v with
        | false => simp [μ] at hEcho
        | true => exact (some_ne_f_iff _).mpr ⟨0, by simp [μ]⟩
    · rcases hFwd with rfl | rfl | rfl | rfl
      · -- (BrDeliver!)
        intro p; rw [validAt_axBrDeliverFwd_iff]; intro _ _; exact ThreeVal.valid_t
      · -- (BrReady!)
        intro p; rw [validAt_axBrReadyFwd_iff]; intro _ _; exact ThreeVal.valid_t
      · -- (BrReady!!)
        intro p; rw [validAt_axBrReadyAmp_iff]; intro _ _; exact ThreeVal.valid_t
      · -- (BrEcho!)
        intro p; rw [validAt_axBrEchoFwd_iff]; intro _ _
        exact ⟨true, by simp [μ, ThreeVal.Valid]⟩
    · rcases hStruct with rfl | hReach
      · -- (BrBroadcast1)
        intro p
        rw [validAt_axBrBroadcast1_iff]
        refine ⟨⟨true, (some_ne_f_iff _).mpr ⟨0, by simp [μ]⟩⟩, fun v w hv hw => ?_⟩
        cases v <;> cases w
        · rfl
        · rcases (some_eq_t_iff _).mp hv with ⟨q, hq⟩; simp [μ] at hq
        · rcases (some_eq_t_iff _).mp hw with ⟨q, hq⟩; simp [μ] at hq
        · rfl
      · rcases hReach with rfl | rfl | rfl | rfl | rfl
        · -- (BrEcho01)
          intro p
          rw [validAt_axBrEcho01_iff]
          intro v w hv hw
          cases v <;> cases w <;> simp [μ] at hv hw ⊢
        · -- (BrCorrect)
          intro p
          unfold ValidAt axBrCorrect denoteClosed
          simp only [denote, ← ThreeVal.kAnd_eq_inf, ThreeVal.valid_kAnd_iff]
          constructor
          · refine (E_ne_f_iff T _).mpr ⟨Set.univ, hUnivQ, fun q _ => ?_⟩
            change ValidAt μ q (ModalPred.tfPred .ready)
            rw [validAt_tfPred_iff]; intro v; simp [μ]
          · refine (E_ne_f_iff T _).mpr ⟨Set.univ, hUnivQ, fun q _ => ?_⟩
            change ValidAt μ q (ModalPred.tfPred .echo)
            rw [validAt_tfPred_iff]; intro v; cases v <;> simp [μ]
        · -- (BrCorrect'-echo)
          intro p
          unfold ValidAt axBrCorrectEcho
          rw [denoteClosed_or, ThreeVal.valid_kOr_iff]; left
          change ValidAt μ p (ModalPred.tfPred .echo)
          rw [validAt_tfPred_iff]; intro v; cases v <;> simp [μ]
        · -- (BrCorrect'-ready)
          intro p
          unfold ValidAt axBrCorrectReady
          rw [denoteClosed_or, ThreeVal.valid_kOr_iff]; left
          change ValidAt μ p (ModalPred.tfPred .ready)
          rw [validAt_tfPred_iff]; intro v; simp [μ]
        · -- (BrCorrect'')
          intro p
          unfold ValidAt axBrCorrectBcst
          rw [denoteClosed_or, ThreeVal.valid_kOr_iff]; left
          change ThreeVal.Valid (all (denoteClosed μ (ModalPred.tfPred .bcst)))
          refine (all_ne_f_iff _).mpr fun q => ?_
          change ValidAt μ q (ModalPred.tfPred .bcst)
          rw [validAt_tfPred_iff]; intro v
          by_cases hm : q = 0 ∧ v = true <;> simp [μ, hm]
  refine ⟨μ, rfl, h3, hWeakValid, fun p => ⟨by simp [μ], by simp [μ]⟩, fun _ => rfl, ?_, ?_, ?_, ?_⟩
  · -- Integrity fails for `false`
    intro hInt
    have h0 := (validAt_imp_iff μ 0 _ _).mp (hInt 0) rfl
    unfold ValidAt at h0
    rw [denoteClosed_diaSome] at h0
    rcases (some_ne_f_iff _).mp h0 with ⟨q, hq⟩
    have hq' : μ.interp .bcst q false ≠ .f := hq
    simp [μ] at hq'
  · -- Consistency fails (`true` and `false` both delivered)
    intro hCons
    have hEq := (validAt_consistency_iff (μ := μ) 0).mp (hCons 0) true false
      ((some_eq_t_iff fun q => μ.interp .dlvr q true).mpr ⟨0, rfl⟩)
      ((some_eq_t_iff fun q => μ.interp .dlvr q false).mpr ⟨0, rfl⟩)
    cases hEq
  · -- No Duplication fails
    intro hND
    have hEq := (validAt_noDup_iff (μ := μ) 0).mp (hND 0) true false rfl rfl
    cases hEq
  · -- (BrReady?) genuinely fails
    intro hRB
    have hE := (validAt_axBrReadyBack_iff (μ := μ) 0).mp (hRB 0) false rfl
    rcases (E_ne_f_iff T _).mp hE with ⟨Q, ⟨⟨q, hqQ⟩, _⟩, hall⟩
    exact hall q hqQ rfl

/-- Operational negative control with designated honest sender: on `Fin 4` with
`f = 1`, `q = 3`, faulty node `{0}`, and honest sender `1` with `initVal = false`,
lowering ready amplification from a contraquorum (`f + 1 = 2`) to `f = 1` lets
faulty node `0` alone forge honest `ready(true)` and honest delivery of `true`
even while `s.bcst = ∅` and `s.echo = ∅` (breaking both ready ancestry and
integrity). -/
theorem bracha_broken_ready_threshold_forges :
    let T := thresholdSemitopology (Fin 4) 3 (by decide) (by decide)
    let faulty : Set (Fin 4) := ({0} : Set (Fin 4))
    let brokenAmp : Set (Fin 4) → Prop := fun S => 1 ≤ S.ncard
    ¬ T.IsContraquorum faulty ∧
      ∃ s : SenderBrachaState (Fin 4) Bool,
        SenderBrachaReachableWithAmp T 1 false brokenAmp faulty s ∧
        s.bcst = ∅ ∧
        s.echo = ∅ ∧
        ¬ (E T (senderEchoVal s true) = .t) ∧
        (1 : Fin 4) ∉ faulty ∧
        ((1 : Fin 4), true) ∈ s.ready ∧
        ((1 : Fin 4), true) ∈ s.deliver := by
  intro T faulty brokenAmp
  have hNotContra : ¬ T.IsContraquorum faulty := by
    rw [thresholdSemitopology_contraquorum_iff]
    have hcard : faulty.ncard = 1 := by
      change (({0} : Set (Fin 4))).ncard = 1
      simp
    rw [hcard]
    decide
  refine ⟨hNotContra, ?_⟩
  let s₀ : SenderBrachaState (Fin 4) Bool := ⟨∅, ∅, ∅, ∅⟩
  have ht₀ : SenderBrachaReachableWithAmp T 1 false brokenAmp faulty s₀ :=
    SenderBrachaReachableWithAmp.init
  let s₁ : SenderBrachaState (Fin 4) Bool := { s₀ with ready := insert (0, true) s₀.ready }
  have ht₁ : SenderBrachaReachableWithAmp T 1 false brokenAmp faulty s₁ :=
    SenderBrachaReachableWithAmp.byzantine_ready ht₀ (by simp [faulty])
  have hamp₁ : brokenAmp { q | (q, true) ∈ s₁.ready } := by
    have hEq : ({ q : Fin 4 | (q, true) ∈ s₁.ready } : Set (Fin 4)) = {0} := by
      ext q; simp [s₁, s₀]
    change 1 ≤ ({ q : Fin 4 | (q, true) ∈ s₁.ready } : Set (Fin 4)).ncard
    rw [hEq]; simp
  let s₂ : SenderBrachaState (Fin 4) Bool := { s₁ with ready := insert (1, true) s₁.ready }
  have ht₂ : SenderBrachaReachableWithAmp T 1 false brokenAmp faulty s₂ :=
    SenderBrachaReachableWithAmp.honest_ready_of_amp ht₁
      (by simp [faulty])
      (fun w hw => by simp [s₁, s₀] at hw)
      hamp₁
  have hamp₂ : brokenAmp { q | (q, true) ∈ s₂.ready } := by
    have hSub : ({0} : Set (Fin 4)) ⊆ { q | (q, true) ∈ s₂.ready } := by
      intro q hq
      simp only [Set.mem_singleton_iff] at hq
      subst hq
      simp [s₂, s₁, s₀]
    change 1 ≤ ({ q : Fin 4 | (q, true) ∈ s₂.ready } : Set (Fin 4)).ncard
    calc
      1 = ({0} : Set (Fin 4)).ncard := by simp
      _ ≤ ({ q : Fin 4 | (q, true) ∈ s₂.ready } : Set (Fin 4)).ncard :=
          Set.ncard_le_ncard hSub (Set.toFinite _)
  let s₃ : SenderBrachaState (Fin 4) Bool := { s₂ with ready := insert (2, true) s₂.ready }
  have ht₃ : SenderBrachaReachableWithAmp T 1 false brokenAmp faulty s₃ :=
    SenderBrachaReachableWithAmp.honest_ready_of_amp ht₂
      (by simp [faulty])
      (fun w hw => by simp [s₂, s₁, s₀] at hw)
      hamp₂
  have hReadyQ : E T (senderReadyVal s₃ true) = .t := by
    rw [E_senderReadyVal_eq_t_iff]
    refine ⟨(({0, 1, 2} : Finset (Fin 4)) : Set (Fin 4)), ?_, ?_⟩
    · exact (thresholdSemitopology_quorum_finset_iff (by decide) (by decide) {0, 1, 2}).mpr
        (by decide)
    · intro p hp
      have hp' : p = 0 ∨ p = 1 ∨ p = 2 := by
        simpa [Finset.mem_insert, Finset.mem_singleton] using hp
      rcases hp' with rfl | rfl | rfl <;> simp [s₃, s₂, s₁, s₀]
  let s₄ : SenderBrachaState (Fin 4) Bool := { s₃ with deliver := insert (1, true) s₃.deliver }
  have ht₄ : SenderBrachaReachableWithAmp T 1 false brokenAmp faulty s₄ :=
    SenderBrachaReachableWithAmp.honest_deliver ht₃ (by simp [faulty]) hReadyQ
  refine ⟨s₄, ht₄, rfl, rfl, ?_, by simp [faulty], by simp [s₄, s₃, s₂, s₁, s₀], by simp [s₄]⟩
  rw [E_senderEchoVal_eq_t_iff]
  rintro ⟨Q, ⟨⟨p, hpQ⟩, _⟩, hall⟩
  exact hall p hpQ

end Controls

end Mettapedia.GSLT.Coordination.CoalitionLogic.DeclarativeBracha
