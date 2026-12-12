module

public import Mettapedia.Logic.TierZero.Adequacy.RhoPresComplete

/-!
# The rho calculus as a tier-0 presentation: completeness of steps and runs

Every paper reduction between sealed closed processes is a derivable step (`step_complete`), and
every run is a derivable run (`run_complete`).

A paper reduction may pass through processes that are not sealed: its congruence spells a bound name
`y` as `@*y`. Three facts carry the proof past them:

* `dealiasP`: replacing every quotation that denotes a bound name by that name seals a scoped
  process (`dealiasP_sealed`) without leaving its congruence class (`congruence_dealiasP`);
* the paper's substitution respects congruence, in the body (`Congruence.substitute_body`, by the
  whole-name binder test, which congruence keeps) and in the payload (`substitute_payload`);
* `sealed_redex`: so every reduction from a closed process is, up to congruence, one COMM of sealed
  parts in a sealed parallel context, which `rho:comm` derives.
-/


@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Logic.TierZero.Adequacy.Rho

open Mettapedia.GSLT.LanguageDef.SignatureIndexedABT
open Mettapedia.Languages.ProcessCalculi.GuardedMultisetRewriting.Thinnings
open Mettapedia.Logic.TierZero
open Mettapedia.Logic.TierZero.LogicalFramework
open Mettapedia.GSLT.Contracts.PaperRho

/-! ## Sealing a scoped process -/

mutual

/-- A name with every quotation that denotes a bound name replaced by that name. -/
def dealiasN : Name → Name
  | .bound i => .bound i
  | .quote c =>
      match binderIndex (.quote c) with
      | some i => .bound i
      | none => .quote (dealiasP c)

/-- A process with every quotation that denotes a bound name replaced by that name. -/
def dealiasP : Process → Process
  | .zero => .zero
  | .par p q => .par (dealiasP p) (dealiasP q)
  | .send x p => .send (dealiasN x) (dealiasP p)
  | .receive x p => .receive (dealiasN x) (dealiasP p)
  | .drop x => .drop (dealiasN x)

end

mutual

theorem nameEquivalence_dealiasN : ∀ x : Name, NameEquivalence x (dealiasN x)
  | .bound _ => .refl _
  | .quote c => by
      unfold dealiasN
      split
      · rename_i i hit
        exact (nameEquivalence_bound_iff (.quote c) i).mpr hit
      · exact .quote (congruence_dealiasP c)

theorem congruence_dealiasP : ∀ p : Process, Congruence p (dealiasP p)
  | .zero => .refl _
  | .par p q => .par (congruence_dealiasP p) (congruence_dealiasP q)
  | .send x p => .send (nameEquivalence_dealiasN x) (congruence_dealiasP p)
  | .receive x p => .receive (nameEquivalence_dealiasN x) (congruence_dealiasP p)
  | .drop x => .drop (nameEquivalence_dealiasN x)

end

/-- A closed quotation denotes no bound name. -/
theorem binderIndex_literal {code : Process} (h : ScopedProcess 0 code) {i : ℕ} :
    binderIndex (.quote code) ≠ some i := by
  intro hit
  have equiv := (nameEquivalence_bound_iff (.quote code) i).mpr hit
  have sc := (NameEquivalence.scoped_iff equiv 0).mp (.literal h)
  cases sc with
  | bound lt => exact Nat.not_lt_zero _ lt

mutual

theorem dealiasN_sealed : ∀ {d : ℕ} {x : Name}, ScopedName d x → sealedN d (dealiasN x) = true
  | _, _, .bound lt => by simpa [dealiasN, sealedN] using lt
  | _, _, .literal (code := code) h => by
      unfold dealiasN
      split
      · rename_i i hit
        exact absurd hit (binderIndex_literal h)
      · simpa [sealedN] using dealiasP_sealed h
  | _, _, .binderAlias (code := code) (index := index) lt e => by
      have hit : binderIndex (.quote code) = some index := (nameEq_bound_iff _ _).mp e
      unfold dealiasN
      rw [hit]
      simpa [sealedN] using lt

theorem dealiasP_sealed : ∀ {d : ℕ} {p : Process}, ScopedProcess d p → sealedP d (dealiasP p) = true
  | _, _, .zero => rfl
  | _, _, .par h₁ h₂ => by simp [dealiasP, sealedP, dealiasP_sealed h₁, dealiasP_sealed h₂]
  | _, _, .send h₁ h₂ => by simp [dealiasP, sealedP, dealiasN_sealed h₁, dealiasP_sealed h₂]
  | _, _, .receive h₁ h₂ => by simp [dealiasP, sealedP, dealiasN_sealed h₁, dealiasP_sealed h₂]
  | _, _, .drop h => by simp [dealiasP, sealedP, dealiasN_sealed h]

end

/-! ## The paper's substitution respects congruence -/

mutual

theorem Congruence.substitute_body : ∀ {b b' : Process}, Congruence b b' →
    ∀ (q : Process) (d : ℕ), Congruence (substitute q d b) (substitute q d b')
  | _, _, .refl _ => fun _ _ => .refl _
  | _, _, .symm h => fun q d => .symm (Congruence.substitute_body h q d)
  | _, _, .trans h₁ h₂ => fun q d => .trans (Congruence.substitute_body h₁ q d) (Congruence.substitute_body h₂ q d)
  | _, _, .unit p => fun q d => by simpa [substitute] using Congruence.unit (substitute q d p)
  | _, _, .swap a b => fun q d => by simpa [substitute] using Congruence.swap (substitute q d a) (substitute q d b)
  | _, _, .assoc a b c => fun q d => by
      simpa [substitute] using Congruence.assoc (substitute q d a) (substitute q d b) (substitute q d c)
  | _, _, .par h₁ h₂ => fun q d => by
      simpa [substitute] using Congruence.par (Congruence.substitute_body h₁ q d) (Congruence.substitute_body h₂ q d)
  | _, _, .send h₁ h₂ => fun q d => by
      simpa [substitute] using
        Congruence.send (NameEquivalence.bindName_congr h₁ q d) (Congruence.substitute_body h₂ q d)
  | _, _, .receive h₁ h₂ => fun q d => by
      simpa [substitute] using
        Congruence.receive (NameEquivalence.bindName_congr h₁ q d) (Congruence.substitute_body h₂ q (d + 1))
  | _, _, .drop (x := x) (y := y) h => fun q d => by
      have same := h.binderIndex_eq
      simp only [substitute, same]
      split
      · exact .refl _
      · exact .drop h

theorem NameEquivalence.bindName_congr : ∀ {x y : Name}, NameEquivalence x y →
    ∀ (q : Process) (d : ℕ), NameEquivalence (bindName q d x) (bindName q d y)
  | _, _, .refl _ => fun _ _ => .refl _
  | _, _, .symm h => fun q d => .symm (NameEquivalence.bindName_congr h q d)
  | _, _, .trans h₁ h₂ => fun q d =>
      .trans (NameEquivalence.bindName_congr h₁ q d) (NameEquivalence.bindName_congr h₂ q d)
  | _, _, .quote_drop z => fun q d => by
      have same := (NameEquivalence.quote_drop z).binderIndex_eq
      unfold bindName
      rw [same]
      split
      · exact .refl _
      · exact .quote_drop z
  | _, _, .quote (p := p) (q := p') h => fun q d => by
      have same := (NameEquivalence.quote h).binderIndex_eq
      unfold bindName
      rw [same]
      split
      · exact .refl _
      · exact .quote h

end

theorem substitute_payload {q q' : Process} (h : Congruence q q') :
    ∀ (d : ℕ) (b : Process), Congruence (substitute q d b) (substitute q' d b)
  | _, .zero => .refl _
  | d, .par a b => by simpa [substitute] using Congruence.par (substitute_payload h d a) (substitute_payload h d b)
  | d, .send x a => by
      simpa [substitute] using Congruence.send (bindName_payload x d) (substitute_payload h d a)
  | d, .receive x a => by
      simpa [substitute] using Congruence.receive (bindName_payload x d) (substitute_payload h (d + 1) a)
  | d, .drop x => by
      simp only [substitute]
      split
      · exact h
      · exact .refl _
where
  bindName_payload (x : Name) (d : ℕ) : NameEquivalence (bindName q d x) (bindName q' d x) := by
    unfold bindName
    split
    · exact .quote h
    · exact .refl _

/-! ## Every reduction is a COMM of sealed parts in a sealed context -/

theorem scoped_par_inv {d : ℕ} {p q : Process} (h : ScopedProcess d (.par p q)) :
    ScopedProcess d p ∧ ScopedProcess d q := by
  cases h with
  | par a b => exact ⟨a, b⟩

/-- **The sealed redex form of a reduction.** -/
theorem sealed_redex {p q : Process} (step : Reduction p q) (hscope : ScopedProcess 0 p) :
    ∃ x y Q B R, sealedN 0 x = true ∧ sealedN 0 y = true ∧ sealedP 0 Q = true ∧ sealedP 1 B = true ∧
      sealedP 0 R = true ∧ NameEquivalence x y ∧
      Congruence p (.par (.par (.send x Q) (.receive y B)) R) ∧
      Congruence (.par (substitute Q 0 B) R) q := by
  induction step with
  | @comm offered waiting payload body target ho hw hp hb ne sub =>
      refine ⟨dealiasN offered, dealiasN waiting, dealiasP payload, dealiasP body, .zero,
        dealiasN_sealed ho, dealiasN_sealed hw, dealiasP_sealed hp, dealiasP_sealed hb, rfl,
        .trans (.symm (nameEquivalence_dealiasN offered)) (.trans ne (nameEquivalence_dealiasN waiting)),
        .trans (.par (.send (nameEquivalence_dealiasN offered) (congruence_dealiasP payload))
          (.receive (nameEquivalence_dealiasN waiting) (congruence_dealiasP body))) (.symm (.unit _)), ?_⟩
      rw [← Subst.substitute_eq sub]
      exact .trans (.unit _)
        (.trans (substitute_payload (.symm (congruence_dealiasP payload)) 0 _)
          (Congruence.substitute_body (.symm (congruence_dealiasP body)) payload 0))
  | @par p₀ q₀ frame _ ih =>
      obtain ⟨sp₀, sf⟩ := scoped_par_inv hscope
      obtain ⟨x, y, Q, B, R, sx, sy, sQ, sB, sR, ne, c₁, c₂⟩ := ih sp₀
      refine ⟨x, y, Q, B, .par R (dealiasP frame), sx, sy, sQ, sB,
        by simp [sealedP, sR, dealiasP_sealed sf], ne, ?_, ?_⟩
      · exact .trans (.par c₁ (congruence_dealiasP frame)) (.assoc _ _ _)
      · exact .trans (.symm (.assoc _ _ _)) (.par c₂ (.symm (congruence_dealiasP frame)))
  | @equiv p p' q' q c₁ _ c₂ ih =>
      obtain ⟨x, y, Q, B, R, sx, sy, sQ, sB, sR, ne, d₁, d₂⟩ := ih ((Congruence.scoped_iff c₁ 0).mp hscope)
      exact ⟨x, y, Q, B, R, sx, sy, sQ, sB, sR, ne, c₁.trans d₁, d₂.trans c₂⟩

/-! ## Rule applications -/

attribute [local simp] Rule.instance Rule.kinds Premise.kind instKinds instAll substOf inst_pex inst_pbnd
  inst_psym inst_pv scJ neJ subJ stepJ runJ pjd parP sendP recvP absP dropP quoteP nilP holeP givenPat

variable {fr : Frame}

theorem dsub {Q B B₁ R : Tm} (ha : absentOk holeT B = true) (ho : openVal B holeT = some B₁)
    (hs : substVal (commPairsT Q) B₁ = some R) : DerivG fr (subT Q (absT B) R) := by
  have hi : substRule.instance fr [Q, B, B₁, R] =
      some ([givenTm Q, givenTm (absT B)], subT Q (absT B) R) := by
    simp only [commPairsT, dropT, holeT, quoteT] at hs ha ho
    simp [substRule, commPairsP, ha, ho, hs]
    exact ⟨⟨rfl, rfl⟩, rfl⟩
  exact derivG_rule (r := "rho:subst") rfl hi
    (by simp; exact ⟨derivG_given fr Q, derivG_given fr (absT B)⟩)

theorem dcomm {P X Q Y B Rest R P' : Tm} (h₁ : DerivG fr (scT P (parT (parT (sendT X Q) (recvT Y B)) Rest)))
    (h₂ : DerivG fr (neT X Y)) (h₃ : DerivG fr (subT Q (absT B) R)) (h₄ : DerivG fr (scT (parT R Rest) P')) :
    DerivG fr (stepT P P') :=
  derivG_rule (r := "rho:comm") (ru := commRule) rfl (a := [P, X, Q, Y, B, Rest, R, P'])
    (by simp [commRule]; exact ⟨rfl, rfl⟩) (by simp; exact ⟨h₁, h₂, h₃, h₄⟩)

theorem drun_refl {P Q : Tm} (h : DerivG fr (scT P Q)) : DerivG fr (runT P Q) :=
  derivG_rule (r := "rho:run.refl") (ru := runReflRule) rfl (a := [P, Q])
    (by simp [runReflRule]; exact ⟨rfl, rfl⟩) (by simp; exact h)

theorem drun_step {P Q R : Tm} (h₁ : DerivG fr (stepT P Q)) (h₂ : DerivG fr (runT Q R)) :
    DerivG fr (runT P R) :=
  derivG_rule (r := "rho:run.step") (ru := runStepRule) rfl (a := [P, Q, R])
    (by simp [runStepRule]; exact ⟨rfl, rfl⟩) (by simp; exact ⟨h₁, h₂⟩)

/-! ## Completeness of steps and runs -/

/-- **Every reduction between sealed closed processes is a derivable step.** -/
theorem step_complete {p q : Process} (step : Reduction p q) (sp : sealedP 0 p = true)
    (sq : sealedP 0 q = true) : DerivG fr (stepT (procT p) (procT q)) := by
  obtain ⟨x, y, Q, B, R, sx, sy, sQ, sB, sR, ne, c₁, c₂⟩ := sealed_redex step (sealedP_scoped sp)
  obtain ⟨ha, ho, hs⟩ := subst_fires sQ sB
  have sRedex : sealedP 0 (.par (.par (.send x Q) (.receive y B)) R) = true := by
    simp [sealedP, sx, sy, sQ, sB, sR]
  have sResult : sealedP 0 (.par (substitute Q 0 B) R) = true := by
    simp [sealedP, substitute_sealed sQ 0 B sB, sR]
  exact dcomm (sc_complete c₁ sp sRedex) (ne_complete ne sx sy) (dsub ha ho hs)
    (sc_complete c₂ sResult sq)

/-- **Every run between sealed closed processes is a derivable run.** -/
theorem run_complete {p q : Process} (runs : Runs p q) (sp : sealedP 0 p = true)
    (sq : sealedP 0 q = true) : DerivG fr (runT (procT p) (procT q)) := by
  obtain ⟨p'', steps, cong⟩ := runs
  suffices claim : ∀ p₁, Relation.ReflTransGen Reduction p₁ p'' →
      ∀ p₀, Congruence p₀ p₁ → sealedP 0 p₀ = true → DerivG fr (runT (procT p₀) (procT q)) from
    claim p steps p (.refl p) sp
  intro p₁ chain
  induction chain using Relation.ReflTransGen.head_induction_on with
  | refl =>
      intro p₀ c s
      exact drun_refl (sc_complete (c.trans cong) s sq)
  | @head a b red _ ih =>
      intro p₀ c s
      have scopedB : ScopedProcess 0 b :=
        Reduction.preserves_closed_scope (.equiv c red (.refl _)) (sealedP_scoped s)
      have sB := dealiasP_sealed scopedB
      have red' : Reduction p₀ (dealiasP b) := .equiv c red (congruence_dealiasP b)
      exact drun_step (step_complete red' s sB) (ih (dealiasP b) (.symm (congruence_dealiasP b)) sB)

end Mettapedia.Logic.TierZero.Adequacy.Rho
