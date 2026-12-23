module

public import Mettapedia.Logic.TierZero.Adequacy.MegalodonLogicSource.Erasure
public import Mettapedia.Languages.Megalodon.FuelledConversionProfile
public import Mettapedia.Logic.HOL.BetaEtaSubstitution
public import Mettapedia.Logic.HOL.Syntax.ConstantSubstitutionComposition

/-!
# Definitions of the environment

`Checked` collects what the checks of the kernel say about an environment that was built with them: the declared types
are closed, a definition has the declared type, a known proposition is one, and the replacement of defined names by
their definitions comes to an end. The last condition is the only one on the dependence of definitions on each other.

A defined constant has at its types a closed simply typed term as its definition (`Constant.definition`). `expand`
replaces all defined constants, as `deltaNormalize` does in the kernel (`Reads.expand`). A constant and its definition
have the same expansion (`expand_definition`), and convertible terms have convertible expansions (`expand_conv`).
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Logic.TierZero.Adequacy.MegalodonLogicSource
open Mettapedia.Languages.Megalodon MathdataKernel
open Mettapedia.Logic.HOL
open Mettapedia.Logic.HOL.EtaConversion (BetaEtaConv)
open FuelledConversionProfile (delta_mono_succ)

variable {d : Nat} {environment : Environment}

/-- What the kernel has checked about an environment. -/
structure Checked (environment : Environment) : Prop where
  /-- The declared types are closed, with type quantifiers in front only. -/
  types : ClosedTypes environment
  /-- A definition has the declared type. -/
  bodies : ∀ (h : Head) (τ : Tp) (b : Tm), h.type? environment = some τ → h.body? environment = some b →
    inferTerm environment 0 [] b = some τ
  /-- A known proposition is a proposition, with type quantifiers in front only. -/
  known : ∀ (h : Name) (p : Tm), environment.lookupKnown? h = some p → checkProposition environment 0 [] p = true
  /-- The replacement of defined names ends, after as many levels as there are declarations. -/
  unfolds : ∀ t, ∃ t', deltaNormalize environment environment.terms.length t = some t'

/-! ## The definition of a constant at its types -/

namespace Constant

variable {a : Simple d} (c : Constant environment a)

open Classical in
/-- The definition of a constant, read at its types. -/
noncomputable def definition : Option (ClosedTerm (Constant environment) a) :=
  if h : ∃ (r : ClosedTerm (Constant environment) a) (b : Tm), c.head.body? environment = some b ∧
      Reads environment [] (c.types.map some) b r then some h.choose else none

variable {c}

theorem definition_eq {b : Tm} {r : ClosedTerm (Constant environment) a} (body : c.head.body? environment = some b)
    (reads : Reads environment [] (c.types.map some) b r) : c.definition = some r := by
  have h : ∃ (r : ClosedTerm (Constant environment) a) (b : Tm), c.head.body? environment = some b ∧
      Reads environment [] (c.types.map some) b r := ⟨r, b, body, reads⟩
  obtain ⟨b', body', reads'⟩ := h.choose_spec
  obtain rfl : b = b' := Option.some.inj (body.symm.trans body')
  rw [definition, dite_eq_left h, reads'.unique_at reads]

theorem definition_none (body : c.head.body? environment = none) : c.definition = none := by
  rw [definition, dite_eq_right]
  rintro ⟨_, _, found, -⟩
  rw [body] at found
  cases found

/-- In a checked environment every definition has a reading at the types of its constant. -/
theorem exists_definition (checked : Checked environment) (c : Constant environment a) {b : Tm}
    (body : c.head.body? environment = some b) :
    ∃ r : ClosedTerm (Constant environment) a, Reads environment [] (c.types.map some) b r :=
  (exists_reading checked.types (checked.bodies c.head c.type b c.declared body) rfl .nil).2 c.typed

end Constant

/-! ## The replacement of defined constants -/

/-- A constant after `k` levels of replacement of defined constants by their definitions. -/
noncomputable def unfold : Nat → {a : Simple d} → Constant environment a → ClosedTerm (Constant environment) a
  | 0, _, c => .const c
  | k + 1, _, c =>
      match c.definition with
      | none => .const c
      | some r => substConst (fun {_} c => unfold k c) r

theorem unfold_none {a : Simple d} {c : Constant environment a} (h : c.definition = none) : ∀ k, unfold k c = .const c
  | 0 => rfl
  | k + 1 => by simp only [unfold, h]

theorem unfold_some {a : Simple d} {c : Constant environment a} {r : ClosedTerm (Constant environment) a}
    (h : c.definition = some r) (k : Nat) :
    unfold (k + 1) c = substConst (fun {_} c => unfold k c) r := by simp only [unfold, h]

section Delta

variable {k : Nat} {t' : Tm}

private theorem delta_named_none {n : Name} (body : (Head.named n).body? environment = none)
    (h : deltaNormalize environment k (.named n) = some t') : t' = .named n := by
  simp only [Head.body?] at body
  cases found : environment.lookupTerm? n with
  | none => cases k <;> simp [deltaNormalize, found] at h <;> exact h.symm
  | some declaration =>
      obtain ⟨name, type, definition⟩ := declaration
      obtain rfl : definition = none := by simpa [found] using body
      cases k <;> simp [deltaNormalize, found] at h <;> exact h.symm

private theorem delta_named_some {n : Name} {b : Tm} (body : (Head.named n).body? environment = some b)
    (h : deltaNormalize environment k (.named n) = some t') :
    ∃ j, k = j + 1 ∧ deltaNormalize environment j b = some t' := by
  simp only [Head.body?] at body
  cases found : environment.lookupTerm? n with
  | none => simp [found] at body
  | some declaration =>
      obtain ⟨name, type, definition⟩ := declaration
      obtain rfl : definition = some b := by simpa [found] using body
      cases k with
      | zero => simp [deltaNormalize, found] at h
      | succ j => exact ⟨j, rfl, by simpa [deltaNormalize, found] using h⟩

/-- When the constants are replaced as in the kernel, so are the terms. -/
private theorem reads_replaced (constants : ∀ {a : Simple d} (c : Constant environment a) (t' : Tm),
      deltaNormalize environment k c.head.term = some t' → Reads environment [] (c.types.map some) t' (unfold k c))
    {Γ : Ctx (Fin d ⊕ Nat)} {σ : List (Simple d)} {S : Stack d} {t : Tm} {a : Simple d} {s : STerm environment Γ a}
    (h : Reads environment σ S t s) : ∀ {t' : Tm}, deltaNormalize environment k t = some t' →
      Reads environment σ S t' (substConst (fun {_} c => unfold k c) s) := by
  induction h with
  | var v => intro t' e; simp [deltaNormalize] at e; subst e; exact .var v
  | named c h => intro t' e; exact (constants c t' (by rw [h]; exact e)).closed _ _
  | prim c h => intro t' e; exact (constants c t' (by rw [h]; exact e)).closed _ _
  | app _ _ ihf ihu =>
      intro t' e
      simp [deltaNormalize, Option.bind_eq_some_iff] at e
      obtain ⟨_, ef, _, eu, rfl⟩ := e
      exact .app (ihf ef) (ihu eu)
  | lam ht _ ih =>
      intro t' e
      simp [deltaNormalize, Option.bind_eq_some_iff] at e
      obtain ⟨_, e, rfl⟩ := e
      exact .lam ht (ih e)
  | imp _ _ ihp ihq =>
      intro t' e
      simp [deltaNormalize, Option.bind_eq_some_iff] at e
      obtain ⟨_, ep, _, eq, rfl⟩ := e
      exact .imp (ihp ep) (ihq eq)
  | all ht _ ih =>
      intro t' e
      simp [deltaNormalize, Option.bind_eq_some_iff] at e
      obtain ⟨_, e, rfl⟩ := e
      exact .all ht (ih e)
  | typeApp ht _ ih =>
      intro t' e
      simp [deltaNormalize, Option.bind_eq_some_iff] at e
      obtain ⟨_, e, rfl⟩ := e
      exact .typeApp ht (ih e)
  | typeLam _ ih =>
      intro t' e
      simp [deltaNormalize, Option.bind_eq_some_iff] at e
      obtain ⟨_, e, rfl⟩ := e
      exact .typeLam (ih e)

private theorem constant_replaced (checked : Checked environment) : ∀ (k : Nat) {a : Simple d}
    (c : Constant environment a) (t' : Tm), deltaNormalize environment k c.head.term = some t' →
      Reads environment [] (c.types.map some) t' (unfold k c) := by
  intro k
  induction k with
  | zero =>
      intro a c t' e
      cases body : c.head.body? environment with
      | none =>
          rw [unfold_none (Constant.definition_none body)]
          have same : t' = c.head.term := by
            cases h : c.head with
            | named n => rw [h] at body e; exact delta_named_none body e
            | prim i => rw [h] at e; simpa [Head.term, deltaNormalize] using e.symm
          rw [same]
          exact reads_head c
      | some b =>
          cases h : c.head with
          | named n =>
              rw [h] at body e
              obtain ⟨_, e, -⟩ := delta_named_some body e
              cases e
          | prim i => rw [h] at body; cases body
  | succ k ih =>
      intro a c t' e
      cases body : c.head.body? environment with
      | none =>
          rw [unfold_none (Constant.definition_none body)]
          have same : t' = c.head.term := by
            cases h : c.head with
            | named n => rw [h] at body e; exact delta_named_none body e
            | prim i => rw [h] at e; simpa [Head.term, deltaNormalize] using e.symm
          rw [same]
          exact reads_head c
      | some b =>
          obtain ⟨r, hr⟩ := Constant.exists_definition checked c body
          rw [unfold_some (Constant.definition_eq body hr)]
          cases h : c.head with
          | named n =>
              rw [h] at body e
              obtain ⟨_, same, e⟩ := delta_named_some body e
              cases same
              exact reads_replaced (fun c t' => ih c t') hr e
          | prim i => rw [h] at body; cases body

/-- The kernel's replacement of defined names, on readings. -/
theorem Reads.replaced (checked : Checked environment) {Γ : Ctx (Fin d ⊕ Nat)} {σ : List (Simple d)} {S : Stack d}
    {t : Tm} {a : Simple d} {s : STerm environment Γ a} (h : Reads environment σ S t s)
    (e : deltaNormalize environment k t = some t') :
    Reads environment σ S t' (substConst (fun {_} c => unfold k c) s) :=
  reads_replaced (constant_replaced checked k) h e

end Delta

/-! ## Expansion -/

/-- The term with all defined constants replaced. -/
noncomputable def expand {Γ : Ctx (Fin d ⊕ Nat)} {a : Simple d} (s : STerm environment Γ a) : STerm environment Γ a :=
  substConst (fun {_} c => unfold environment.terms.length c) s

theorem Reads.expand (checked : Checked environment) {Γ : Ctx (Fin d ⊕ Nat)} {σ : List (Simple d)} {S : Stack d}
    {t t' : Tm} {a : Simple d} {s : STerm environment Γ a} {k : Nat} (h : Reads environment σ S t s)
    (e : deltaNormalize environment k t = some t') : Reads environment σ S t' (expand s) := by
  obtain ⟨t'', e'⟩ := checked.unfolds t
  have more : ∀ {m n : Nat} {t' : Tm}, m ≤ n → deltaNormalize environment m t = some t' →
      deltaNormalize environment n t = some t' := by
    intro m n t' le e
    induction le with
    | refl => exact e
    | step _ ih => exact delta_mono_succ environment _ _ _ ih
  obtain rfl : t' = t'' := by
    rcases Nat.le_total k environment.terms.length with le | le
    · exact Option.some.inj ((more le e).symm.trans e')
    · exact Option.some.inj (e.symm.trans (more le e'))
  exact h.replaced checked e'

/-- One more level of replacement changes nothing. -/
theorem unfold_last (checked : Checked environment) {a : Simple d} (c : Constant environment a) :
    unfold (environment.terms.length + 1) c = unfold environment.terms.length c := by
  obtain ⟨t', e⟩ := checked.unfolds c.head.term
  have reads := reads_head (σ := []) (Γ := []) c
  have one := reads.replaced checked e
  have two := reads.replaced checked (delta_mono_succ environment _ _ _ e)
  exact two.unique_at one

/-- **A constant and its definition have the same expansion.** -/
theorem expand_definition (checked : Checked environment) {a : Simple d} {c : Constant environment a} {b : Tm}
    {r : ClosedTerm (Constant environment) a} (body : c.head.body? environment = some b)
    (reads : Reads environment [] (c.types.map some) b r) (Γ : Ctx (Fin d ⊕ Nat)) :
    expand (.const c : STerm environment Γ a) = expand (weakenCtx Γ r) := by
  rw [expand, expand, substConst_weakenCtx, ← unfold_some (Constant.definition_eq body reads), unfold_last checked]
  rfl

private theorem expand_unfold (checked : Checked environment) : ∀ (k : Nat) {a : Simple d} (c : Constant environment a),
    substConst (fun {_} c => unfold environment.terms.length c) (unfold k c) = unfold environment.terms.length c := by
  intro k
  induction k with
  | zero => exact fun _ => rfl
  | succ k ih =>
      intro a c
      cases h : c.definition with
      | none => rw [unfold_none h]; rfl
      | some r =>
          rw [unfold_some h, substConst_comp, substConst_ext (fun c => ih c), ← unfold_some h, unfold_last checked]

/-- An expanded term has nothing left to replace. -/
theorem expand_expand (checked : Checked environment) {Γ : Ctx (Fin d ⊕ Nat)} {a : Simple d}
    (s : STerm environment Γ a) : expand (expand s) = expand s := by
  rw [expand, expand, substConst_comp]
  exact substConst_ext (fun c => expand_unfold checked _ c) s

theorem expand_weaken {Γ : Ctx (Fin d ⊕ Nat)} {a : Simple d} (b : Simple d) (s : STerm environment Γ a) :
    expand (weaken (σ := b) s) = weaken (expand s) := substConst_weaken _ s

theorem expand_instantiate {Γ : Ctx (Fin d ⊕ Nat)} {a b : Simple d} (u : STerm environment Γ a)
    (s : STerm environment (a :: Γ) b) : expand (instantiate u s) = instantiate (expand u) (expand s) :=
  substConst_instantiate _ u s

/-! ## Conversion -/

section
variable {Δ : Ctx (Fin d ⊕ Nat)} {a : Simple d}

private theorem expand_beta {s s' : STerm environment Δ a} (step : ContextualTrinity.BetaStep s s') :
    BetaEtaConv (expand s) (expand s') := by
  induction step with
  | beta body argument =>
      rw [expand_instantiate]
      exact BetaEtaSubstitution.beta (expand body) (expand argument)
  | appFun _ _ ih => exact BetaEtaSubstitution.app_congr ih (.refl _)
  | appArg _ _ ih => exact BetaEtaSubstitution.app_congr (.refl _) ih
  | lam _ ih => exact BetaEtaSubstitution.lam_congr ih
  | andLeft _ _ ih => exact BetaEtaSubstitution.and_congr ih (.refl _)
  | andRight _ _ ih => exact BetaEtaSubstitution.and_congr (.refl _) ih
  | orLeft _ _ ih => exact BetaEtaSubstitution.or_congr ih (.refl _)
  | orRight _ _ ih => exact BetaEtaSubstitution.or_congr (.refl _) ih
  | impLeft _ _ ih => exact BetaEtaSubstitution.imp_congr ih (.refl _)
  | impRight _ _ ih => exact BetaEtaSubstitution.imp_congr (.refl _) ih
  | not _ ih => exact BetaEtaSubstitution.not_congr ih
  | eqLeft _ _ ih => exact BetaEtaSubstitution.eq_congr ih (.refl _)
  | eqRight _ _ ih => exact BetaEtaSubstitution.eq_congr (.refl _) ih
  | all _ ih => exact BetaEtaSubstitution.all_congr ih
  | ex _ ih => exact BetaEtaSubstitution.ex_congr ih

private theorem expand_eta {s s' : STerm environment Δ a} (step : EtaConversion.EtaStep s s') :
    BetaEtaConv (expand s) (expand s') := by
  induction step with
  | eta function =>
      have contracted := EtaConversion.eta_betaEtaConv (expand function)
      rw [← expand_weaken] at contracted
      exact contracted
  | appFun _ _ ih => exact BetaEtaSubstitution.app_congr ih (.refl _)
  | appArg _ _ ih => exact BetaEtaSubstitution.app_congr (.refl _) ih
  | lam _ ih => exact BetaEtaSubstitution.lam_congr ih
  | andLeft _ _ ih => exact BetaEtaSubstitution.and_congr ih (.refl _)
  | andRight _ _ ih => exact BetaEtaSubstitution.and_congr (.refl _) ih
  | orLeft _ _ ih => exact BetaEtaSubstitution.or_congr ih (.refl _)
  | orRight _ _ ih => exact BetaEtaSubstitution.or_congr (.refl _) ih
  | impLeft _ _ ih => exact BetaEtaSubstitution.imp_congr ih (.refl _)
  | impRight _ _ ih => exact BetaEtaSubstitution.imp_congr (.refl _) ih
  | not _ ih => exact BetaEtaSubstitution.not_congr ih
  | eqLeft _ _ ih => exact BetaEtaSubstitution.eq_congr ih (.refl _)
  | eqRight _ _ ih => exact BetaEtaSubstitution.eq_congr (.refl _) ih
  | all _ ih => exact BetaEtaSubstitution.all_congr ih
  | ex _ ih => exact BetaEtaSubstitution.ex_congr ih

/-- Convertible terms remain so when all defined constants are replaced. -/
theorem expand_conv {s s' : STerm environment Δ a} (h : BetaEtaConv s s') : BetaEtaConv (expand s) (expand s') := by
  induction h with
  | rel _ _ step =>
      rcases step with ⟨⟨step⟩⟩ | step
      · exact expand_beta step
      · exact expand_eta step
  | refl => exact .refl _
  | symm _ _ _ ih => exact .symm _ _ ih
  | trans _ _ _ _ _ one two => exact .trans _ _ _ one two
end

end Mettapedia.Logic.TierZero.Adequacy.MegalodonLogicSource
