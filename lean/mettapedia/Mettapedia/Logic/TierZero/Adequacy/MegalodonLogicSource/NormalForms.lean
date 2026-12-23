module

public import Mettapedia.Logic.TierZero.Adequacy.MegalodonLogicSource.Definitions
public import Mettapedia.Logic.TierZero.Adequacy.MegalodonLogicSource.Passes

/-!
# Normal forms

Simply typed terms have no infinite sequences of beta and eta steps. So the passes of the kernel's normalizer come to
an end on every term that has a reading (`normalizes_of_pass`), with a term that a further pass leaves as it is. Such
a term is written as `erase` writes its reading (`Reads.erased`): every type abstraction has been applied or
contracted, and every constant stands in front of its types. Its reading is a beta-eta normal form (`Erased.normal`).

So `normal s`, the beta-eta normal form of `s` with all defined constants replaced, is what the kernel computes:
from some bound on, `normalize` returns the term for `normal s` (`Reads.normalizes`).
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Logic.TierZero.Adequacy.MegalodonLogicSource
open Mettapedia.Languages.Megalodon MathdataKernel
open Mettapedia.Logic.HOL
open Mettapedia.Logic.HOL.EtaConversion (BetaEtaStep BetaEtaConv)
open Mettapedia.Logic.Relation (IsNormal)
open BetaEtaConfluence (varIdx)
open FuelledConversionProfile (delta_mono_succ beta_mono_succ)

variable {d : Nat} {environment : Environment}

/-! ## The passes end -/

section Iteration

variable {Γ : Ctx (Fin d ⊕ Nat)} {a : Simple d} {R : Tm → STerm environment Γ a → Prop}

theorem normalizes_of_pass
    (pass : ∀ {t s}, R t s → ∃ s', R (Tm.normalizeOne t).1 s' ∧
      Moves s s' (lams t) (lams (Tm.normalizeOne t).1) (Tm.normalizeOne t).2)
    {t : Tm} {s : STerm environment Γ a} (h : R t s) :
    ∃ fuel t' s', Tm.normalize fuel t = some t' ∧ R t' s' ∧ Many s s' ∧ (Tm.normalizeOne t').2 = true := by
  have accessible := Mettapedia.Logic.Relation.accessible_transitiveClosure
    (BetaEtaNormalization.stronglyNormalizing s)
  induction accessible generalizing t with
  | intro s _ ih =>
      generalize size : lams t = n
      induction n using Nat.strong_induction_on generalizing t with
      | _ n inner =>
          obtain ⟨s', hs, moved⟩ := pass h
          cases stable : (Tm.normalizeOne t).2 with
          | true =>
              refine ⟨0, (Tm.normalizeOne t).1, s', by simp [Tm.normalize, stable], hs, moved.many, ?_⟩
              rw [pass_stable stable]
              exact stable
          | false =>
              rcases moved with some | ⟨rfl, less⟩
              · obtain ⟨fuel, t', s'', e, h', steps, final⟩ := ih s' (Relation.transGen_swap.mpr some) hs
                exact ⟨fuel + 1, t', s'', by simp [Tm.normalize, stable, e], h',
                  some.to_reflTransGen.trans steps, final⟩
              · obtain ⟨fuel, t', s'', e, h', steps, final⟩ :=
                  inner _ (by simp only [stable, Bool.false_eq_true, ite_false] at less; omega) hs rfl
                exact ⟨fuel + 1, t', s'', by simp [Tm.normalize, stable, e], h', steps, final⟩

theorem follows_of_pass
    (pass : ∀ {t s}, R t s → ∃ s', R (Tm.normalizeOne t).1 s' ∧
      Moves s s' (lams t) (lams (Tm.normalizeOne t).1) (Tm.normalizeOne t).2)
    {fuel : Nat} : ∀ {t t' : Tm} {s : STerm environment Γ a}, Tm.normalize fuel t = some t' → R t s →
      ∃ s', R t' s' ∧ Many s s' ∧ (Tm.normalizeOne t').2 = true := by
  have last : ∀ {t : Tm} {s : STerm environment Γ a}, (Tm.normalizeOne t).2 = true → R t s →
      ∃ s', R (Tm.normalizeOne t).1 s' ∧ Many s s' ∧ (Tm.normalizeOne (Tm.normalizeOne t).1).2 = true := by
    intro t s stable h
    obtain ⟨s', hs, moved⟩ := pass h
    exact ⟨s', hs, moved.many, by rw [pass_stable stable]; exact stable⟩
  induction fuel with
  | zero =>
      intro t t' s e h
      simp only [Tm.normalize] at e
      split at e
      · rename_i stable
        cases e
        exact last stable h
      · cases e
  | succ fuel ih =>
      intro t t' s e h
      simp only [Tm.normalize] at e
      split at e
      · rename_i stable
        cases e
        exact last stable h
      · obtain ⟨s', hs, moved⟩ := pass h
        obtain ⟨s'', hs', steps, final⟩ := ih e hs
        exact ⟨s'', hs', moved.many.trans steps, final⟩

end Iteration

/-! ## Stable terms -/

section Stable

variable {f u p q b : Tm} {τ : Tp}

private theorem stable_app (h : (Tm.normalizeOne (.app f u)).2 = true) :
    (Tm.normalizeOne f).2 = true ∧ (Tm.normalizeOne u).2 = true ∧ ∀ τ b, f ≠ .lam τ b := by
  simp only [Tm.normalizeOne] at h
  split at h
  · cases h
  · rename_i other
    rw [Bool.and_eq_true] at h
    exact ⟨h.1, h.2, fun τ b e => other τ b (by rw [pass_stable h.1, e])⟩

private theorem stable_lam (h : (Tm.normalizeOne (.lam τ b)).2 = true) :
    (Tm.normalizeOne b).2 = true ∧ ∀ f, b = .app f (.db 0) → Tm.dropAt? 0 f = none := by
  simp only [Tm.normalizeOne] at h
  split at h
  · rename_i function same
    split at h
    · cases h
    · rename_i kept
      refine ⟨h, fun f e => ?_⟩
      rw [pass_stable h, e] at same
      cases same
      exact kept
  · rename_i other
    exact ⟨h, fun f e => (other f (by rw [pass_stable h, e])).elim⟩

private theorem stable_typeApp (h : (Tm.normalizeOne (.typeApp f τ)).2 = true) :
    (Tm.normalizeOne f).2 = true ∧ ∀ b, f ≠ .typeLam b := by
  simp only [Tm.normalizeOne] at h
  split at h
  · cases h
  · rename_i other
    exact ⟨h, fun b e => other b (by rw [pass_stable h, e])⟩

private theorem stable_imp (h : (Tm.normalizeOne (.imp p q)).2 = true) :
    (Tm.normalizeOne p).2 = true ∧ (Tm.normalizeOne q).2 = true := by
  simpa [Tm.normalizeOne] using h

end Stable

/-- A constant in front of the first of its types; the others are still to come. -/
def Partial (environment : Environment) {Γ : Ctx (Fin d ⊕ Nat)} (σ : List (Simple d)) (S : Stack d) (t : Tm)
    {a : Simple d} (s : STerm environment Γ a) : Prop :=
  ∃ (c : Constant environment a) (τs : List Tp) (us ts : List (Simple d)), t = typeApps c.head.term τs ∧
    S = ts.map some ∧ List.Forall₂ (TypeAt σ []) τs us ∧ c.types = us ++ ts ∧ s = .const c

theorem Partial.erased {Γ : Ctx (Fin d ⊕ Nat)} {σ : List (Simple d)} {t : Tm} {a : Simple d}
    {s : STerm environment Γ a} (h : Partial environment σ [] t s) : Erased environment σ t s := by
  obtain ⟨c, τs, us, ts, rfl, e, types, all, rfl⟩ := h
  obtain rfl : ts = [] := List.map_eq_nil_iff.mp e.symm
  exact .const c (by rw [all, List.append_nil]; exact types)

private theorem Reads.settled {Γ : Ctx (Fin d ⊕ Nat)} {σ : List (Simple d)} {S : Stack d} {t : Tm} {a : Simple d}
    {s : STerm environment Γ a} (h : Reads environment σ S t s) : (Tm.normalizeOne t).2 = true →
      (S = [] → Erased environment σ t s) ∧ ((∀ τ b, t ≠ .lam τ b) → (∀ b, t ≠ .typeLam b) →
        S = [] ∨ Partial environment σ S t s) := by
  have head : ∀ {Γ : Ctx (Fin d ⊕ Nat)} {σ : List (Simple d)} {a : Simple d} (c : Constant environment a),
      Partial environment σ (c.types.map some) c.head.term (.const c : STerm environment Γ a) :=
    fun c => ⟨c, [], [], c.types, rfl, rfl, .nil, rfl, rfl⟩
  induction h with
  | var v => exact fun _ => ⟨fun _ => .var v, fun _ _ => Or.inl rfl⟩
  | @named Γ' σ _ n c h =>
      intro _
      have here : Partial environment σ (c.types.map some) (.named n) (.const c : STerm environment Γ' _) := by
        simpa only [h, Head.term] using head c
      exact ⟨fun e => (e ▸ here).erased, fun _ _ => Or.inr here⟩
  | @prim Γ' σ _ i c h =>
      intro _
      have here : Partial environment σ (c.types.map some) (.prim i) (.const c : STerm environment Γ' _) := by
        simpa only [h, Head.term] using head c
      exact ⟨fun e => (e ▸ here).erased, fun _ _ => Or.inr here⟩
  | @app _ σ S f u _ _ s r hf hu ihf ihu =>
      intro stable
      obtain ⟨stableF, stableU, other⟩ := stable_app stable
      have none : S = [] := by
        rcases (ihf stableF).2 other (fun b e => by
          subst e
          obtain ⟨_, _, e, -⟩ := hf.typeLam_inv
          exact push_ne_some e) with e | ⟨_, _, _, _, -, e, -⟩
        · exact push_eq_nil e
        · exact push_eq_types e
      subst none
      exact ⟨fun _ => .app ((ihf stableF).1 rfl) ((ihu stableU).1 rfl), fun _ _ => Or.inl rfl⟩
  | lam ht _ ih =>
      intro stable
      refine ⟨fun e => .lam ht ((ih (stable_lam stable).1).1 (push_eq_nil e)), fun h _ => (h _ _ rfl).elim⟩
  | imp _ _ ihp ihq =>
      intro stable
      exact ⟨fun _ => .imp ((ihp (stable_imp stable).1).1 rfl) ((ihq (stable_imp stable).2).1 rfl),
        fun _ _ => Or.inl rfl⟩
  | all ht _ ih =>
      intro stable
      exact ⟨fun _ => .all ht ((ih stable).1 rfl), fun _ _ => Or.inl rfl⟩
  | @typeApp _ σ S f τ b _ s ht hf ih =>
      intro stable
      obtain ⟨stableF, other⟩ := stable_typeApp stable
      have here : Partial environment σ S (.typeApp f τ) s := by
        rcases (ih stableF).2 (fun τ b e => by
          subst e
          obtain ⟨_, _, _, _, e, -⟩ := hf.lam_inv
          exact push_ne_some e.symm) other with e | ⟨c, τs, us, ts, rfl, e, types, all, rfl⟩
        · cases e
        · cases ts with
          | nil => cases e
          | cons b' ts =>
              obtain ⟨same, rfl⟩ := List.cons.inj e
              obtain rfl := Option.some.inj same
              refine ⟨c, τs ++ [τ], us ++ [b], ts, ?_, rfl, List.rel_append types (.cons ht .nil), ?_, rfl⟩
              · exact (List.foldl_append (f := Tm.typeApp) (b := c.head.term) (l := τs) (l' := [τ])).symm
              · rw [all, List.append_assoc, List.singleton_append]
      exact ⟨fun e => (e ▸ here).erased, fun _ _ => Or.inr here⟩
  | typeLam _ ih =>
      intro _
      exact ⟨fun e => (List.cons_ne_nil _ _ e).elim, fun _ h => (h _ rfl).elim⟩

/-- **A stable term is written as its reading.** -/
theorem Reads.erased {Γ : Ctx (Fin d ⊕ Nat)} {σ : List (Simple d)} {t : Tm} {a : Simple d}
    {s : STerm environment Γ a} (h : Reads environment σ [] t s) (stable : (Tm.normalizeOne t).2 = true) :
    Erased environment σ t s := (h.settled stable).1 rfl

private theorem dropAt?_typeApps (c : Nat) (τs : List Tp) : ∀ {f f' : Tm}, Tm.dropAt? c f = some f' →
    Tm.dropAt? c (typeApps f τs) = some (typeApps f' τs) := by
  induction τs with
  | nil => exact fun h => h
  | cons τ _ ih => exact fun h => ih (by simp [Tm.dropAt?, h])

/-- A variable that the reading does not contain does not occur in the term. -/
private theorem droppable {Γ : Ctx (Fin d ⊕ Nat)} {a : Simple d} (s : STerm environment Γ a) :
    ∀ {Δ : Ctx (Fin d ⊕ Nat)} {ρ : Rename (Fin d ⊕ Nat) Γ Δ} {c : Nat} {σ : List (Simple d)} {t : Tm},
      Misses c ρ → Erased environment σ t (HOL.rename ρ s) → ∃ t', Tm.dropAt? c t = some t' := by
  induction s with
  | var v =>
      intro Δ ρ c σ t misses h
      have moved := misses.shifts _ v
      cases h
      simp only [Tm.dropAt?, moved]
      by_cases lt : varIdx v < c
      · simp [lt]
      · simp [lt, show ¬ varIdx v + 1 < c by omega, show ¬ varIdx v + 1 = c by omega]
  | const constant =>
      intro _ _ _ _ _ _ h
      cases h
      exact ⟨_, dropAt?_typeApps _ _ (f' := constant.head.term) (by cases constant.head <;> rfl)⟩
  | app _ _ ihf ihu =>
      intro _ _ _ _ _ misses h
      cases h with
      | app hf hu =>
          obtain ⟨_, ef⟩ := ihf misses hf
          obtain ⟨_, eu⟩ := ihu misses hu
          exact ⟨_, by simp only [Tm.dropAt?, ef, eu]; rfl⟩
  | lam _ ih =>
      intro _ _ _ _ _ misses h
      cases h with
      | lam _ h =>
          obtain ⟨_, e⟩ := ih (misses.lift _) h
          exact ⟨_, by simp only [Tm.dropAt?, e]; rfl⟩
  | imp _ _ ihp ihq =>
      intro _ _ _ _ _ misses h
      cases h with
      | imp hp hq =>
          obtain ⟨_, ep⟩ := ihp misses hp
          obtain ⟨_, eq⟩ := ihq misses hq
          exact ⟨_, by simp only [Tm.dropAt?, ep, eq]; rfl⟩
  | all _ ih =>
      intro _ _ _ _ _ misses h
      cases h with
      | all _ h =>
          obtain ⟨_, e⟩ := ih (misses.lift _) h
          exact ⟨_, by simp only [Tm.dropAt?, e]; rfl⟩
  | top | bot | and | or | not | eq | ex => intro _ _ _ _ _ _ h; cases h

/-- **The reading of a stable term is a normal form.** -/
theorem Erased.normal {Γ : Ctx (Fin d ⊕ Nat)} {σ : List (Simple d)} {t : Tm} {a : Simple d}
    {s : STerm environment Γ a} (h : Erased environment σ t s) :
    (Tm.normalizeOne t).2 = true → IsNormal BetaEtaStep s := by
  induction h with
  | var v => exact fun _ => BetaEtaConfluence.variable_normal v
  | const c =>
      rintro _ target (⟨⟨step⟩⟩ | step) <;> cases step
  | app hf _ ihf ihu =>
      intro stable
      obtain ⟨stableF, stableU, other⟩ := stable_app stable
      refine BetaEtaNormalForms.app_normal (ihf stableF) (ihu stableU) ?_
      cases hf with
      | lam => exact (other _ _ rfl).elim
      | _ => trivial
  | lam ht h ih =>
      intro stable
      obtain ⟨stableB, kept⟩ := stable_lam stable
      rintro target (⟨⟨step⟩⟩ | step)
      · cases step with
        | lam step => exact ih stableB _ (Or.inl ⟨step⟩)
      · cases step with
        | lam step => exact ih stableB _ (Or.inr step)
        | eta f =>
            cases h with
            | app hf hu =>
                cases hu
                obtain ⟨_, e⟩ := droppable _ (misses_weaken _ _)
                  (show Erased environment _ _ (HOL.rename Rename.weaken _) from hf)
                rw [kept _ rfl] at e
                cases e
  | imp _ _ ihp ihq =>
      exact fun stable => BetaEtaNormalForms.imp_normal (ihp (stable_imp stable).1) (ihq (stable_imp stable).2)
  | all _ _ ih => exact fun stable => BetaEtaNormalForms.all_normal (ih stable)

/-! ## The normal form of a simply typed term -/

section Normal

variable {Γ : Ctx (Fin d ⊕ Nat)} {a b : Simple d}

theorem exists_normal (s : STerm environment Γ a) : ∃ s', Many s s' ∧ IsNormal BetaEtaStep s' :=
  Mettapedia.Logic.Relation.exists_normalForm_of_acc (BetaEtaNormalization.stronglyNormalizing s)

/-- The beta-eta normal form, with all defined constants replaced by their definitions. -/
noncomputable def normal (s : STerm environment Γ a) : STerm environment Γ a := (exists_normal (expand s)).choose

theorem normal_many (s : STerm environment Γ a) : Many (expand s) (normal s) := (exists_normal (expand s)).choose_spec.1

theorem normal_final (s : STerm environment Γ a) : IsNormal BetaEtaStep (normal s) :=
  (exists_normal (expand s)).choose_spec.2

theorem conv_of_many {s s' : STerm environment Γ a} (h : Many s s') : BetaEtaConv s s' := by
  induction h with
  | refl => exact .refl _
  | tail _ step ih => exact .trans _ _ _ ih (.rel _ _ step)

theorem normal_conv (s : STerm environment Γ a) : BetaEtaConv (expand s) (normal s) := conv_of_many (normal_many s)

theorem normal_unique {s s' : STerm environment Γ a} (conv : BetaEtaConv (expand s) s')
    (final : IsNormal BetaEtaStep s') : normal s = s' :=
  BetaEtaConfluence.normal_eq_of_convertible (normal_final s) final (.trans _ _ _ (.symm _ _ (normal_conv s)) conv)

theorem normal_eq {s s' : STerm environment Γ a} (conv : BetaEtaConv (expand s) (expand s')) : normal s = normal s' :=
  normal_unique (.trans _ _ _ conv (normal_conv s')) (normal_final s')

theorem expand_normal (checked : Checked environment) (s : STerm environment Γ a) :
    BetaEtaConv (expand (normal s)) (expand s) := by
  have conv := expand_conv (normal_conv s)
  rw [expand_expand checked] at conv
  exact .symm _ _ conv

end Normal

/-! ## The kernel computes the normal form -/

theorem delta_mono {t t' : Tm} {m n : Nat} (le : m ≤ n) (e : deltaNormalize environment m t = some t') :
    deltaNormalize environment n t = some t' := by
  induction le with
  | refl => exact e
  | step _ ih => exact delta_mono_succ environment _ _ _ ih

theorem beta_mono {t t' : Tm} {m n : Nat} (le : m ≤ n) (e : Tm.normalize m t = some t') :
    Tm.normalize n t = some t' := by
  induction le with
  | refl => exact e
  | step _ ih => exact beta_mono_succ _ _ _ ih

/-- **From some bound on the kernel computes the normal form**, and writes it as `erase` does. -/
theorem Reads.normalizes (checked : Checked environment) {Γ : Ctx (Fin d ⊕ Nat)} {σ : List (Simple d)} {t : Tm}
    {a : Simple d} {s : STerm environment Γ a} (h : Reads environment σ [] t s) :
    ∃ fuel t', (∀ more, fuel ≤ more → MathdataKernel.normalize environment more t = some t') ∧
      Erased environment σ t' (MegalodonLogicSource.normal s) := by
  obtain ⟨t₁, unfolded⟩ := checked.unfolds t
  obtain ⟨fuel, t', s', e, hs, steps, stable⟩ :=
    normalizes_of_pass (R := fun t s => Reads environment σ [] t s) (fun h => h.pass) (h.expand checked unfolded)
  have written := hs.erased stable
  refine ⟨max environment.terms.length fuel, t', fun more le => ?_, ?_⟩
  · simp only [MathdataKernel.normalize, delta_mono (Nat.le_trans (Nat.le_max_left _ _) le) unfolded]
    exact beta_mono (Nat.le_trans (Nat.le_max_right _ _) le) e
  · rwa [normal_unique (conv_of_many steps) (written.normal stable)]

end Mettapedia.Logic.TierZero.Adequacy.MegalodonLogicSource
