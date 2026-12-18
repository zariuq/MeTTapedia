module

public import Mettapedia.Languages.MeTTa.PrimeComparisons.Atlas.LedgerTypedReindexing

/-!
# Patterned substitutions are injective on terms

A substitution is *patterned* when distinct variables go to distinct terms, and each variable goes
either to a variable or to a pair of variables whose first component is no variable's image
(`Patterned`).  Injective renamings are patterned (`patterned_renSub`), and so is a substitution
that sends a variable to a pair of fresh variables (`pairing_patterned`).

* **Patterned substitutions are injective on terms** (`Patterned.subst_injective`): reading a term back
  through the substitution (`decode`) recovers it (`Patterned.decode_subst`).  Lifting under a binder
  keeps a substitution patterned (`Patterned.lift`).
* **The two conditions for the ledger service are independent** (`conditions_independent`,
  `typed_conditions_independent`): the identification of two variables keeps every variable apart from
  pairs but is not injective; the pairing is injective on every term but sends a variable to a pair.
  So the pairing never aliases, on any ledger (`pairing_reflects_membership`,
  `pairing_withdraw_commutes`), and its failure is the key the read extracts alone
  (`pairing_fails_only_by_pairs`).
-/

@[expose] public section

set_option autoImplicit false

open Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId
open Mettapedia.GSLT.Dynamics.ContextualEffectHandlers

namespace Mettapedia.Languages.MeTTa.PrimeComparisons.Atlas.PatternedSubstitution

open Presentation Presentation.ScopedComputation Presentation.ScopedComputation.NativeExamples
open LedgerService LedgerReindexing LedgerTypedReindexing

/-! ## Patterned substitutions -/

section General

variable {H : Type}

/-- A target variable that is the image of a source variable. -/
def VarImage {n m : ℕ} (σ : Sub H n m) (a : Fin m) : Prop :=
  ∃ index, σ index = .var a

/-- Distinct variables go to distinct terms, and each variable goes to a variable or to a pair of
variables whose first component is no variable's image. -/
structure Patterned {n m : ℕ} (σ : Sub H n m) : Prop where
  injective : Function.Injective σ
  shape : ∀ index, (∃ a, σ index = .var a) ∨
    ∃ a b, σ index = .pair (.var a) (.var b) ∧ ¬ VarImage σ a

/-- A substituted term is a variable only at a variable. -/
theorem subst_eq_var {n m : ℕ} {σ : Sub H n m} {term : Tm H n} {a : Fin m}
    (same : subst σ term = .var a) : ∃ index, term = .var index ∧ σ index = .var a := by
  cases term with
  | var index => exact ⟨index, rfl, same⟩
  | _ => simp [subst] at same

/-- **Lifting under a binder keeps a substitution patterned.** -/
theorem Patterned.lift {n m : ℕ} {σ : Sub H n m} (patterned : Patterned σ) :
    Patterned (liftSub σ) := by
  have wkInjective : Function.Injective (rename (Head := H) (wk : Ren m (m + 1))) :=
    rename_injective (Fin.succ_injective m)
  have notZero : ∀ index, rename wk (σ index) ≠ (.var 0 : Tm H (m + 1)) := by
    intro index same
    rcases patterned.shape index with ⟨a, image⟩ | ⟨a, b, image, _⟩
    · rw [image] at same
      simp [rename, wk] at same
    · rw [image] at same
      simp [rename] at same
  constructor
  · intro first second same
    cases first using Fin.cases with
    | zero =>
        cases second using Fin.cases with
        | zero => rfl
        | succ second =>
            have image : rename wk (σ second) = (.var 0 : Tm H (m + 1)) := same.symm
            exact absurd image (notZero second)
    | succ first =>
        cases second using Fin.cases with
        | zero =>
            have image : rename wk (σ first) = (.var 0 : Tm H (m + 1)) := same
            exact absurd image (notZero first)
        | succ second =>
            have image : rename wk (σ first) = rename wk (σ second) := same
            exact congrArg Fin.succ (patterned.injective (wkInjective image))
  · intro index
    cases index using Fin.cases with
    | zero => exact .inl ⟨0, rfl⟩
    | succ index =>
        rcases patterned.shape index with ⟨a, image⟩ | ⟨a, b, image, fresh⟩
        · refine .inl ⟨a.succ, ?_⟩
          show rename wk (σ index) = _
          rw [image]
          rfl
        · refine .inr ⟨a.succ, b.succ, ?_, ?_⟩
          · show rename wk (σ index) = _
            rw [image]
            rfl
          · rintro ⟨other, otherImage⟩
            cases other using Fin.cases with
            | zero =>
                have image : (.var 0 : Tm H (m + 1)) = .var a.succ := otherImage
                exact Fin.succ_ne_zero a (Tm.var.inj image).symm
            | succ other =>
                have image : rename wk (σ other) = rename wk (.var a) := otherImage
                exact fresh ⟨other, wkInjective image⟩

open Classical in
/-- Read a term back through a substitution: a variable or a pair that is the image of a source
variable becomes that variable; everything else is read back componentwise, under a binder through
the lifted substitution. -/
noncomputable def decode : {n m : ℕ} → Sub H n m → Tm H m → Tm H n
  | _, _, σ, .var a =>
      if found : ∃ index, σ index = .var a then .var found.choose else .lam (.var 0)
  | _, _, σ, .pair first second =>
      if found : ∃ index, σ index = .pair first second then .var found.choose
      else .pair (decode σ first) (decode σ second)
  | _, _, _, .const name => .const name
  | _, _, _, .head h => .head h
  | _, _, σ, .pi A B => .pi (decode σ A) (decode (liftSub σ) B)
  | _, _, σ, .sigma A B => .sigma (decode σ A) (decode (liftSub σ) B)
  | _, _, σ, .id A a b => .id (decode σ A) (decode σ a) (decode σ b)
  | _, _, σ, .lam body => .lam (decode (liftSub σ) body)
  | _, _, σ, .app f a => .app (decode σ f) (decode σ a)
  | _, _, σ, .fst p => .fst (decode σ p)
  | _, _, σ, .snd p => .snd (decode σ p)
  | _, _, σ, .refl a => .refl (decode σ a)

/-- **Reading back recovers every term** through a patterned substitution. -/
theorem Patterned.decode_subst {n : ℕ} (term : Tm H n) :
    ∀ {m : ℕ} {σ : Sub H n m}, Patterned σ → decode σ (subst σ term) = term := by
  induction term with
  | var index =>
      intro m σ patterned
      show decode σ (σ index) = .var index
      rcases patterned.shape index with ⟨a, image⟩ | ⟨a, b, image, _⟩
      · rw [image]
        simp only [decode]
        split
        · next found =>
            exact congrArg Tm.var (patterned.injective (found.choose_spec.trans image.symm))
        · next missing => exact absurd ⟨index, image⟩ missing
      · rw [image]
        simp only [decode]
        split
        · next found =>
            exact congrArg Tm.var (patterned.injective (found.choose_spec.trans image.symm))
        · next missing => exact absurd ⟨index, image⟩ missing
  | pair first second ihFirst ihSecond =>
      intro m σ patterned
      simp only [subst, decode]
      split
      · next found =>
          exfalso
          obtain ⟨index, image⟩ := found
          rcases patterned.shape index with ⟨a, varImage⟩ | ⟨a, b, pairImage, fresh⟩
          · rw [varImage] at image
            cases image
          · rw [pairImage] at image
            obtain ⟨other, -, otherImage⟩ := subst_eq_var (Tm.pair.inj image).1.symm
            exact fresh ⟨other, otherImage⟩
      · rw [ihFirst patterned, ihSecond patterned]
  | const name => intro m σ _; rfl
  | head h => intro m σ _; rfl
  | pi A B ihA ihB =>
      intro m σ patterned
      simp only [subst, decode, ihA patterned, ihB patterned.lift]
  | sigma A B ihA ihB =>
      intro m σ patterned
      simp only [subst, decode, ihA patterned, ihB patterned.lift]
  | id A a b ihA iha ihb =>
      intro m σ patterned
      simp only [subst, decode, ihA patterned, iha patterned, ihb patterned]
  | lam body ih =>
      intro m σ patterned
      simp only [subst, decode, ih patterned.lift]
  | app f a ihf iha =>
      intro m σ patterned
      simp only [subst, decode, ihf patterned, iha patterned]
  | fst p ih =>
      intro m σ patterned
      simp only [subst, decode, ih patterned]
  | snd p ih =>
      intro m σ patterned
      simp only [subst, decode, ih patterned]
  | refl a ih =>
      intro m σ patterned
      simp only [subst, decode, ih patterned]

/-- **Patterned substitutions are injective on terms.** -/
theorem Patterned.subst_injective {n m : ℕ} {σ : Sub H n m} (patterned : Patterned σ) :
    Function.Injective (subst σ) := fun first second same => by
  rw [← patterned.decode_subst first, ← patterned.decode_subst second, same]

/-- Injective renamings are patterned. -/
theorem patterned_renSub {n m : ℕ} {r : Ren n m} (injective : Function.Injective r) :
    Patterned (renSub (Head := H) r) where
  injective _ _ same := injective (Tm.var.inj same)
  shape index := .inl ⟨r index, rfl⟩

end General

/-! ## The two conditions for the ledger service are independent -/

/-- **The pairing is patterned**: it sends its one variable to a pair of variables that are no
variable's image. -/
theorem pairing_patterned : Patterned pairing where
  injective first second _ := Subsingleton.elim first second
  shape _ := .inr ⟨1, 0, rfl, fun ⟨_, image⟩ => by simp [pairing] at image⟩

/-- **So the pairing is injective on every term.** -/
theorem pairing_injective : Function.Injective (subst pairing) :=
  pairing_patterned.subst_injective

/-- **The pairing reflects membership on every ledger.** -/
theorem pairing_reflects_membership (ledger : Multiset (Tower.Tm 1)) (term : Tower.Tm 1) :
    subst pairing term ∈ ledger.map (subst pairing) ↔ term ∈ ledger :=
  Multiset.mem_map_of_injective pairing_injective

/-- **Withdrawal commutes with the pairing from every state.** -/
theorem pairing_withdraw_commutes (argument : Tower.Tm 1) (state : ServiceState 1)
    (branch : BranchTrace) :
    servicePrimitive (.inr .withdraw) (subst pairing argument) (reindexState pairing state) branch =
      (servicePrimitive (.inr .withdraw) argument state branch).map
        (reindexWorld pairing (reindexState pairing)) :=
  (withdraw_commutes_iff pairing).mpr pairing_injective argument state branch

/-- **The pairing fails only by the pair**: it is injective on terms, yet does not commute with the
service. -/
theorem pairing_fails_only_by_pairs :
    Function.Injective (subst pairing) ∧ ¬ ServiceCommutes pairing :=
  ⟨pairing_injective, fun commutes => ((service_commutes_iff pairing).mp commutes).2 0 ⟨_, _, rfl⟩⟩

/-- **The two conditions of `service_commutes_iff` are independent**: each fails without the other. -/
theorem conditions_independent :
    ((∀ index, ¬ IsPair (identify index)) ∧ ¬ Function.Injective (subst identify)) ∧
      (Function.Injective (subst pairing) ∧ ¬ ∀ index, ¬ IsPair (pairing index)) :=
  ⟨⟨failures_distinct.1, failures_distinct.2.1⟩,
    pairing_injective, fun pairFree => pairFree 0 ⟨_, _, rfl⟩⟩

/-- **So are the typed conditions**, on the typed controls. -/
theorem typed_conditions_independent :
    (¬ GroundInjective Tower.rules context identify ∧
        PairVariablesKept Tower.rules context identify) ∧
      (GroundInjective Tower.rules onePair pairing ∧
        ¬ PairVariablesKept Tower.rules onePair pairing) :=
  ⟨⟨identify_not_groundInjective, fun index _ ⟨_, _, image⟩ => by simp [identify] at image⟩,
    ⟨fun _ _ _ _ same => pairing_injective same, pairing_not_kept⟩⟩

end Mettapedia.Languages.MeTTa.PrimeComparisons.Atlas.PatternedSubstitution
