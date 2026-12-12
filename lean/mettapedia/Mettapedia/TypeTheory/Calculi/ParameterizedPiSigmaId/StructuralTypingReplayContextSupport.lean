module

public import Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.StructuralTypingReplayContextPlan
public import Mettapedia.GSLT.Core.NonFactorization

/-! # Least context support of an accepted typing certificate

A model of the prepared requirements identifies their expected values with
actual lookups. Agreement on just those slots then characterizes every
other accepting context. Necessity uses independent variations of raw
telescope declarations. Full judgment replay also checks context formation.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation.StructuralTypingReplay
namespace ContextPlan

variable {Head : Type} {n : Nat}

def slots : ContextPlan Head n → List (Fin n)
  | none => []
  | some entries => entries.map Prod.fst

/-- An accepted reference context supplies all expected types in the plan. -/
theorem accepts_iff_agree [DecidableEq Head] {plan : ContextPlan Head n} {reference : Ctx Head n}
    (model : accepts reference plan = true) (target : Ctx Head n) :
    accepts target plan = true ↔ ∀ i ∈ slots plan, target.lookup i = reference.lookup i := by
  cases plan with
  | none => cases model
  | some entries =>
    have known := (accepts_some_iff _ _).mp model
    rw [accepts_some_iff]
    constructor
    · intro holds i member
      obtain ⟨entry, present, rfl⟩ := List.mem_map.mp member
      exact (holds entry present).symm.trans (known entry present)
    · intro agree entry present
      exact (known entry present).trans (agree entry.1 (List.mem_map.mpr ⟨entry, present, rfl⟩)).symm

/-- Change one declaration in its own prefix while retaining every other
declaration. Weakening commutes with the new outer term constructor. -/
private def vary : {k : Nat} → Ctx Head k → Fin k → Ctx Head k
  | _, .nil, i => Fin.elim0 i
  | _, .snoc prefixCtx type, i => Fin.cases (.snoc prefixCtx (.refl type))
      (fun older => .snoc (vary prefixCtx older) type) i

private theorem lookup_vary {k : Nat} (Γ : Ctx Head k) (i j : Fin k) :
    (vary Γ i).lookup j = if j = i then .refl (Γ.lookup j) else Γ.lookup j := by
  induction Γ with
  | nil => exact Fin.elim0 i
  | snoc prefixCtx type ih =>
    refine Fin.cases ?_ (fun i => ?_) i <;> refine Fin.cases ?_ (fun j => ?_) j
    · rfl
    · simp [vary, Fin.succ_ne_zero]
    · simp [vary, Ne.symm (Fin.succ_ne_zero i)]
    · simp only [vary, Fin.cases_succ, Ctx.lookup_snoc_succ, ih, Fin.succ_inj]
      split <;> rfl

/-- A set of observed slots determines the verdict on all raw contexts
exactly when it contains every requirement of this satisfiable plan. -/
theorem determines_iff_of_reference (verdict : Ctx Head n → Bool) (reference : Ctx Head n)
    (neededSlots : List (Fin n)) (observed : Set (Fin n))
    (characterizes : ∀ target, verdict target = true ↔ ∀ i ∈ neededSlots, target.lookup i = reference.lookup i) :
    (∀ a b : Ctx Head n, (∀ i ∈ observed, a.lookup i = b.lookup i) → verdict a = verdict b) ↔
      ∀ i ∈ neededSlots, i ∈ observed := by
  have model := (characterizes reference).mpr (fun _ _ => rfl)
  constructor
  · intro determines i needed
    by_contra omitted
    have same := determines (vary reference i) reference fun j included => by
      have different : j ≠ i := fun eq => omitted (eq ▸ included)
      simp [lookup_vary, different]
    have agrees := (characterizes _).mp (same.trans model) i needed
    rw [lookup_vary, ite_eq_left rfl] at agrees
    have sizes := congrArg sizeOf agrees
    simp at sizes
  · intro includes a b equal
    apply Bool.eq_iff_iff.mpr
    rw [characterizes a, characterizes b]
    exact ⟨fun h i needed => (equal i (includes i needed)).symm.trans (h i needed),
      fun h i needed => (equal i (includes i needed)).trans (h i needed)⟩

/-- Observe the lookup function on precisely the named ambient slots. -/
def observe (selected : Set (Fin n)) (Γ : Ctx Head n) : selected → Tm Head n :=
  fun i => Γ.lookup i.val

theorem observe_eq_iff (selected : Set (Fin n)) (a b : Ctx Head n) :
    observe selected a = observe selected b ↔ ∀ i ∈ selected, a.lookup i = b.lookup i :=
  ⟨fun h i hi => congrFun h ⟨i, hi⟩, fun h => funext (fun i => h i.val i.property)⟩

open Mettapedia.GSLT.Core.NonFactorization

theorem factors_iff [DecidableEq Head] {plan : ContextPlan Head n} {reference : Ctx Head n}
    (model : accepts reference plan = true) (observed : Set (Fin n)) :
    Factors (observe observed) (fun Γ => accepts Γ plan) ↔ ∀ i ∈ slots plan, i ∈ observed := by
  rw [factors_iff_constantOnFibers_of_nonempty]
  simpa only [ConstantOnFibers, observe_eq_iff] using
    determines_iff_of_reference (fun Γ => accepts Γ plan) reference (slots plan) observed (accepts_iff_agree model)

/-- Without an accepting context, even a plan that mentions a slot can
have a constant verdict. -/
example :
    let plan : ContextPlan Bool 1 := some [(0, .head true), (0, .head false)]
    slots plan ≠ [] ∧ ∀ Γ, accepts Γ plan = false := by
  dsimp only
  refine ⟨by decide, fun Γ => ?_⟩
  rw [← accepts_compact]
  rfl

end ContextPlan

variable {Head : Type} {ConversionCode : Nat → Type} {n : Nat}
variable (R : Rules Head) [DecidableEq Head] [DecidableRel R.headTyping]
  [DecidablePred R.isUniverse] [∀ u v w, Decidable (R.join u v w)] [DecidableRel R.cumulative]
variable (conversionCheck : {n : Nat} → ConversionCode n → Tm Head n → Tm Head n → Bool)

/-- An observation of which ambient variables a successful replay must have
read. Static tests, declaration bodies and conversion payloads are unforced. -/
def readAlgebra : ContextAlgebra Head (fun k => Fin k → Bool) where
  fixed _ _ := false
  lookup i _ j := j == i
  and left right i := left i || right i
  underBinder _ child i := child i.succ

def requiredSlots {n : Nat} (subject type : Tm Head n) (code : Code Head ConversionCode n) : List (Fin n) :=
  (List.finRange n).filter (observeContext R conversionCheck readAlgebra subject type code)

/-- A path chooses one conjunct at each branch. Entering a binder adjusts
the sought slot; a successful path ends exactly at its variable leaf. -/
inductive PremiseSide where
  | left
  | right
  deriving DecidableEq, Repr

def pathAlgebra : ContextAlgebra Head (fun k => Fin k → List PremiseSide → Bool) where
  fixed _ _ _ := false
  lookup i _ j path := (j == i) && path.isEmpty
  and left right i path := match path with
    | .left :: rest => left i rest
    | .right :: rest => right i rest
    | [] => false
  underBinder _ child i := child i.succ

/-- A path to a read can certify support without unfolding the sibling
subderivation at any conjunction. Every actual read has such a path. -/
theorem path_iff_read {n : Nat} (subject type : Tm Head n) (code : Code Head ConversionCode n) (i : Fin n) :
    (∃ path, observeContext R conversionCheck pathAlgebra subject type code i path = true) ↔
      observeContext R conversionCheck readAlgebra subject type code i = true := by
  refine observeContext_rel R conversionCheck pathAlgebra readAlgebra
    (fun paths reads => ∀ i, (∃ p, paths i p = true) ↔ reads i = true) ?_ ?_ ?_ ?_ code subject type i
  · intro _ _ _
    simp [pathAlgebra, readAlgebra]
  · intro k j expected i
    change (∃ p : List PremiseSide, ((i == j) && p.isEmpty) = true) ↔ (i == j) = true
    exact ⟨fun ⟨_, h⟩ => (Bool.and_eq_true_iff.mp h).1,
      fun h => ⟨[], Bool.and_eq_true_iff.mpr ⟨h, rfl⟩⟩⟩
  · intro k left right first second hl hr i
    change (∃ path : List PremiseSide,
      (match path with | .left :: p => left i p | .right :: p => right i p | [] => false) = true) ↔
      (first i || second i) = true
    rw [Bool.or_eq_true_iff, ← hl i, ← hr i]
    constructor
    · rintro ⟨path, h⟩
      cases path with
      | nil => cases h
      | cons side rest =>
        cases side with
        | left => exact Or.inl ⟨rest, h⟩
        | right => exact Or.inr ⟨rest, h⟩
    · rintro (⟨p, h⟩ | ⟨p, h⟩)
      · exact ⟨.left :: p, h⟩
      · exact ⟨.right :: p, h⟩
  · intro _ _ _ _ ih i
    exact ih i.succ

theorem mem_requiredSlots_of_path {n : Nat} (subject type : Tm Head n) (code : Code Head ConversionCode n)
    (i : Fin n) (path : List PremiseSide)
    (found : observeContext R conversionCheck pathAlgebra subject type code i path = true) :
    i ∈ requiredSlots R conversionCheck subject type code :=
  List.mem_filter.mpr ⟨List.mem_finRange i, (path_iff_read R conversionCheck subject type code i).mp ⟨path, found⟩⟩

private def Characterizes (p : ContextPlan Head n) (reads : Fin n → Bool) : Prop :=
  ∀ reference target, ContextPlan.accepts reference p = true →
    (ContextPlan.accepts target p = true ↔ ∀ i, reads i = true → Ctx.lookup target i = Ctx.lookup reference i)

private theorem reads_characterize {n : Nat} (subject type : Tm Head n) (code : Code Head ConversionCode n) :
    Characterizes (prepareContext R conversionCheck subject type code)
      (observeContext R conversionCheck readAlgebra subject type code) := by
  refine observeContext_rel R conversionCheck (planAlgebra ContextPlan.both) readAlgebra
    (fun p reads => Characterizes p reads) ?_ ?_ ?_ ?_ code subject type
  · intro k test ref target accepted
    change ContextPlan.accepts ref (ContextPlan.guard (test ())) = true at accepted
    change ContextPlan.accepts target (ContextPlan.guard (test ())) = true ↔
      ∀ i : Fin k, false = true → _
    rw [ContextPlan.accepts_guard] at accepted ⊢
    simp [accepted]
  · intro k i expected ref target accepted
    change ContextPlan.accepts ref (some [(i, expected)]) = true at accepted
    change ContextPlan.accepts target (some [(i, expected)]) = true ↔ ∀ j, (j == i) = true → _
    rw [ContextPlan.accepts_singleton, decide_eq_true_iff] at accepted ⊢
    simpa only [beq_iff_eq, forall_eq, accepted] using (eq_comm (a := ref.lookup i) (b := target.lookup i))
  · intro k p q left right hp hq ref target accepted
    change ContextPlan.accepts ref (ContextPlan.both p q) = true at accepted
    change ContextPlan.accepts target (ContextPlan.both p q) = true ↔ ∀ i, (left i || right i) = true → _
    rw [ContextPlan.accepts_both, Bool.and_eq_true] at accepted ⊢
    rw [hp ref target accepted.1, hq ref target accepted.2]
    constructor
    · rintro ⟨hl, hr⟩ i used
      exact (Bool.or_eq_true_iff.mp used).elim (hl i) (hr i)
    · intro h
      exact ⟨fun i u => h i (Bool.or_eq_true_iff.mpr (Or.inl u)), fun i u => h i (Bool.or_eq_true_iff.mpr (Or.inr u))⟩
  · intro k A plan reads ih ref target accepted
    change ContextPlan.accepts ref (ContextPlan.underBinder A plan) = true at accepted
    change ContextPlan.accepts target (ContextPlan.underBinder A plan) = true ↔
      ∀ i : Fin k, reads i.succ = true → _
    rw [ContextPlan.accepts_underBinder] at accepted ⊢
    rw [ih _ _ accepted]
    constructor
    · intro lifted i observed
      have same := congrArg (inst0 A) (lifted i.succ observed)
      simpa only [Ctx.lookup_snoc_succ, inst0_rename_wk] using same
    · intro same j
      refine Fin.cases (fun _ => rfl) (fun i used => ?_) j
      exact congrArg (rename wk) (same i used)

/-- A checked certificate can be reused by reading only its variable
occurrences. This observer never needs to evaluate a closed subderivation. -/
theorem check_eq_requiredSlots {reference : Ctx Head n} (subject type : Tm Head n)
    (code : Code Head ConversionCode n) (accepted : check R conversionCheck reference subject type code = true)
    (target : Ctx Head n) :
    check R conversionCheck target subject type code =
      (requiredSlots R conversionCheck subject type code).all (fun i => decide (target.lookup i = reference.lookup i)) := by
  rw [← accepts_prepareContext R conversionCheck code reference] at accepted
  rw [← accepts_prepareContext R conversionCheck code target]
  apply Bool.eq_iff_iff.mpr
  simpa only [requiredSlots, List.all_eq_true, List.mem_filter, List.mem_finRange, true_and, decide_eq_true_iff] using
    reads_characterize R conversionCheck subject type code reference target accepted

/-- The scan of variable occurrences computes the least raw-context support
of any certificate already admitted at the reference. -/
theorem requiredSlots_factors_iff {reference : Ctx Head n} (subject type : Tm Head n)
    (code : Code Head ConversionCode n) (accepted : check R conversionCheck reference subject type code = true)
    (observed : Set (Fin n)) :
    Mettapedia.GSLT.Core.NonFactorization.Factors (ContextPlan.observe observed)
      (fun Γ => check R conversionCheck Γ subject type code) ↔
      ∀ i ∈ requiredSlots R conversionCheck subject type code, i ∈ observed := by
  rw [Mettapedia.GSLT.Core.NonFactorization.factors_iff_constantOnFibers_of_nonempty]
  simp only [Mettapedia.GSLT.Core.NonFactorization.ConstantOnFibers, ContextPlan.observe_eq_iff]
  apply ContextPlan.determines_iff_of_reference _ reference
  intro target
  rw [check_eq_requiredSlots R conversionCheck subject type code accepted target]
  simp only [List.all_eq_true, decide_eq_true_iff]

/-- Rechecking an accepted certificate against another context reduces to
comparison with the reference on its prepared slots. -/
theorem check_eq_reference_slots {reference : Ctx Head n} (subject type : Tm Head n)
    (code : Code Head ConversionCode n) (accepted : check R conversionCheck reference subject type code = true)
    (target : Ctx Head n) :
    check R conversionCheck target subject type code =
      (ContextPlan.slots (prepareTyping R conversionCheck subject type code)).all
        (fun i => decide (target.lookup i = reference.lookup i)) := by
  rw [← accepts_prepareTyping R conversionCheck reference] at accepted
  rw [← accepts_prepareTyping R conversionCheck target]
  apply Bool.eq_iff_iff.mpr
  simpa only [List.all_eq_true, decide_eq_true_iff] using ContextPlan.accepts_iff_agree accepted target

/-- For a previously accepted certificate, the prepared slots are the least
observation of the raw telescope through which the original checker factors. -/
theorem check_factors_iff {reference : Ctx Head n} (subject type : Tm Head n)
    (code : Code Head ConversionCode n) (accepted : check R conversionCheck reference subject type code = true)
    (observed : Set (Fin n)) :
    Mettapedia.GSLT.Core.NonFactorization.Factors (ContextPlan.observe observed)
      (fun Γ => check R conversionCheck Γ subject type code) ↔
      ∀ i ∈ ContextPlan.slots (prepareTyping R conversionCheck subject type code), i ∈ observed := by
  rw [← accepts_prepareTyping R conversionCheck reference] at accepted
  simpa only [accepts_prepareTyping] using ContextPlan.factors_iff accepted observed

#print axioms check_eq_requiredSlots
#print axioms requiredSlots_factors_iff
#print axioms check_eq_reference_slots
#print axioms check_factors_iff

end Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation.StructuralTypingReplay
