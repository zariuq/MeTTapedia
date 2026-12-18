module

public import Mettapedia.Logic.TierZero.Certification.Reconstruction

/-!
# Detachment, matching and unification

These examples use the implicational fragment. Formation is an explicit
premise in the Metamath-style assertion. Matching fixes the supplied facts.
Condensed detachment instead renames the two inputs apart and uses a most
general unifier for the major antecedent and the minor premise.
-/

@[expose] public section
set_option autoImplicit false

namespace Mettapedia.Logic.TierZero.ProofReconstruction.Detachment

inductive Formula where
  | atom (index : Nat)
  | imp (left right : Formula)
  deriving DecidableEq

open Formula

def subst (σ : Nat → Formula) : Formula → Formula
  | atom i => σ i
  | imp p q => imp (subst σ p) (subst σ q)

/-- Repeated MP, with one and the same substitution throughout. -/
def chain (args : List Formula) (out : Formula) := args.foldr imp out

theorem generalized_mp (truth : Formula → Prop)
    (mp : ∀ p q, truth p → truth (imp p q) → truth q)
    (σ : Nat → Formula) (args : List Formula) (out : Formula)
    (major : truth (subst σ (chain args out))) (proved : ∀ p ∈ args, truth (subst σ p)) :
    truth (subst σ out) := by
  induction args with
  | nil => exact major
  | cons p rest ih =>
    exact ih (mp _ _ (proved p (by simp)) major) (fun q h => proved q (List.mem_cons_of_mem _ h))

inductive Judgment where
  | formed (p : Formula)
  | proved (p : Formula)
  deriving DecidableEq

open Judgment

/-- Floating hypotheses precede essential hypotheses. -/
def instanceMP (p q : Formula) :=
  ([formed p,formed q,proved p,proved (imp p q)],proved q)

theorem simultaneous (σ : Nat → Formula) :
    instanceMP (σ 0) (σ 1) =
      ([formed (σ 0),formed (σ 1),proved (σ 0),proved (subst σ (imp (atom 0) (atom 1)))],
       proved (σ 1)) := by rfl

inductive Rule where
  | mp

abbrev system : Presentation :=
  { J := Judgment, R := Rule, A := Formula × Formula,
    inst := fun _ a => some (instanceMP a.1 a.2), side := fun _ => false }

def matchMP : List Judgment → Option (Formula × Formula)
  | [formed p,formed q,proved a,proved h] =>
      if a = p ∧ h = imp p q then some (p,q) else none
  | _ => none

theorem matchMP_iff (js : List Judgment) (a : Formula × Formula) :
    matchMP js = some a ↔ js = (instanceMP a.1 a.2).1 := by
  constructor
  · intro h
    unfold matchMP at h
    split at h
    · split at h
      · rename_i he
        obtain ⟨rfl,rfl⟩ := he
        cases h
        rfl
      · contradiction
    · contradiction
  · rintro rfl
    simp [instanceMP, matchMP]

def matcher : Matcher system where
  solve _ := matchMP
  sound _ js a h := by
    refine ⟨_,_,rfl,?_⟩
    rw [(matchMP_iff js a).mp h]
    rfl
  complete _ a _ _ h := by
    cases h
    exact Option.isSome_iff_exists.mpr ⟨a,(matchMP_iff _ _).mpr rfl⟩
  determined _ a b _ _ _ _ h k same := by
    cases h
    cases k
    change (instanceMP a.1 a.2).1 = (instanceMP b.1 b.2).1 at same
    simp [instanceMP] at same
    simp [same]

theorem ordinary_mp (p q : Formula) :
    checkImplicit matcher (instanceMP p q).1
      [(.mp,[.hyp 0,.hyp 1,.hyp 2,.hyp 3])] (.node 0) (proved q) = true := by
  simp [checkImplicit,replayImplicit,matcher,lookup,matchMP,system,instanceMP,discharge]

theorem swapped (p q : Formula) :
    checkImplicit matcher (instanceMP p q).1
      [(.mp,[.hyp 0,.hyp 1,.hyp 3,.hyp 2])] (.node 0) (proved q) = false := by
  have ne : imp p q ≠ p := by
    intro e
    have := congrArg sizeOf e
    simp at this
    omega
  simp [checkImplicit,replayImplicit,matcher,lookup,matchMP,system,instanceMP,ne]

inductive Introduction where
  | weaken

/-- From a proof of q, introducing an implication leaves its antecedent
undetermined. Explicit rule applications remain legal. -/
abbrev weakening : Presentation :=
  { J := Formula, R := Introduction, A := Formula × Formula,
    inst := fun _ a => some ([a.2],imp a.1 a.2), side := fun _ => false }

theorem explicit_weakening (p q : Formula) :
    check (P := weakening) [q] [(.weaken,(p,q),[.hyp 0])] (.node 0) (imp p q) = true := by
  simp [check,run,weakening,lookup,discharge]

theorem underdetermined : ¬ Nonempty (Matcher weakening) := by
  rintro ⟨m⟩
  have h := m.determined .weaken (atom 0,atom 2) (atom 1,atom 2)
    _ _ _ _ rfl rfl rfl
  cases h.2

/-- The two premises use disjoint variables. Neither can be matched to
the other by changing just one side. -/
def antecedent := imp (atom 0) (atom 0)
def minor := imp (imp (atom 1) (atom 1)) (atom 2)

theorem neither_matches (σ : Nat → Formula) :
    subst σ antecedent ≠ minor ∧ subst σ minor ≠ antecedent := by
  simp [antecedent,minor,subst]
  intro eq
  rw [eq]
  nofun

def unify : Nat → Formula
  | 0 | 2 => imp (atom 1) (atom 1)
  | n => atom n

theorem most_general :
    subst unify antecedent = subst unify minor ∧
    ∀ σ, subst σ antecedent = subst σ minor →
      ∃ τ, ∀ i, σ i = subst τ (unify i) := by
  refine ⟨rfl,fun σ h => ⟨σ,?_⟩⟩
  simp [antecedent,minor,subst] at h
  intro i
  match i with
  | 0 => exact h.1
  | 1 => rfl
  | 2 => exact h.2.symm.trans h.1
  | n+3 => rfl

/-- Detach the minor from the instance of antecedent → antecedent. -/
theorem condensed (truth : Formula → Prop)
    (mp : ∀ p q, truth p → truth (imp p q) → truth q)
    (inst : ∀ σ p, truth p → truth (subst σ p))
    (major : truth (imp antecedent antecedent)) (fact : truth minor) :
    truth (imp (imp (atom 1) (atom 1)) (imp (atom 1) (atom 1))) :=
  mp _ _ (inst unify _ fact) (inst unify _ major)

#print axioms generalized_mp
#print axioms ordinary_mp
#print axioms underdetermined
#print axioms most_general
#print axioms condensed

end Mettapedia.Logic.TierZero.ProofReconstruction.Detachment
