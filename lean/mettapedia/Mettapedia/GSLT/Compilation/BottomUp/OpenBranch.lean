module

public import Mettapedia.GSLT.Compilation.AnswerSearch.StratifiedGuards
public import Mettapedia.GSLT.Compilation.BottomUp.PortMatching

/-!
# Comparing with a distinguished value in an open caller

A rule that supplies a distinguished output to a premise can bind an
unknown. An identity test cannot. The exact local test for replacing the
unifier compares the *resolved* operands or proves them incompatible.
Both sides can have open parameters.

The inputs here are PeTTa terms at a comparison site, after the source
calculus has assigned roles. The result retains the caller substitution,
not just a truth bit. This concerns a single observation of the producer.
Sharing two observations, in particular across writes, is a separate law.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.BottomUp.OpenBranch

open AnswerSearch AnswerSearch.OpenAnswers
open Mettapedia.Languages.MeTTa.OSLFCore (Atom)
open Mettapedia.Languages.ProcessCalculi.MORK (Subst isGroundAtom)
open Mettapedia.Languages.MeTTa.PeTTa
open EagerDFS
open Unifying (Idempotent resolve unify unifyTerms unifyLists unify_decides)
open UnifyingConstraintPresentation (environment read_environment environment_models_presentation
  successful_models_iff unifyTerms_refutes_model)

variable {b : Subst} {x y : Atom}

private theorem identical (fuel : Nat) (eq : resolve b x = resolve b y) :
    unifyTerms fuel b x y = .ok b ∨ unifyTerms fuel b x y = .exhausted := by
  induction fuel generalizing x y with
  | zero => exact .inr rfl
  | succ fuel ih =>
    rw [unifyTerms,eq]
    cases resolve b y with
    | symbol | var | grounded => simp
    | expression ts =>
      change unifyLists (unifyTerms fuel) b ts ts = .ok b ∨
        unifyLists (unifyTerms fuel) b ts ts = .exhausted
      induction ts with
      | nil => exact .inl rfl
      | cons t ts tail =>
        rw [unifyLists]
        rcases ih (x := t) (y := t) rfl with same | none
        · rw [same,Unifying.Unified.ok_andThen]
          exact tail
        · exact .inr (by rw [none]; rfl)

theorem unchanged_iff (valid : Idempotent b) :
    unify b x y = .ok b ↔ resolve b x = resolve b y := by
  constructor
  · intro test
    have old := environment_models_presentation b valid
    have eq := ((successful_models_iff _ _ _ _ _ valid test _).mp old).2
    simpa only [read_environment] using eq
  · intro same
    exact (identical _ same).resolve_right (unify_decides b x y valid)

/-- No instance of these two operands can ever become equal. -/
theorem incompatible_iff (valid : Idempotent b) :
    unify b x y = .clash ↔
      ∀ σ, Satisfies σ b → Destination.read σ x ≠ Destination.read σ y := by
  constructor
  · intro clash σ prior same
    exact unifyTerms_refutes_model _ b x y valid clash σ prior same
  · intro apart
    cases e : unify b x y with
    | clash => rfl
    | exhausted => exact (unify_decides b x y valid e).elim
    | ok z =>
      have good := (Unifying.unifyTerms_sound _ b z x y valid e).1
      obtain ⟨prior,same⟩ := (successful_models_iff _ _ _ _ _ valid e _).mp
        (environment_models_presentation z good)
      exact (apart _ prior same).elim

def Safe (b : Subst) (x y : Atom) : Prop :=
  resolve b x = resolve b y ∨ unify b x y = .clash

/-- This is exactly stability of the decision on refinements of the
current caller, specialized to a test of equality between two slots. -/
theorem safe_iff (valid : Idempotent b) :
    Safe b x y ↔ Stratified.Guard.Uniform b
      (fun σ => Destination.read σ x = Destination.read σ y) := by
  constructor
  · rintro (same|clash)
    · have all (σ : Env) (old : Satisfies σ b) :
          Destination.read σ x = Destination.read σ y :=
        ((successful_models_iff _ _ _ _ _ valid ((unchanged_iff valid).mpr same) σ).mp old).2
      exact fun σ τ first other => iff_of_true (all σ first) (all τ other)
    · have no := (incompatible_iff valid).mp clash
      exact fun σ τ first other => iff_of_false (no σ first) (no τ other)
  · intro stable
    by_cases same : resolve b x = resolve b y
    · exact .inl same
    · refine .inr ((incompatible_iff valid).mpr ?_)
      intro σ old equal
      have step := (stable _ _ (environment_models_presentation b valid) old).mpr equal
      exact same (by simpa only [read_environment] using step)

theorem ground (valid : Idempotent b)
    (a : isGroundAtom (resolve b x) = true) (c : isGroundAtom (resolve b y) = true) :
    Safe b x y := by
  apply (safe_iff valid).mpr
  intro σ τ first other
  dsimp only
  rw [(determined_iff valid x).mpr a _ _ first other,(determined_iff valid y).mpr c _ _ first other]

def matchBranch (b : Subst) (x y : Atom) : Option (Bool × Subst) :=
  match unify b x y with
  | .ok z => some (true,z)
  | .clash => some (false,b)
  | .exhausted => none

def compareBranch (b : Subst) (x y : Atom) : Bool × Subst :=
  (decide (resolve b x = resolve b y),b)

theorem compare_iff (valid : Idempotent b) :
    matchBranch b x y = some (compareBranch b x y) ↔ Safe b x y := by
  by_cases same : resolve b x = resolve b y
  · simp [Safe,matchBranch,compareBranch,same,(unchanged_iff valid).mpr same]
  · cases h : unify b x y <;> simp [Safe,matchBranch,compareBranch,same,h]

/-- Comparison is licensed at precisely these sites for all continuations
which can observe the chosen branch and the caller bindings. -/
theorem consumers_iff (valid : Idempotent b) :
    (∀ k : Bool × Subst → Atom, (matchBranch b x y).map k =
      some (k (compareBranch b x y))) ↔ Safe b x y := by
  constructor
  · intro all
    by_cases same : resolve b x = resolve b y
    · exact .inl same
    have distinguish := all (fun result => if result.1 then .symbol "left" else .symbol "right")
    cases h : unify b x y <;> simp [Safe,matchBranch,compareBranch,same,h] at distinguish ⊢
  · intro ok k
    rw [(compare_iff valid).mpr ok]
    rfl

variable {Q R V : Type} {d : PortUse.Need}

/-- Reuse an arm in a renamed module. Only the chosen continuation
must pass its demand check, including any calls under its binders. -/
theorem certificate (valid : Idempotent b) (ok : Safe b x y)
    (arm : Bool × Subst → Code Q V) (ports : Q → PortUse.Need → Prop) (rename : Q → R)
    (checked : PortUse.Uses ports d (arm (compareBranch b x y))) :
    Matches (fun i j n => rename i = j ∧ ports i n) d
      ((matchBranch b x y).elim .empty arm)
      ((arm (compareBranch b x y)).subst fun q => .call (rename q)) := by
  rw [(compare_iff valid).mpr ok]
  exact Matches.renamed rename checked (fun _ _ h => ⟨rfl,h⟩)

namespace Controls

def truth : Atom := .expression [.symbol "True"]

theorem freely_bound :
    matchBranch [] (.var "x") truth = some (true,[("x",truth)]) ∧
    compareBranch [] (.var "x") truth = (false,[]) := by
  constructor <;> rfl

theorem nested_hole :
    matchBranch [] (.expression [.var "u"]) truth =
        some (true,[("u",.symbol "True")]) ∧
      ¬Safe [] (.expression [.var "u"]) truth := by
  refine ⟨rfl,?_⟩
  intro ok
  have wrong := (compare_iff (by intro name val h; cases h) :
    matchBranch [] (.expression [.var "u"]) truth =
      some (compareBranch [] (.expression [.var "u"]) truth) ↔ _).mpr ok
  cases wrong

theorem rigid_mismatch (n : String) :
    Safe [] (.expression [.symbol "Other",.var n]) truth ∧
      isGroundAtom (.expression [.symbol "Other",.var n]) = false :=
  ⟨.inr rfl,rfl⟩

theorem resolved :
    Safe [("x",truth)] (.var "x") truth ∧
      matchBranch [("x",truth)] (.var "x") truth = some (true,[("x",truth)]) :=
  ⟨.inl rfl,rfl⟩

theorem shared_variable (n : String) :
    Safe [] (.var n) (.var n) ∧ isGroundAtom (.var n) = false :=
  ⟨.inl rfl,rfl⟩

end Controls

end Mettapedia.GSLT.Compilation.BottomUp.OpenBranch
