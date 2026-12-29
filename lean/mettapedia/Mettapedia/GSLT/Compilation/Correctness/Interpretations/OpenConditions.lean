module

public import Mettapedia.GSLT.Compilation.Correctness.Interpretations.RuleTrees
public import Mettapedia.GSLT.Compilation.Correctness.AbsentPremisesInFamilies

/-!
# Open derivations that rest on a condition

Below a binder a premise is asked for a name: `fresh x in {[S] x /= c}` or `fresh x in {not built(x)}`. Such a condition
holds for the name, and it can fail for a term in the place of the name. So what is derived below the binder from the
condition is derived for the name, and not for every instance. The theorems on steps below a binder say the first and
stay right. Those that use an open derivation for every caller need the second: `RuleTree.specialize` and what is built
on it, as the images of declarations and the equations at formal arguments, accept a condition only if it holds for all
callers or if it is kept as an input. For proofs as terms this is the hypothesis `Laws.Stable`.

An open derivation can keep a condition as an input instead of discharging it. Then it can be used at each instance at
which the condition holds: `RuleTree.specialize_from` for derivations from assumptions, and
`RuleTree.holds_where_conditions_hold` for programs with `not`. What is left of the condition is asked again at the
instance. To discharge it once for all instances it has to hold at all of them. `Guard.distinct` shows this for an
inequality of two terms without variables, and `Guard.variable_may_coincide` that it fails for one with a variable.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness

open Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation
open DependentJudgments
open TheoryWithNot (Negations)
open _root_.Relation (EqvGen)

namespace IndCompiler.Contextual.Program

open Motion (Query observe InstanceAt Advance)

variable {P : Program} {known : P.Claim → Prop}

/-- A rule of movement whose premises are derived from assumptions has a derived conclusion. -/
theorem derived_by_rule {x : P.Claim}
    (go : Advance P.root (fun r => ∃ ok, P.system.Derives known ⟨r, ok⟩) x.val) : P.system.Derives known x := by
  refine (P.derives_iff known x).mpr fun D assumed close permit => close _ x.property ?_
  exact Motion.advance_mono P.root
    (fun _ ⟨_, derived⟩ => (P.derives_iff known _).mp derived D assumed close permit) go

/-- The same for an instance of a declaration. -/
theorem derived_by_instance {x : P.Claim}
    (inst : InstanceAt P.root (fun r => ∃ ok, P.system.Derives known ⟨r, ok⟩) x.val) : P.system.Derives known x := by
  have go := instance_image (f := Templates.identity P.root.judgments)
    (by rwa [Templates.identity_sequent]) (Motion.concludes_no_path P.root inst)
  rw [Templates.identity_sequent] at go
  exact derived_by_rule go

end IndCompiler.Contextual.Program

namespace DependentJudgments.Motion

open IndCompiler.Contextual

variable {m n : Nat} {B : Program} {Δ : Context m} {Γ : Context n} {hs : List (Call B.root.judgments n)}
  {σ : Assignment m n} {inputs : List (Goal B.root.judgments m)}

/-- A question is well typed and derived from the assumptions. -/
def EstablishedFrom (B : Program) (known : B.Claim → Prop) (q : Query B.root) : Prop :=
  ∃ ok, B.system.Derives known ⟨q, ok⟩

/-- **An open derivation can be used where its inputs hold.** The conditions that it keeps as inputs are asked at the
instance, and there they can be derived from assumptions. -/
theorem RuleTree.specialize_from {known : B.Claim → Prop} {g : Goal B.root.judgments m}
    (tree : RuleTree B Δ inputs g) (formed : B.root.Formed)
    (call : Caller B.root.entry B.root.judgments Δ Γ hs σ)
    (prior : ∀ p ∈ inputs, EstablishedFrom B known ⟨_, Γ, hs, p.atSub σ⟩) :
    EstablishedFrom B known ⟨_, Γ, hs, g.atSub σ⟩ := by
  have equations : ∀ {t x y : Term n} (ok : Typed B.root ⟨_, Γ, hs, .equation t x y⟩),
      EqvGen (PathConversion.equation observe (EstablishedFrom B known)) ⟨_, Γ, hs, ⟨t, x⟩⟩ ⟨_, Γ, hs, ⟨t, y⟩⟩ →
        EstablishedFrom B known ⟨_, Γ, hs, .equation t x y⟩ := by
    intro t x y ok chain
    refine ⟨ok, Program.derived_by_rule ?_⟩
    exact Direct.conversion Γ hs t x y ok chain
  have both : ∀ {t x y : Term n}, EstablishedFrom B known ⟨_, Γ, hs, .equation t x y⟩ →
      AtPoint B.root ⟨_, Γ, hs, ⟨t, x⟩⟩ ∧ AtPoint B.root ⟨_, Γ, hs, ⟨t, y⟩⟩ :=
    fun {t x y} derived => by
      obtain ⟨l, r⟩ := equation_points B.root (q := ⟨_, Γ, hs, .equation t x y⟩) rfl derived.1
      exact ⟨l, r⟩
  have typed : ∀ {t x y : Term n}, AtPoint B.root ⟨_, Γ, hs, ⟨t, x⟩⟩ → AtPoint B.root ⟨_, Γ, hs, ⟨t, y⟩⟩ →
      Typed B.root ⟨_, Γ, hs, .equation t x y⟩ :=
    fun l r => (Program.equation_question (P := B) (x := ⟨_, l⟩) (y := ⟨_, r⟩) rfl rfl rfl).1
  have one : ∀ {t x y : Term n}, EstablishedFrom B known ⟨_, Γ, hs, .equation t x y⟩ →
      EqvGen (PathConversion.equation observe (EstablishedFrom B known)) ⟨_, Γ, hs, ⟨t, x⟩⟩ ⟨_, Γ, hs, ⟨t, y⟩⟩ :=
    fun derived => .rel _ _ ⟨_, rfl, derived⟩
  induction tree with
  | input i => exact prior _ (List.get_mem _ i)
  | identical t x ok => exact equations (call.question ok) (.refl _)
  | reverse _ ih => exact equations (typed (both ih).2 (both ih).1) (.symm _ _ (one ih))
  | compose _ _ first second =>
    exact equations (typed (both first).1 (both second).2) (.trans _ _ _ (one first) (one second))
  | guard q valid stable =>
    have ready := call.question valid
    refine ⟨ready, B.system.weaken (fun _ no => False.elim no) ?_⟩
    exact (B.closed_iff ⟨_, ready⟩).mp (Program.closed_of_separated (stable Γ hs σ call))
  | use i args ps written fields _ ih =>
    have ready := written.instantiate (D := EstablishedFrom B known) (formed.sites i) (call.compose fields)
      fun p member => by
        have result := ih p member
        rwa [Goal.specialize_twice] at result
    rw [Goal.specialize_twice]
    have used : InstanceAt B.root (EstablishedFrom B known)
        ⟨_, Γ, hs, (B.root.atIndex i).conclusion.atSub fun j => subst σ (args j)⟩ := ⟨i, n, Γ, hs, _, rfl, ready⟩
    exact ⟨(opened_children B.root _ used).1, Program.derived_by_instance used⟩

/-- **A step below a binder is a step for each instance at which its conditions hold.** The derivation keeps its
conditions as inputs, among them judgments `not J(a)` with the open name. At an instance at which they hold, what is
derived from them holds. -/
theorem RuleTree.holds_where_conditions_hold (N : Negations B.system) {holds : Set B.Claim}
    (meaning : N.theory.Meaning holds) {g : Goal B.root.judgments m} (tree : RuleTree B Δ inputs g)
    (formed : B.root.Formed) (call : Caller B.root.entry B.root.judgments Δ Γ hs σ)
    (conditions : ∀ p ∈ inputs, ∃ ok, (⟨⟨_, Γ, hs, p.atSub σ⟩, ok⟩ : B.Claim) ∈ holds) :
    ∃ ok, (⟨⟨_, Γ, hs, g.atSub σ⟩, ok⟩ : B.Claim) ∈ holds := by
  obtain ⟨ok, derived⟩ := tree.specialize_from (known := N.lacking holds) formed call fun p member => by
    obtain ⟨ok, there⟩ := conditions p member
    exact ⟨ok, (N.meaning_iff.mp meaning _).mp there⟩
  exact ⟨ok, (N.meaning_iff.mp meaning _).mpr derived⟩

end DependentJudgments.Motion

end Mettapedia.GSLT.Compilation.Correctness
