module

public import Mettapedia.GSLT.Compilation.Correctness.ContextualObservationMaps

/-!
# Open instances of ordinary and contextual rules
-/

@[expose] public section
set_option autoImplicit false

namespace Mettapedia.GSLT.FamilyInterpretation

open _root_.CategoryTheory
open Mettapedia.GSLT
open Mettapedia.GSLT.LanguageDef.ModuleSource
open Mettapedia.GSLT.Compilation.Correctness
open Mettapedia.GSLT.IndexedOperational
open Mettapedia.GSLT.IndexedOperational.OperationalColimits (Test)
open Mettapedia.Languages.MeTTa.OSLFCore (Atom)
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting
open Mettapedia.OSLF.Framework.GSLTTypeSynthesis
open PresentedRoutes IndCompiler IndCompiler.Contextual
open LbnfDecode (Decode)
open DependentJudgments

/-- Every formed state `x : P.State` canonically determines a well-formed reflexivity
equation claim `x = x` in `P.Claim`. -/
def reflClaim (P : Program) (x : P.State) : P.Claim :=
  ⟨⟨x.val.depth, x.val.context, x.val.assumptions,
    .equation x.val.endpoint.type x.val.endpoint.value x.val.endpoint.value⟩, by
    have h := x.property
    simp only [Motion.AtPoint, Motion.Typed, Motion.Sequent.requirements,
      Motion.Goal.requirements, Motion.Endpoint.requirements, Valid,
      List.mem_append, List.mem_cons, or_imp, forall_and] at h ⊢
    tauto⟩

theorem reflClaim_observe (P : Program) (x : P.State) :
    Motion.observe (reflClaim P x).val = .equation x.val x.val := rfl

/-- Because every state carries a canonical reflexivity equation claim, any two state maps
compatible via `law` with extensionally equal claim maps are automatically equal. -/
theorem point_eq_of_claim_eq {A B : Submission}
    {claim₁ claim₂ : A.Claim → B.Claim}
    {point₁ point₂ : A.program.State → B.program.State}
    (law₁ : ∀ q x y, Motion.observe q.val = .equation x.val y.val →
      Motion.observe (claim₁ q).val = .equation (point₁ x).val (point₁ y).val)
    (law₂ : ∀ q x y, Motion.observe q.val = .equation x.val y.val →
      Motion.observe (claim₂ q).val = .equation (point₂ x).val (point₂ y).val)
    (same : ∀ q, claim₁ q = claim₂ q) :
    ∀ x, point₁ x = point₂ x := by
  intro x
  have h1 := law₁ (reflClaim A.program x) x x (reflClaim_observe A.program x)
  have h2 := law₂ (reflClaim A.program x) x x (reflClaim_observe A.program x)
  rw [same] at h1
  exact Subtype.ext (PathPremises.Shape.equation.inj (h1.symm.trans h2)).1

theorem projection_point_unique {A B : Submission} (f g : Projection A B)
    (same : ∀ q, f.claim q = g.claim q) : ∀ x, f.point x = g.point x :=
  point_eq_of_claim_eq f.law g.law same

/-- Explicit semantic rule-image obligations needed to turn a typed claim map into a
sound contextual translation, separating ordinary movement/inference rules (`Movement.read`)
from contextual permissions, providers, congruences, display computation, and
conversion-to-path grants (`Program.grants`). -/
structure RuleObligations (A B : Submission) (claim : A.Claim → B.Claim) : Prop where
  ordinary : ∀ x l ps, Movement.read A.program.root x l = some ps →
    ∃ w, RuleExecution.accepts B.program.system B.program.read (ps.map claim) (claim x) w
  contextual : ∀ x use, A.program.grants x use →
    ∃ w, RuleExecution.accepts B.program.system B.program.read
      ((A.program.premises use).map claim) (claim x) w

theorem RuleObligations.toImages {A B : Submission} {claim : A.Claim → B.Claim}
    (h : RuleObligations A B claim) : Images A B claim := by
  intro x l ps seen
  rcases l with l | use
  · exact h.ordinary x l ps seen
  · change (if A.program.grants x use then some (A.program.premises use) else none) = some ps at seen
    split at seen
    · rename_i granted
      obtain rfl := Option.some.inj seen
      exact h.contextual x use granted
    · contradiction

theorem RuleObligations.ofImages {A B : Submission} {claim : A.Claim → B.Claim}
    (h : Images A B claim) : RuleObligations A B claim where
  ordinary x l ps seen := h x (.inl l) ps seen
  contextual x use granted := h x (.inr use) (A.program.premises use) (by
    change (if A.program.grants x use then some (A.program.premises use) else none) = _
    rw [ite_eq_left granted])

theorem RuleObligations.toIssued {A B : Submission} {claim : A.Claim → B.Claim}
    (h : RuleObligations A B claim) :
    ∀ x l ps, A.program.read x l = some ps →
      ∃ code, (B.program.code.issue (ps.map claim, claim x) code).isSome := by
  intro x l ps seen
  obtain ⟨w, accepted⟩ := h.toImages x l ps seen
  obtain ⟨code, issued⟩ := (B.program.code.issued (ps.map claim, claim x) w).mpr accepted
  exact ⟨code, Option.isSome_iff_exists.mpr ⟨w, issued⟩⟩

/-- Finite explicit expansion witness showing how a source step expands into zero, one,
or several target steps and conversions under a single open hypothesis `hyp`. -/
inductive ExpansionChain (P : Program) (hyp : P.Claim) : P.State → P.State → Prop where
  | refl (x : P.State) : ExpansionChain P hyp x x
  | eqStep {x y : P.State} (e : P.Claim)
      (obs : Motion.observe e.val = .equation x.val y.val)
      (proof : P.given hyp e) :
      ExpansionChain P hyp x y
  | eqSymm {x y : P.State} (e : P.Claim)
      (obs : Motion.observe e.val = .equation y.val x.val)
      (proof : P.given hyp e) :
      ExpansionChain P hyp x y
  | firing {x y : P.State} (r : P.Claim)
      (obs : Motion.observe r.val = .step x.val y.val)
      (proof : P.given hyp r) :
      ExpansionChain P hyp x y
  | trans {x y z : P.State}
      (first : ExpansionChain P hyp x y)
      (second : ExpansionChain P hyp y z) :
      ExpansionChain P hyp x z

theorem ExpansionChain.toClosureStep {P : Program} {hyp : P.Claim} {x y : P.State}
    (c : ExpansionChain P hyp x y) :
    (P.dynamics (P.given hyp)).closure.Step x y := by
  induction c with
  | refl x =>
    exact ⟨x, GSLT.MultiStep.refl (S := P.dynamics (P.given hyp)) x, Relation.EqvGen.refl x⟩
  | eqStep e obs proof =>
    exact ⟨_, .refl _, Relation.EqvGen.rel _ _ ⟨e, (P.view_equation e _ _).mpr obs, proof⟩⟩
  | eqSymm e obs proof =>
    exact ⟨_, .refl _, Relation.EqvGen.symm _ _
      (Relation.EqvGen.rel _ _ ⟨e, (P.view_equation e _ _).mpr obs, proof⟩)⟩
  | firing r obs proof =>
    apply GSLT.closure_step_of_step
    exact ⟨_, _, Relation.EqvGen.refl _, ⟨r, (P.view_step r _ _).mpr obs, proof⟩,
      Relation.EqvGen.refl _⟩
  | trans _ _ ih1 ih2 =>
    exact GSLT.closure_step_trans ih1 ih2

theorem expands_of_chains {A B : Submission} (f : Projection A B)
    (chains : ∀ (q : A.Claim) (x y : A.program.State),
      Motion.observe q.val = .step x.val y.val →
      ExpansionChain B.program (f.claim q) (f.point x) (f.point y)) :
    f.expands :=
  fun q x y h => (chains q x y h).toClosureStep

end Mettapedia.GSLT.FamilyInterpretation
