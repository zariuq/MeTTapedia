module

public import Mettapedia.GSLT.Compilation.Correctness.Families.DeclaredActions
public import Mettapedia.GSLT.Compilation.Correctness.Interpretations.OperatorSubstitutionRegistryLaws
public import Mettapedia.GSLT.Compilation.Correctness.Execution.OpenRuleImages

/-!
# From checked words to the laws of a diagram

Agreement of the two composite tables gives equality on arbitrary typed
sequents. In particular it gives equality on the two copies of a state
in a reflexive equation. This yields the coherence law for states as well
as for claims. Only the preservation of rules remains specific to the
kind of interpretation being used.
-/

@[expose] public section
set_option autoImplicit false

namespace Mettapedia.GSLT.FamilyInterpretation

open _root_.CategoryTheory
open Mettapedia.GSLT.LanguageDef.ModuleSource
open Mettapedia.GSLT.Compilation.Correctness
open Mettapedia.GSLT.Compilation.Correctness.FamilyReading
open Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation
open PresentedRoutes IndCompiler IndCompiler.Contextual DependentJudgments
open FamilyReading.Receiving (Plan ActionOf MapOf)

namespace TypedDiagram

variable {r : ModuleGrammar.Reader} {lookup : String → Option Doc} {n : Nat}
    {plan : Plan n} (D : TypedDiagram r lookup plan)

theorem identity_typed (x : Submission) :
    OpenAction.Typed x.program.root.signature x.program.root.signature
      (OpenAction.identity x.program.root.judgments) where
  constants := OperatorSubstitution.signature_iff.mp
    (OperatorSubstitution.identity_checked x.stage.formed)
  fields i j := by
    change FormationSensitive.Typing (rules x.program.root.entry)
      (ConstantExpansion.expandCtx (fun a => .const a)
        (x.program.root.judgments.get i).telescope) _ _
    rw [OpenAction.identity_ctx]
    simpa [OpenAction.identity,ids] using
      (FormationSensitive.Typing.var (R := rules x.program.root.entry)
        (Γ := (x.program.root.judgments.get i).telescope) j)

theorem along_typed {i j : plan.square.shape.graph.Index} (u : i ⟶ j) :
    OpenAction.Typed (D.stage i).root.signature (D.stage j).root.signature (D.along u) :=
  @Quiver.Path.rec plan.square.shape.graph.Vertex plan.square.shape.graph.instQuiverVertex i
    (fun t (p : i ⟶ t) =>
      OpenAction.Typed (D.stage i).root.signature (D.stage t).root.signature (D.along p))
    (identity_typed (D.source.readings.input i.name))
    (fun _ e ih => ih.compose (D.atLink e).property) j u

def path {i j : plan.square.shape.graph.Index} (u : i ⟶ j) :
    ActionOf (D.stage i) (D.stage j) := ⟨_,D.along_typed u⟩

theorem path_comp {i j k : plan.square.shape.graph.Index} (u : i ⟶ j) (v : j ⟶ k)
    (q : (D.stage i).Claim) :
    (D.path (u ≫ v)).claim q = (D.path v).claim ((D.path u).claim q) :=
  Subtype.ext (D.composite u v q.val)

theorem path_law {i j : plan.square.shape.graph.Index} (u v : i ⟶ j)
    (same : OpenAction.agree (D.stage i).root.entry (D.along u) (D.along v))
    (q : (D.stage i).Claim) : (D.path u).claim q = (D.path v).claim q :=
  Subtype.ext (OpenAction.Agreement.sequent same q.property)

theorem descends (ok : D.commutes) {i j : plan.square.shape.graph.Index}
    (u v : i ⟶ j) (rel : plan.square.shape.index.relation u v) (q : (D.stage i).Claim) :
    (D.path u).claim q = (D.path v).claim q := by
  obtain ⟨k,w,z,listed,left,right⟩ := rel
  obtain ⟨e,he,eq⟩ := Option.map_eq_some_iff.mp listed
  cases e
  cases eq
  obtain ⟨a,b,ha,hb,same⟩ := D.commutes_at ok he
  cases eq_of_heq (Sigma.mk.inj (Option.some.inj (left.symm.trans ha))).2
  cases eq_of_heq (Sigma.mk.inj (Option.some.inj (right.symm.trans hb))).2
  exact D.path_law _ _ same q

theorem equation {i j : plan.square.shape.graph.Index} (u : i ⟶ j)
    (q : (D.stage i).Claim) (x y : (D.stage i).State)
    (seen : Motion.observe q.val = .equation x.val y.val) :
    Motion.observe ((D.path u).claim q).val =
      .equation ((D.path u).state x).val ((D.path u).state y).val := by
  rw [Receiving.ActionOf.shape,seen]
  rfl

theorem state_comp {i j k : plan.square.shape.graph.Index} (u : i ⟶ j) (v : j ⟶ k)
    (x : (D.stage i).State) :
    (D.path (u ≫ v)).state x = (D.path v).state ((D.path u).state x) :=
  point_eq_of_claim_eq (A := D.source.readings.input i.name)
    (B := D.source.readings.input k.name)
    (claim₂ := fun q => (D.path v).claim ((D.path u).claim q))
    (point₂ := fun p => (D.path v).state ((D.path u).state p))
    (D.equation (u ≫ v))
    (fun q a b h => D.equation v _ _ _ (D.equation u q a b h))
    (D.path_comp u v) x

theorem state_law (ok : D.commutes) {i j : plan.square.shape.graph.Index}
    (u v : i ⟶ j) (rel : plan.square.shape.index.relation u v) (x : (D.stage i).State) :
    (D.path u).state x = (D.path v).state x :=
  point_eq_of_claim_eq (A := D.source.readings.input i.name)
    (B := D.source.readings.input j.name) (D.equation u) (D.equation v)
    (D.descends ok u v rel) x

/-- The rule part of a strict interpretation. An edge that takes one
proper step to a path instead uses path observations. -/
def Strict : Prop :=
  ∀ {i j : plan.square.shape.graph.Index} (u : plan.square.shape.graph.Link i j),
    RuleObligations (D.source.readings.input i.name) (D.source.readings.input j.name)
      (D.atLink u).claim

variable {D} (rules : D.Strict)

def generators : D.source.readings.GeneratorImages
    (Receiving.interpret r plan.square.vertices.first D.rank) where
  send u := (D.atLink u).claim
  written := D.written _
  instances u := (rules u).toIssued

theorem path_eq {i j : plan.square.shape.graph.Index} (u : i ⟶ j) (q : (D.stage i).Claim) :
    (generators rules).applyPath u q = (D.path u).claim q := by
  let G := generators rules
  have gen {a b : plan.square.shape.graph.Index} (e : plan.square.shape.graph.Link a b)
      (x : (D.stage a).Claim) :
      G.applyPath ((Paths.of _).map e) x = (D.atLink e).claim x :=
    Except.ok.inj ((G.at_generator e x).symm.trans (D.written _ e x))
  exact @Quiver.Path.rec plan.square.shape.graph.Vertex plan.square.shape.graph.instQuiverVertex i
    (fun t (p : i ⟶ t) => G.applyPath p q = (D.path p).claim q)
    (by
      change G.applyPath (𝟙 i) q = (D.path (𝟙 i)).claim q
      unfold Readings.GeneratorImages.applyPath
      erw [G.paths.map_id]
      exact Subtype.ext (D.unit i q.val).symm)
    (fun p e ih => by
      change G.applyPath (p ≫ (Paths.of _).map e) q = _
      have compose : G.applyPath (p ≫ (Paths.of _).map e) q =
          G.applyPath ((Paths.of _).map e) (G.applyPath p q) := by
        unfold Readings.GeneratorImages.applyPath
        erw [G.paths.map_comp]
        rfl
      refine compose.trans ((gen e _).trans ((congrArg (D.atLink e).claim ih).trans ?_))
      exact Subtype.ext ((D.along p).composite_sequent (D.atLink e).val q.val).symm)
    j u

theorem laws (ok : D.commutes) : (generators rules).Laws where
  check k e written := by
    obtain ⟨l,r,hl,hr,same⟩ := D.commutes_at ok written
    exact ⟨l,r,hl,hr,fun q => (path_eq rules l q).trans
      ((D.path_law l r same q).trans (path_eq rules r q).symm)⟩

def actions (ok : D.commutes) : Actions plan.square.shape.index :=
  (generators rules).actions (laws rules ok)

def observations (ok : D.commutes) : ObservationAction (actions rules ok) where
  point u := (D.path u).state
  unit i x := by
    have same := D.equation (𝟙 i) _ _ _ (reflClaim_observe (D.stage i) x)
    rw [show (D.path (𝟙 i)).claim (reflClaim (D.stage i) x) = reflClaim (D.stage i) x from
      Subtype.ext (D.unit i _)] at same
    exact Subtype.ext (PathPremises.Shape.equation.inj same.symm).1
  join := D.state_comp
  agree := D.state_law ok
  law p _ q x y seen := by
    change Motion.observe ((generators rules).applyPath p q).val = _
    erw [path_eq rules p q]
    exact D.equation p q x y seen

theorem proper (ok : D.commutes) :
    (observations rules ok).single plan.square.shape.graph.free := by
  intro i j p _ q x y seen
  change Motion.observe ((generators rules).applyPath p q).val = _
  erw [path_eq rules p q,Receiving.ActionOf.shape,seen]
  rfl

#print axioms descends
#print axioms laws
#print axioms observations
#print axioms proper

end TypedDiagram
end Mettapedia.GSLT.FamilyInterpretation
