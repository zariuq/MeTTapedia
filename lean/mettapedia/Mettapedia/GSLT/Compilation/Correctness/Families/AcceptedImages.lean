module

public import Mettapedia.GSLT.Compilation.Correctness.Families.RuleImageSearch
public import Mettapedia.GSLT.Compilation.Correctness.Families.IndTransform

/-!
# Images of inferences along accepted arrows

A receiving derivation may replace a step by a path of any length. At
this scale every accepted arrow transports the positive statements.
For a use of an inference with established inputs the receiving program
finds a plan. The plan retains the endpoints when the step disappears.

Under the stronger check for open derivations the search transports the
original rule instances, with arbitrary local hypotheses. The same
finite bound can be used for all the proof lines of a particular step,
equation or run. If a source step is lost this stronger property fails,
even if the path search succeeds.
-/

@[expose] public section
set_option autoImplicit false

namespace Mettapedia.GSLT.FamilyInterpretation

open _root_.CategoryTheory
open Mettapedia.GSLT.Compilation.Correctness
open Mettapedia.GSLT.Compilation.Correctness.FamilyReading
open Mettapedia.GSLT.LanguageDef.ModuleSource
open Mettapedia.GSLT.IndexedOperational.OperationalColimits (Test)
open PresentedRoutes IndCompiler IndCompiler.Contextual DependentJudgments
open Receiving (ActionOf positive)
open Mettapedia.GSLT.FamilyInterpretation.Positive (statements)

local instance statementEq (A : Program) : DecidableEq (statements A).Judgment :=
  inferInstanceAs (DecidableEq A.Claim)

section Paths

variable {A B : Program} {a : ActionOf A B}

/-- Rule uses in the source program and open proofs at the path scale.
A structural condition is a premise that must hold at the source. It
does not by itself assert that two objects stay distinct later. -/
structure PathImagesOf (a : ActionOf A B) : Prop where
  use : ∀ x l ps, A.read x l = some ps → (∀ p ∈ ps, A.closed p) → positive A x →
    ∃ qs k, B.tryPlan (a.claim x) qs k
  proofs : (Positive.code A).Transfers (Positive.code B) a.claim

/-- Only the map on statements is needed. It fixes no particular
proof of any claim. The first field searches the full target program. -/
theorem path_images (g : statements A ⟶ statements B) (same : g.map = a.claim) :
    PathImagesOf a where
  use x l ps read known pos := by
    have proof : A.system.Holds x :=
      .infer ((A.presents x ps).mpr ⟨l,read⟩) fun p hp => (A.closed_iff p).mp (known p hp)
    have holds := g.holds ((Positive.statements_iff A x).mpr
      ⟨pos, .proved ((A.closed_iff x).mpr proof)⟩)
    rw [same] at holds
    exact (B.tryPlan_iff _).mpr ((Positive.statements_iff B _).mp holds).2
  proofs := ((Positive.code A).transfers_iff (Positive.code B) a.claim).mpr ⟨g,same⟩

/-- A leg of a change of index may use several intermediate languages. -/
theorem Positive.Route.path_images (leg : Positive.Route a) : PathImagesOf a :=
  FamilyInterpretation.path_images leg.translation rfl

end Paths

section Open

variable {s t : Submission} (a : ActionOf s.program t.program)

/-- For the original programs, the search succeeds on every given
proof exactly when every open inference has an image. -/
theorem transfers_iff_images :
    s.program.code.Transfers t.program.code a.claim ↔ Images s t a.claim := by
  rw [Code.transfers_iff, images_iff]
  exact ⟨fun ⟨g,eq⟩ => ⟨InducedCategory.homMk g,eq⟩,
    fun ⟨g,eq⟩ => ⟨systems.map g,eq⟩⟩

/-- The action on endpoints is the one read from the operator images. -/
def proofMap (all : Images s t a.claim) : Projection s t where
  claim := a.claim
  images := all
  point := a.state
  law := Positive.maps_equation a

theorem proofMap_steps (all : Images s t a.claim) : (proofMap a all).preservesSteps := by
  intro q x y seen
  change Motion.observe (a.claim q).val = .step (a.state x).val (a.state y).val
  rw [Receiving.ActionOf.shape, seen]
  rfl

/-- Every packet in the given evidence is transported by the same
finite search bound. Conversions, and the number and order of actions,
are retained by `evidenceAt`. -/
theorem evidence_eventually (all : Images s t a.claim)
    {test : Test} {x y : s.program.State} {w : s.program.Evidence test}
    (given : s.program.verify x y test w) :
    ∃ k, ∀ n ≥ k,
      let image := s.program.code.imageAt t.program.code a.claim n
      let project := proofMap a all
      project.Carries image (s.program.proofs test w) ∧
      t.program.verify (a.state x) (a.state y) test (project.evidenceAt image test w) := by
  have ready (p : s.program.Packet) (_ : p ∈ s.program.proofs test w) :
      ∃ k, ∀ n ≥ k, s.program.code.ready t.program.code a.claim p.2 n := by
    obtain ⟨_, ok⟩ := (proofMap a all).all_carried
    exact s.program.code.eventually_ready t.program.code a.claim (ok [p] p List.mem_cons_self)
  obtain ⟨k, every⟩ := Motion.OpenSearch.commonRank (s.program.proofs test w)
    (fun p n => s.program.code.ready t.program.code a.claim p.2 n) ready
  refine ⟨k, fun n le => ?_⟩
  have images : (proofMap a all).Carries (s.program.code.imageAt t.program.code a.claim n)
      (s.program.proofs test w) := fun p mem =>
    s.program.code.images_of_ready t.program.code a.claim (every n le p mem)
  exact ⟨images, Projection.given_evidence (proofMap_steps a all) given images⟩

/-- A disappearing step rules out carrying every open proof, even if
its two endpoints are still connected by a path. -/
theorem cannot_transfer_step {x y : s.program.State} (step : s.program.sourceGraph.Step x y)
    (lost : ¬ t.program.sourceGraph.Step (a.state x) (a.state y)) :
    ¬s.program.code.Transfers t.program.code a.claim := by
  intro transfers
  have all := (transfers_iff_images a).mp transfers
  exact lost ((proofMap a all).operational (proofMap_steps a all) |>.mapStep step)

end Open

namespace Positive.Family

variable {J : Type} [SmallCategory J] [DecidableEq J] {P : Presentation J}
    (F : Family P) (free : P.Free) {i j : J}

include free in
theorem path_images (u : i ⟶ j) : PathImagesOf (F.action u) :=
  FamilyInterpretation.path_images ((F.stages free).map u) rfl

include free in
theorem open_images (all : F.Open) (u : i ⟶ j) :
    Images (F.input i) (F.input j) (F.action u).claim :=
  (open_iff_images _).mp (F.open_route free all u)

end Positive.Family

namespace Problem

variable {r : ModuleGrammar.Reader} {lookup : String → Option Doc} {q : Inquiry}
    (p : Problem r lookup q) {qs : p.Batch} {k : Nat}
    {i j : p.plan.square.shape.graph.Index}

/-- Every path in the accepted receiving diagram, including paths
whose labels do not appear in the question. -/
theorem path_images (ok : p.read = .ok qs) (yes : p.verified k) (u : i ⟶ j) :
    PathImagesOf (p.diagram.path u) :=
  (p.family ok yes).path_images p.plan.square.shape.graph.free u

theorem open_images (ok : p.read = .ok qs) (yes : p.verified k)
    (strict : p.diagram.allLinks Receiving.openAt k) (u : i ⟶ j) :
    Images (p.diagram.source.readings.input i.name) (p.diagram.source.readings.input j.name)
      (p.diagram.path u).claim :=
  (p.family ok yes).open_images p.plan.square.shape.graph.free
    (p.diagram.open_family (p.diagram.open_actions strict) (p.accepted ok).1) u

/-- The maps of a change of index are checked on all their links. -/
theorem leg_images (ok : p.read = .ok qs) (yes : p.verified k)
    (c : p.Change) (chosen : p.change = .ok (some c))
    (v : c.source.plan.square.shape.graph.Index) :
    PathImagesOf ((c.interpret chosen (p.accepted ok).1 yes).leg v) :=
  ((c.interpret chosen (p.accepted ok).1 yes).justified v).path_images

end Problem

#print axioms transfers_iff_images
#print axioms evidence_eventually
#print axioms cannot_transfer_step
#print axioms Problem.path_images
#print axioms Problem.open_images
#print axioms Problem.leg_images

end Mettapedia.GSLT.FamilyInterpretation

namespace Mettapedia.GSLT.Compilation.Correctness.FamilyReading.Accepted

open _root_.CategoryTheory
open Mettapedia.GSLT.LanguageDef.ModuleSource
open Mettapedia.GSLT.FamilyInterpretation
open IndCompiler.Contextual

variable {r : ModuleGrammar.Reader} {lookup : String → Option Document}
    {file family request : String} {p : Posed r lookup file family request} {c : Component}
    (a : Accepted p c) {i j : a.diagram.receiver.J}

/-- In a listing the arrows may be generated at arbitrarily late
indices. Each composite is covered without any bound on those indices. -/
theorem path_images (u : i ⟶ j) : PathImagesOf (a.diagram.receiver.family.action u) :=
  a.diagram.receiver.family.path_images a.diagram.receiver.free u

theorem open_images (strict : a.diagram.strict) (u : i ⟶ j) :
    Images (a.diagram.receiver.family.input i) (a.diagram.receiver.family.input j)
      (a.diagram.receiver.family.action u).claim :=
  a.diagram.receiver.family.open_images a.diagram.receiver.free (a.diagram.family_open strict) u

#print axioms path_images
#print axioms open_images

end Mettapedia.GSLT.Compilation.Correctness.FamilyReading.Accepted
