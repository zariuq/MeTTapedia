module

public import Mettapedia.GSLT.Compilation.Correctness.Families.ConeSupport
public import Mettapedia.GSLT.Compilation.Correctness.Observations.FamilyReindexing

/-!
# Search after a declared change of index

A file may place its source stages in different parts of the receiving
diagram. The reader chooses the legs and checks their comparisons.
For a source question use these very legs, including when a component
has more than one hop. The receiving search can discover a new proof,
with its own substitutions, and an independent path for every edge.
These are statements about positive answers at path scale.
-/

@[expose] public section
set_option autoImplicit false

namespace Mettapedia.GSLT.FamilyInterpretation.Problem.Change

open _root_.CategoryTheory
open Mettapedia.GSLT.Compilation.Correctness
open Mettapedia.GSLT.Compilation.Correctness.FamilyReading
open Mettapedia.GSLT.IndexedOperational
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting
open Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation
open PresentedRoutes IndCompiler IndCompiler.Contextual DependentJudgments
open Receiving (ActionOf PositiveImages positive positive_image positive_observed)
open Program (Reads Reading)
open Motion (observe)

open Mettapedia.GSLT.LanguageDef.ModuleSource
open OperationalColimits (Test)

variable {r : ModuleGrammar.Reader} {lookup : String → Option Doc} {q : Inquiry}
    {p : Problem r lookup q} (c : p.Change) {k : Nat}
    (read : p.change = .ok (some c)) (agreement : p.diagram.commutes) (ok : p.verified k)

/-- Each request in the original batch is sent by the map of its
receiving stage. The resulting list has a simultaneous execution
at a checked installation of a module of the target diagram. -/
theorem batch {qs : c.source.Batch} (written : c.source.read = .ok qs)
    {Obj : Type*} {Tm : Obj → Type} {Hom : Obj → Obj → Type} {G : Type}
    (X : Interface.Frames Tm Hom) (a : Obj) (prior : G) :
    let S := c.source.plan.square
    let T := p.plan.square
    let f := c.interpret read agreement ok
    let source := c.source.diagram.positiveFamily c.agreements
      (c.sourceImages (c.confirmed read ok))
    let target := p.diagram.positiveFamily agreement (p.images ok)
    let i := c.source.site
    let j : T.shape.objects.toFinset := ⟨f.landing i.val,T.shape.member _⟩
    let raw := fun l : Fin qs.length => (qs.get l).val
    let received := fun l => (f.leg i.val).claim (raw l)
    (∃ n, source.search S.shape.graph.free S.shape.objects S.shape.nonempty S.shape.edges
      (fun _ => i) raw n) →
    (∃ n, target.search T.shape.graph.free T.shape.objects T.shape.nonempty T.shape.edges
      (fun _ => j) received n) ∧
    ∃ z word legs, T.shape.index.Certified T.shape.objects.toFinset T.shape.edges z word legs ∧
      load r lookup T.vertices.entries[z.name].site = .ok (target.input z).stage ∧
      (target.input z).Witnessed ∧ (target.input z).program.executePlans X a prior
        (fun l => (target.action (legs _ j.property)).claim (received l)) := by
  intro S T f source target i j raw received found
  have sent := f.receive S.shape.graph.free (S.supported c.source.diagram.source.cone)
    T.shape.graph.free (T.supported p.diagram.source.cone)
    S.shape.objects S.shape.nonempty S.shape.edges (fun _ => i) raw
    T.shape.objects T.shape.nonempty T.shape.edges X a prior
    S.shape.inside T.shape.inside (fun _ => j.property)
    (fun l => (c.source.whole_batch written l).1) found
  obtain ⟨searched,z,word,legs,certified,installed,executed⟩ := sent
  exact ⟨searched,z,word,legs,certified,p.diagram.source.readings.installed z.name,installed,executed⟩

/-- The receiving diagram can also answer a graph of positive path
questions with endpoints from different source stages. -/
theorem graph {V : Type*} [Finite V] {m : Nat}
    (origin : V → c.source.plan.square.shape.graph.Index)
    (x : ∀ v, (c.source.diagram.stage (origin v)).State)
    (src dst : Fin m → V) (ask : Fin m → Test) :
    let S := c.source.plan.square
    let T := p.plan.square
    let f := c.interpret read agreement ok
    let source := c.source.diagram.positiveFamily c.agreements
      (c.sourceImages (c.confirmed read ok))
    let target := p.diagram.positiveFamily agreement (p.images ok)
    (∃ n, source.discover .paths S.shape.objects S.shape.nonempty S.shape.edges origin
      (fun _ => S.shape.member _) x src dst ask n) →
    ∃ n, target.discover .paths T.shape.objects T.shape.nonempty T.shape.edges
      (f.landing ∘ origin) (fun _ => T.shape.member _) (fun v => (f.leg (origin v)).state (x v))
      src dst ask n := by
  intro S T f source target
  exact f.discover S.shape.graph.free (S.supported c.source.diagram.source.cone) source.carries_paths
    T.shape.graph.free (T.supported p.diagram.source.cone) target.carries_paths f.paths
    .paths S.shape.objects S.shape.nonempty S.shape.edges origin (fun _ => S.shape.member _) x
    src dst ask T.shape.objects T.shape.nonempty T.shape.edges (fun _ => T.shape.member _)
    S.shape.inside T.shape.inside

#print axioms batch
#print axioms graph

end Mettapedia.GSLT.FamilyInterpretation.Problem.Change
