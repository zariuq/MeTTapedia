module

public import Mettapedia.GSLT.Compilation.Correctness.EndpointInterpretations
public import Mettapedia.GSLT.Compilation.Correctness.AuthoredFilteredSearch
public import Mettapedia.GSLT.Compilation.Correctness.ConversionNames
public import Mettapedia.GSLT.Compilation.Correctness.ListedAnswers

/-!
# Running finite observations in an open diagram of interpretations

Each trial inspects the actual source objects, the paths used, and
the equations cited by those paths. One receiving stage and one
emitted program serve the entire family of questions. Source and
target alphabets can differ along every edge. The trial does not
presuppose that unseen parts of the diagram have been admitted.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.AuthoredStages.Endpoint

open _root_.CategoryTheory
open Mettapedia.CategoryTheory (IndDiagram)
open Mettapedia.OSLF.MeTTaIL Syntax
open Control (OperationSupport)
open Structural (Event)
open Structural.Table (unrestricted)
open IndexedOperational (OperationalTheory OperationalTranslation)
open PresentedRoutes (ArrowEquality DiagramReader)

open PresentedRoutes (NamedGraph)
open PresentedRoutes.NamedGraph.Selection (Response)
open IndexedOperational.OperationalColimits (Test theory inject transport transport_inject)
open Mettapedia.GSLT.Scope.DisparitySearch (diagonal exists_diagonal_eq)

def guide (A : Object) : (here A).Guide :=
  FreeNames.fromProvider _ ⟨fun _ _ _ _ _ => rfl,fun _ _ _ _ _ => rfl,fun _ _ _ _ _ _ => rfl,
    fun _ _ _ _ _ => rfl⟩ [] FreeNames.provider_empty

universe v

variable {V E T : Type} [DecidableEq V] {G : NamedGraph V E}
    {read : DiagramReader T E equality} (s : G.Selection read)
    (sites : List G.Index) (occupied : sites ≠ []) (links : List Nat)
    {P : Type v} {m : Nat} (origin : P → G.Index) (inside : ∀ i, origin i ∈ sites.toFinset)
    (terms : P → Pattern) (src dst : Fin m → P) (query : Fin m → Test)

def expressionAt (a : Response s sites) (i : P) : Pattern :=
  (a.arrival.map ⟨origin i,inside i⟩).1.hom.mapTerm (terms i)

def passes (a : Response s sites) : Bool :=
  (guide (a.atTarget s sites)).batch
    (expressionAt s sites origin inside terms a ∘ src)
    (expressionAt s sites origin inside terms a ∘ dst) query a.depth

def answer := s.answer sites occupied links (passes s sites origin inside terms src dst query)

theorem localResult {rank : Nat} {a : Response s sites}
    (hit : answer s sites occupied links origin inside terms src dst query rank = some a) :
    G.presentation.Inside sites.toFinset links ∧
    (∃ words, G.presentation.Certified sites.toFinset links a.receiver words a.paths) ∧
    Run (forget.obj (a.atTarget s sites))
      (expressionAt s sites origin inside terms a ∘ src)
      (expressionAt s sites origin inside terms a ∘ dst) query := by
  obtain ⟨inside,used,checked⟩ := s.inspected sites occupied links _ hit
  exact ⟨inside,used,(Stage.Guide.batch_run _ _ _ (guide _)).mp ⟨a.depth,checked⟩⟩

variable (h : s.Accepted)

include h in
theorem agrees (rank : Nat) :
    (answer s sites occupied links origin inside terms src dst query rank).isSome =
      Network.search G.presentation (h.system ⋙ forget) (fun i => guide (h.system.obj i))
        sites occupied links origin inside terms src dst query rank :=
  s.same sites occupied links _ h rank

variable [Finite P] (contained : G.presentation.Inside sites.toFinset links)

include contained in
theorem complete :
    (∃ n, (answer s sites occupied links origin inside terms src dst query n).isSome) ↔
      ∀ e, (query e).holds (theory (h.diagram.F ⋙ original))
        (inject (h.diagram.F ⋙ original) (G.presentation.project.obj (origin (src e))) (terms (src e)))
        (inject (h.diagram.F ⋙ original) (G.presentation.project.obj (origin (dst e))) (terms (dst e))) := by
  simp only [agrees s sites occupied links origin inside terms src dst query h]
  erw [Network.search_iff,and_iff_right contained]
  refine Iff.trans ?_ (G.presentation.network G.free h.cones (h.diagram.F ⋙ original)
    contained origin inside terms src dst query).symm
  exact exists_congr fun k => exists_congr fun w => exists_congr fun u =>
    and_congr_right (fun _ => ((here (h.system.obj k)).one_program _ _ _).symm)

include contained in
theorem executed :
    (∃ n, (answer s sites occupied links origin inside terms src dst query n).isSome) ↔
      ∀ e, (query e).holds (theory (h.diagram.F ⋙ emitted))
        (inject (h.diagram.F ⋙ emitted) (G.presentation.project.obj (origin (src e))) (terms (src e)))
        (inject (h.diagram.F ⋙ emitted) (G.presentation.project.obj (origin (dst e))) (terms (dst e))) := by
  refine (complete s sites occupied links origin inside terms src dst query h contained).trans ?_
  exact graph_iff (IndDiagram.mapDiagram forget h.diagram)
    (fun p => G.presentation.project.obj (origin p)) terms src dst query

include contained in
theorem carry {X : IndDiagram Object} (stage : P → X.I)
    (given : ∀ e, (query e).holds (theory (X.F ⋙ emitted))
      (inject (X.F ⋙ emitted) (stage (src e)) (terms (src e)))
      (inject (X.F ⋙ emitted) (stage (dst e)) (terms (dst e))))
    (map : X.value ⟶ h.diagram.value)
    (leg : ∀ v, X.F.obj (stage v) ⟶ h.system.obj (origin v))
    (rep : ∀ v, IndDiagram.Represents map (stage v)
      (G.presentation.project.obj (origin v)) (leg v)) :
    ∃ n, (answer s sites occupied links origin inside
      (fun v => (leg v).hom.mapTerm (terms v)) src dst query n).isSome := by
  apply (executed s sites occupied links origin inside _ src dst query h contained).mpr
  intro e
  have yes := (query e).carry (transport emitted map) (given e)
  erw [transport_inject emitted (rep (src e)),transport_inject emitted (rep (dst e))] at yes
  exact yes

#print axioms complete
#print axioms executed
#print axioms carry

#print axioms localResult
#print axioms agrees

end Mettapedia.GSLT.Compilation.Correctness.AuthoredStages.Endpoint
