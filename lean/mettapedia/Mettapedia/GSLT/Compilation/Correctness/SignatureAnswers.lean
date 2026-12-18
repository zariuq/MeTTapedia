module

public import Mettapedia.GSLT.Compilation.Correctness.SignatureTransfers

/-!
# Positive observations after a change of presentation

Each source term may come from its own declaration and travel along
its own interpretation. All observations on their images must use
the same cone. A finite request can supply the cone or enumerate it.

Any ind-morphism preserves success. Reflection at both specified
endpoints follows for isomorphisms, in particular final reindexings.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.AuthoredStages.Signature

open _root_.CategoryTheory
open Mettapedia.CategoryTheory (IndDiagram)
open Mettapedia.OSLF.MeTTaIL Syntax
open Control (Alphabet OperationSupport)
open IndexedOperational (OperationalTheory OperationalTranslation)
open PresentedRoutes (ArrowEquality DiagramReader)

open Control.FairOccurrenceEnumeration (Enumerates boundedEndpoints endpoints_enumerate)
open IndexedOperational.OperationalColimits (Test)

open PresentedRoutes (NamedGraph Words)
open PresentedRoutes.NamedGraph.Selection (Response vertex)
open IndexedOperational.OperationalColimits (inject theory transport transport_inject inverse_term)

open PresentedRoutes.NamedGraph.Selection (LocalMaps)
open Mettapedia.CategoryTheory.IndDiagram (Represents)

universe v

variable {V W U E D R S T F : Type}
  {source : DiagramReader S E equality} {target : DiagramReader T D equality}
  {after : DiagramReader F R equality}
  {G : NamedGraph V E} {H : NamedGraph W D} {K : NamedGraph U R}
  {s : G.Selection source} {t : H.Selection target} {r : K.Selection after}
  (a : LocalMaps s t)

variable [DecidableEq W] (sites : List H.Index) (ne : sites ≠ []) (links : List Nat)
    {P : Type v} [Fintype P] (origin : P → G.Index)
    (inside : ∀ i, a.destination (origin i) ∈ sites.toFinset)
    (terms : P → Pattern) {m : Nat} (src dst : Fin m → P) (query : Fin m → Test)

def request (rank : Nat) :=
  (transferAll a origin terms).bind fun ys =>
    answer t sites ne links (a.destination ∘ origin) inside ys src dst query rank

def present (words : Words H.Index links) (depth : Nat) :=
  (transferAll a origin terms).bind fun ys =>
    submit t sites ne links (a.destination ∘ origin) inside ys src dst query words depth

theorem enumerable :
    (∃ w d, (present a sites ne links origin inside terms src dst query w d).isSome) ↔
      ∃ rank, (request a sites ne links origin inside terms src dst query rank).isSome := by
  unfold request present
  cases transferAll a origin terms with
  | none => simp
  | some ys => exact t.submits_iff sites ne links _

variable [DecidableEq V] (X : s.Accepted) (Y : t.Accepted)
  (contained : H.presentation.Inside sites.toFinset links)
  (xs : ∀ i, Expression (X.system.obj (origin i)))

include contained in
theorem images {f : X.diagram.value ⟶ Y.diagram.value} (acts : a.realizes X Y f) :
    (∃ rank, (request a sites ne links origin inside (fun i => (xs i).val) src dst query rank).isSome) ↔
      ∀ e, (query e).holds (theory (Y.diagram.F ⋙ emitted))
        ((transport emitted f).mapTerm (point X _ (xs (src e))))
        ((transport emitted f).mapTerm (point X _ (xs (dst e)))) := by
  obtain ⟨ys,issued,same⟩ := deliver a origin X Y f acts xs
  simp only [request,issued,Option.bind_some,← same]
  exact executed t sites ne links (a.destination ∘ origin) inside src dst query Y ys contained

include contained in
theorem preserve {f : X.diagram.value ⟶ Y.diagram.value} (acts : a.realizes X Y f)
    (positive : ∀ e, (query e).holds (theory (X.diagram.F ⋙ emitted))
      (point X _ (xs (src e))) (point X _ (xs (dst e)))) :
    ∃ rank, (request a sites ne links origin inside (fun i => (xs i).val) src dst query rank).isSome :=
  (images a sites ne links origin inside src dst query X Y contained xs acts).mpr
    fun e => (query e).carry (transport emitted f) (positive e)

include contained in
theorem reflect (e : X.diagram.value ≅ Y.diagram.value) (acts : a.realizes X Y e.hom) :
    (∃ rank, (request a sites ne links origin inside (fun i => (xs i).val) src dst query rank).isSome) ↔
      ∀ e, (query e).holds (theory (X.diagram.F ⋙ emitted))
        (point X _ (xs (src e))) (point X _ (xs (dst e))) := by
  refine ⟨fun hit i => ?_,preserve a sites ne links origin inside src dst query X Y contained xs acts⟩
  have yes := (images a sites ne links origin inside src dst query X Y contained xs acts).mp hit i
  have back := (query i).carry (transport emitted e.inv) yes
  rw [inverse_term,inverse_term] at back
  exact back

include contained in
theorem independent (b : LocalMaps s t) (sites' : List H.Index) (ne' : sites' ≠ []) (links' : List Nat)
    (inside' : ∀ i, b.destination (origin i) ∈ sites'.toFinset)
    (contained' : H.presentation.Inside sites'.toFinset links')
    {f : X.diagram.value ⟶ Y.diagram.value} (first : a.realizes X Y f) (other : b.realizes X Y f) :
    (∃ rank, (request a sites ne links origin inside (fun i => (xs i).val) src dst query rank).isSome) ↔
      ∃ rank, (request b sites' ne' links' origin inside' (fun i => (xs i).val) src dst query rank).isSome :=
  (images a sites ne links origin inside src dst query X Y contained xs first).trans
    (images b sites' ne' links' origin inside' src dst query X Y contained' xs other).symm

#print axioms enumerable
#print axioms images
#print axioms preserve
#print axioms reflect
#print axioms independent

end Mettapedia.GSLT.Compilation.Correctness.AuthoredStages.Signature
