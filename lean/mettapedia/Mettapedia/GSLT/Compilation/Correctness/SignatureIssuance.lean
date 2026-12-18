module

public import Mettapedia.GSLT.Compilation.Correctness.SignaturePrograms
public import Mettapedia.GSLT.Compilation.Correctness.SignatureAnswers

/-!
# A single issued program at a receiving cone

One successful search identifies the actual receiver and syntax of
the supporting program. Every address in each computation belongs to
that program. This conclusion needs only the local readings inspected
by the search.

With filteredness and admission of the two presentations, the same
procedure is exact for positive observations of the transferred states.
The criterion allows an identification to create new coincidences.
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

theorem received {rank : Nat} {out : Response t sites}
    (hit : request a sites ne links origin inside terms src dst query rank = some out) :
    ∃ ys, transferAll a origin terms = some ys ∧
      H.presentation.Inside sites.toFinset links ∧
      (∃ words, H.presentation.Certified sites.toFinset links out.receiver words out.paths) ∧
      ∃ first last : Fin m → Expression (out.atTarget t sites),
        (∀ i, image t sites (a.destination ∘ origin) inside ys out (src i) = some (first i) ∧
          image t sites (a.destination ∘ origin) inside ys out (dst i) = some (last i)) ∧
        Library (show Object from out.atTarget t sites) first last query := by
  obtain ⟨ys,sent,leg⟩ := Option.bind_eq_some_iff.mp hit
  obtain ⟨valid,checked,passed⟩ := localResult t sites ne links (a.destination ∘ origin) inside
    ys src dst query leg
  choose first last seen using passed
  exact ⟨ys,sent,valid,checked,first,last,
    fun i => ⟨(seen i).1,(seen i).2.1⟩,(execution_iff ..).mpr (fun i => (seen i).2.2)⟩

variable (Y : t.Accepted) (contained : H.presentation.Inside sites.toFinset links)

include contained in
theorem supported :
    (∃ n, (request a sites ne links origin inside terms src dst query n).isSome) ↔
      ∃ ys : ∀ i, Expression (Y.system.obj (a.destination (origin i))),
        transferAll a origin terms = some (fun i => (ys i).val) ∧
        Together query Y.diagram (H.presentation.project.obj ∘ a.destination ∘ origin) ys src dst := by
  constructor
  · rintro ⟨rank,found⟩
    obtain ⟨out,h⟩ := Option.isSome_iff_exists.mp found
    obtain ⟨vals,sent,hit⟩ := Option.bind_eq_some_iff.mp h
    choose legs args known using fun i => (transferred_iff a _ _ _).mp
      ((transferAll_iff a origin terms vals).mp sent i)
    let ys (i) : Expression (Y.system.obj (a.destination (origin i))) :=
      (legs i).arrow.1.hom.mapTerm (args i)
    have same : vals = fun i => (ys i).val := funext fun i => (known i).2.2
    subst vals
    exact ⟨ys,sent,(compiled_iff ..).mp
      ((executed t sites ne links (a.destination ∘ origin) inside src dst query Y ys contained).mp
        ⟨rank,Option.isSome_iff_exists.mpr ⟨out,hit⟩⟩)⟩
  · rintro ⟨ys,sent,one⟩
    simp only [request,sent,Option.bind_some]
    exact (executed t sites ne links (a.destination ∘ origin) inside src dst query Y ys contained).mpr
      ((compiled_iff ..).mpr one)

variable [DecidableEq V] (X : s.Accepted)
  (xs : ∀ i, Expression (X.system.obj (origin i)))

include contained in
theorem search_after {f : X.diagram.value ⟶ Y.diagram.value} (acts : a.realizes X Y f)
    (given : Together query X.diagram (G.presentation.project.obj ∘ origin) xs src dst) :
    ∃ n, (request a sites ne links origin inside (fun i => (xs i).val) src dst query n).isSome :=
  preserve a sites ne links origin inside src dst query X Y contained xs acts
    ((compiled_iff ..).mpr given)

#print axioms received
#print axioms supported
#print axioms search_after

end Mettapedia.GSLT.Compilation.Correctness.AuthoredStages.Signature
