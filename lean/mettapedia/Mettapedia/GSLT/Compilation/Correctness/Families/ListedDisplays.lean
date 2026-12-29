module

public import Mettapedia.GSLT.Compilation.Correctness.Families.DisplayRoutes
public import Mettapedia.GSLT.Compilation.Correctness.Families.EffectiveQuestions

/-!
# Each arrow of an accepted family keeps the ways to write a point

A point can be written in many ways: its sort and its value as any term with the same normal form, its assumptions in
any order. Two ways to write one point go to two ways to write its image, along each arrow that the reader accepts.
This holds for the arrows of a written diagram (`TypedDiagram.keeps_displays`) and for the arrows that a function lists
(`Diagram.keeps_displays`), whether they are finitely many, repeat one interpretation, or add to a table at each index.
So the points of all stages can be compared as a modal question compares them, and nothing has to be asked of the
family for it.
-/

@[expose] public section
set_option autoImplicit false

namespace Mettapedia.GSLT.FamilyInterpretation

open _root_.CategoryTheory
open Mettapedia.GSLT.LanguageDef.ModuleSource
open Mettapedia.GSLT.Compilation.Correctness
open Mettapedia.GSLT.Compilation.Correctness.FamilyReading
open Mettapedia.GSLT.Control.ListedStageRoutes (listed)
open Mettapedia.Languages.MeTTa.OSLFCore (Atom)
open PresentedRoutes IndCompiler.Contextual DependentJudgments
open Receiving (Plan)
open LbnfDecode (Decode)
open SortReadback (bind_ok)

/-- **Each accepted arrow of a written diagram keeps the ways to write a point.** -/
theorem TypedDiagram.keeps_displays {r : ModuleGrammar.Reader} {lookup : String → Option Doc} {n : Nat} {plan : Plan n}
    (D : TypedDiagram r lookup plan) {k : Nat} (yes : D.allLinks Receiving.admits k) (commute : D.commutes)
    {i j : plan.square.shape.graph.Index} (u : i ⟶ j) (given : listed plan.square.shape.index.arrows u) :
    Receiving.KeepsDisplays ((D.positiveFamily commute (D.checked yes)).action u) := by
  refine D.at_listed (fun a => Receiving.KeepsDisplays a) (fun {i j} e => ?_) u given
  obtain ⟨h, here, tests⟩ := D.at_arrow yes e
  obtain ⟨h', known, _, parsed⟩ := D.atLink_source e
  cases Option.some.inj (known.symm.trans here)
  exact Receiving.admitted_displays (Receiving.atRank_iff.mp parsed).1 (D.source.readings.input i.name).stage.formed
    tests

/-- The test of one interpretation is enough. -/
theorem Interpreted.keeps_displays {r : ModuleGrammar.Reader} {k : Nat} {x y : Submission} {label : Atom}
    {a : Interpreted r x y label} (ok : Interpreted.atRank r k x y label = .ok a) :
    Receiving.KeepsDisplays a.action := by
  unfold Interpreted.atRank at ok
  obtain ⟨⟨hop, read⟩, _, ok⟩ := bind_ok ok
  dsimp only at ok
  split at ok
  · contradiction
  · rename_i b typed
    split at ok
    · rename_i tests
      cases Except.ok.inj ok
      exact Receiving.admitted_displays (Receiving.atRank_iff.mp typed).1 x.stage.formed tests
    · contradiction

theorem Step.between_displays {r : ModuleGrammar.Reader} {language : Vertex → Decode Submission}
    (s : Step r language) {p q : Place language} (a : s.source = p) (b : s.target = q)
    (kept : Receiving.KeepsDisplays s.map.action) : Receiving.KeepsDisplays (s.between a b) := by
  subst a b
  exact kept

namespace Listing

variable {r : ModuleGrammar.Reader} {lookup : String → Option Doc}

/-- Each interpretation of the listing keeps the ways to write a point. -/
def KeepsDisplays (L : Listing r lookup) : Prop :=
  ∀ {n : Nat} {s : Step r L.language}, L.found n = some s → Receiving.KeepsDisplays s.map.action

/-- Then so does each generating arrow of its diagram. -/
theorem KeepsDisplays.along {L : Listing r lookup} (each : L.KeepsDisplays) {i j : L.graph.Index} (u : i ⟶ j)
    (given : listed L.graph.presentation.arrows u) : Receiving.KeepsDisplays (L.graphFamily.along u) := by
  obtain ⟨k, hk⟩ := given
  change (Encodable.decode₂ (PresentedRoutes.Edge (NamedGraph.Vertex L.graph)) k).map PresentedRoutes.Edge.lift =
    some ⟨i, j, u⟩ at hk
  obtain ⟨⟨a, b, e⟩, _, eq⟩ := Option.map_eq_some_iff.mp hk
  cases eq
  change Receiving.KeepsDisplays (L.graphFamily.along ((Paths.of _).map e))
  rw [L.graphFamily.along_arrow e]
  exact e.payload.between_displays _ _ (each (L.generators_iff.mp e.declared).1)

/-- Arrows that are tested one by one, however many there are. -/
theorem tested_displays (stages : List Vertex) (row : Nat → Decode Atom) :
    (Listing.tested (r := r) (lookup := lookup) stages row).KeepsDisplays := by
  intro n s found
  obtain ⟨e, _, rest⟩ := Option.bind_eq_some_iff.mp (Listing.found_check _ found)
  obtain ⟨a, tested, last⟩ := Option.bind_eq_some_iff.mp rest
  cases Option.some.inj last
  exact Interpreted.keeps_displays (to_option.mp tested)

/-- A finite part that has been installed. -/
theorem KeepsDisplays.installedAt {L : Listing r lookup} (each : L.KeepsDisplays) (k : Nat) :
    (L.installedAt k).KeepsDisplays := by
  intro n s found
  obtain ⟨m, _, here⟩ := Option.bind_eq_some_iff.mp (Listing.found_check _ found)
  exact each here

end Listing

end Mettapedia.GSLT.FamilyInterpretation

namespace Mettapedia.GSLT.Compilation.Correctness.FamilyReading

open _root_.CategoryTheory
open Mettapedia.GSLT.LanguageDef.ModuleSource hiding Value
open Mettapedia.GSLT.Control.ListedStageRoutes (listed)
open Mettapedia.GSLT.FamilyInterpretation
open Mettapedia.Languages.MeTTa.OSLFCore (Atom)
open SortReadback (bind_ok)
open LbnfDecode (Decode)
open DependentJudgments

variable {r : ModuleGrammar.Reader} {lookup : String → Option Document}

/-- An arrow of the growing table is the identity on the declarations. -/
theorem GrowingTable.Chain.step_displays {ν : Names} {file : String} (c : Chain ν r lookup file)
    (names : Receiving.ownNames c.start.submission.program) (n : Nat) :
    Receiving.KeepsDisplays (c.step names n).action := fun x y shown => by
  change IndCompiler.Contextual.Program.Shows ((c.move n).claim y) ((c.move n).claim x)
  rw [c.move_claim, c.move_claim]
  exact shown

private theorem Diagram.copies_displays {stage label : Atom} {v : Vertex} {home : vertex stage = .ok v} {rank : Nat}
    {stages : List Vertex} {d : Diagram r lookup (fun i => .ok (copyRow stage label i)) stages}
    (ok : Diagram.copies (r := r) (lookup := lookup) (label := label) home rank stages = .ok d) :
    d.listing.KeepsDisplays := by
  unfold Diagram.copies at ok
  split at ok
  · contradiction
  · split at ok
    · contradiction
    · split at ok
      · cases Except.ok.inj ok
        exact Listing.tested_displays _ _
      · contradiction

private theorem Diagram.growing_displays {c : Closure} {file : String} {stages : List Vertex}
    {d : Diagram r lookup (fun i => c.sample file i >>= Form.arrowAt i) stages}
    (ok : Diagram.growing r lookup c file stages = .ok d) : d.listing.KeepsDisplays := by
  unfold Diagram.growing at ok
  split at ok
  · contradiction
  · split at ok
    · contradiction
    · obtain ⟨a, _, ok⟩ := bind_ok ok
      split at ok
      · rename_i names
        split at ok
        · cases Except.ok.inj ok
          intro n s found
          cases Option.some.inj (Listing.found_check _ found)
          exact a.step_displays names _
        · contradiction
      · contradiction

private theorem Diagram.uniform_displays {c : Closure} {file : String} {rank : Nat} {stages : List Vertex}
    {d : Diagram r lookup (fun i => c.sample file i >>= Form.arrowAt i) stages}
    (ok : Diagram.uniform r lookup c file rank stages = .ok d) : d.listing.KeepsDisplays := by
  unfold Diagram.uniform at ok
  split at ok
  · contradiction
  · split at ok
    · split at ok
      · contradiction
      · split at ok
        · contradiction
        · split at ok
          · contradiction
          · split at ok
            · contradiction
            · obtain ⟨e, copied, ok⟩ := bind_ok ok
              cases Except.ok.inj ok
              exact Diagram.copies_displays copied
    · contradiction

private theorem Diagram.finite_displays {c : Closure} {file : String} {rank : Nat} {stages : List Vertex}
    {d : Diagram r lookup (fun i => c.sample file i >>= Form.arrowAt i) stages}
    (ok : Diagram.finite r lookup c file rank stages = .ok d) : d.listing.KeepsDisplays := by
  unfold Diagram.finite at ok
  obtain ⟨⟨declaration, here⟩, _, ok⟩ := bind_ok ok
  dsimp only at ok
  split at ok
  · obtain ⟨equations, _, ok⟩ := bind_ok ok
    obtain ⟨laws, _, ok⟩ := bind_ok ok
    split at ok
    · cases Except.ok.inj ok
      exact Listing.KeepsDisplays.installedAt (Listing.tested_displays _ _) _
    · contradiction
  · contradiction

theorem Diagram.listing_displays {c : Closure} {file : String} {rank : Nat} {stages : List Vertex}
    {d : Diagram r lookup (fun i => c.sample file i >>= Form.arrowAt i) stages}
    (ok : Diagram.find r lookup c file rank stages = .ok d) : d.listing.KeepsDisplays := by
  unfold Diagram.find at ok
  split at ok
  · rename_i e found
    cases Except.ok.inj ok
    exact Diagram.growing_displays found
  · split at ok
    · rename_i e found
      cases Except.ok.inj ok
      exact Diagram.uniform_displays found
    · exact Diagram.finite_displays ok

/-- **Each arrow of an accepted listing keeps the ways to write a point.** -/
theorem Diagram.keeps_displays {c : Closure} {file : String} {rank : Nat} {stages : List Vertex}
    {d : Diagram r lookup (fun i => c.sample file i >>= Form.arrowAt i) stages}
    (ok : Diagram.find r lookup c file rank stages = .ok d) {i j : d.receiver.J} (u : i ⟶ j)
    (given : listed d.receiver.shape.arrows u) : Receiving.KeepsDisplays (d.receiver.family.action u) :=
  Listing.KeepsDisplays.along (Diagram.listing_displays ok) u given

end Mettapedia.GSLT.Compilation.Correctness.FamilyReading
