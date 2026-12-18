module

public import Mettapedia.GSLT.Compilation.Correctness.TypedProofIndCompilation
public import Mettapedia.GSLT.Core.EventReconstruction

/-!
# Recovering typed systems over arbitrary filtered growth

Each observed event and either of its endpoints is seen in a
singleton selection. Equality after growth can be detected by
moving two selections to one stage and taking their union. The
maps need not be injective. A slot comparison and an endpoint
comparison have different equalities at the receiving stage.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.AuthoredStages.Roots.Fragments

open _root_.CategoryTheory
open Mettapedia.CategoryTheory (IndDiagram)
open Mettapedia.CategoryTheory.FinitePowerset.Selection (lift_pair)
open IndexedOperational.OperationalColimits (inject transport transport_inject term_from_stage
  inject_eq_iff_eventually_equal equivalent_iff_has_stage_equation)
open ProofRelevant (ExactTranslation)

noncomputable section

open scoped Classical

variable {X Y : IndDiagram Family} (D : Fragments X) (E : Fragments Y)

theorem contains (i : X.I) (p : (X.F.obj i).Original) :
    ∃ (xs : Finset (X.F.obj i).Original) (r : (D.table ⟨i,xs⟩).family.Original),
      D.name ⟨i,xs⟩ r = p :=
  ⟨{p},(D.display i).position {p} p (Finset.mem_singleton_self _),
    (D.display i).at_name _ _ _⟩

abbrev slot (s : Index X) (p : (D.table s).family.Original) :=
  replay.atStage D.underlying s ((D.table s).family.issued p)

abbrev label (s : Index X) (p : (D.table s).family.Original) :=
  replay.atStage X s.base ((X.F.obj s.base).issued (D.name s p))

theorem slot_at (s : Index X) (p : (D.table s).family.Original) :
    replay.carry D.project.hom (D.slot s p) = D.label s p :=
  replay.carry_at (D.project_at s) _

theorem slot_reflects {s t : Index X} (p : (D.table s).family.Original)
    (q : (D.table t).family.Original) (eq : D.label s p = D.label t q) :
    D.slot s p = D.slot t q := by
  obtain ⟨k,u,v,same⟩ := (replay.equal_iff X _ _).mp eq
  have observed : (X.F.map u).pick (D.name s p) = (X.F.map v).pick (D.name t q) :=
    (X.F.obj k).issued.injective same
  obtain ⟨xs,a,b,rfl,rfl⟩ := lift_pair (P := X.F ⋙ declared) (s := s) (t := t) u v
  have agree := (D.sent a p).trans (observed.trans (D.sent b q).symm)
  exact (replay.equal_iff D.underlying _ _).mpr
    ⟨⟨k,xs⟩,a,b,congrArg (D.table ⟨k,xs⟩).family.issued (D.injective _ agree)⟩

theorem slots : Function.Bijective (replay.carry D.project.hom) := by
  constructor
  · intro p q eq
    obtain ⟨s,a,rfl⟩ := replay.representative D.underlying p
    obtain ⟨t,b,rfl⟩ := replay.representative D.underlying q
    let x := (D.table s).family.issued.symm a
    let y := (D.table t).family.issued.symm b
    exact D.slot_reflects x y ((D.slot_at s x).symm.trans (eq.trans (D.slot_at t y)))
  · intro p
    obtain ⟨i,x,rfl⟩ := replay.representative X p
    obtain ⟨xs,r,eq⟩ := D.contains i ((X.F.obj i).issued.symm x)
    refine ⟨_,(D.slot_at ⟨i,xs⟩ r).trans ?_⟩
    exact congrArg (fun a => replay.atStage X i ((X.F.obj i).issued a)) eq

abbrev vertex (s : Index X) (p : (D.table s).family.Original) (b : Bool) :=
  inject (D.underlying.F ⋙ emitted) s (endpoint p b)

abbrev state (s : Index X) (p : (D.table s).family.Original) (b : Bool) :=
  inject (X.F ⋙ emitted) s.base (endpoint (D.name s p) b)

theorem vertex_at (s : Index X) (p : (D.table s).family.Original) (b : Bool) :
    (transport emitted D.project.hom).mapTerm (D.vertex s p b) = D.state s p b :=
  transport_inject emitted (D.project_at s) _

theorem vertex_reflects {s t : Index X} (p : (D.table s).family.Original)
    (q : (D.table t).family.Original) (b c : Bool) (eq : D.state s p b = D.state t q c) :
    D.vertex s p b = D.vertex t q c := by
  obtain ⟨k,u,v,same⟩ := (inject_eq_iff_eventually_equal (X.F ⋙ emitted) _ _).mp eq
  have observed : point ((X.F.map u).pick (D.name s p)) b =
      point ((X.F.map v).pick (D.name t q)) c := (endpoint_iff ..).mp same
  obtain ⟨xs,h,k',rfl,rfl⟩ := lift_pair (P := X.F ⋙ declared) (s := s) (t := t) u v
  apply (inject_eq_iff_eventually_equal (D.underlying.F ⋙ emitted) _ _).mpr
  refine ⟨⟨k,xs⟩,h,k',(endpoint_iff ((D.system.map h).hom.pick p)
    ((D.system.map k').hom.pick q) b c).mpr ?_⟩
  rw [← D.sent h p,← D.sent k' q] at observed
  exact observed

theorem vertices : Function.Bijective (transport emitted D.project.hom).mapTerm := by
  constructor
  · intro p q
    obtain ⟨s,a,rfl⟩ := term_from_stage _ p
    obtain ⟨t,b,rfl⟩ := term_from_stage _ q
    change Endpoint (D.table s).family at a
    change Endpoint (D.table t).family at b
    refine Quotient.inductionOn₂ a b (fun ⟨x,c⟩ ⟨y,d⟩ eq => ?_)
    exact D.vertex_reflects x y c d
      ((D.vertex_at s x c).symm.trans (eq.trans (D.vertex_at t y d)))
  · intro p
    obtain ⟨i,a,rfl⟩ := term_from_stage _ p
    change Endpoint (X.F.obj i) at a
    refine Quotient.inductionOn a (fun ⟨x,c⟩ => ?_)
    obtain ⟨xs,r,eq⟩ := D.contains i x
    refine ⟨_,(D.vertex_at ⟨i,xs⟩ r c).trans ?_⟩
    exact congrArg (fun y => inject (X.F ⋙ emitted) i (endpoint y c)) eq

theorem recovers : replay.Recovers D.project.hom where
  states := D.vertices
  events := D.slots
  equations x y eq := by
    obtain ⟨i,a,b,first,last,same⟩ :=
      (equivalent_iff_has_stage_equation (X.F ⋙ emitted)).mp eq
    have common := first.symm.trans ((congrArg (inject (X.F ⋙ emitted) i)
      (show a = b from same)).trans last)
    exact (D.vertices.injective common) ▸ (replay.realized D.underlying).theory.equations.iseqv.refl x

def compilation : ExactTranslation (original.realized X) (Table.events.realized D.diagram) :=
  (exactAt X).comp D.recovers.recover

theorem natural_events (f : X.value ⟶ Y.value) (p : Table.events.Event D.diagram) :
    replay.carry E.project.hom (Table.events.carry (D.compile E f) p) =
      replay.carry f (replay.carry D.project.hom p) := by
  have via : replay.carry (IndDiagram.mapHom Table.underlying (D.compile E f)) p =
      Table.events.carry (D.compile E f) p := by
    obtain ⟨s,x,rfl⟩ := Table.events.representative D.diagram p
    obtain ⟨t,a,h⟩ := IndDiagram.exists_rep (D.compile E f) s
    exact (replay.carry_at (h.map Table.underlying) x).trans
      (Table.events.carry_at h x).symm
  erw [← via,← replay.carry_comp,D.square,replay.carry_comp]

#print axioms slots
#print axioms vertices
#print axioms recovers
#print axioms compilation
#print axioms natural_events

end
end Mettapedia.GSLT.Compilation.Correctness.AuthoredStages.Roots.Fragments
