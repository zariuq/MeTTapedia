module

public import Mettapedia.GSLT.Compilation.Correctness.TypedProofCharges

/-!
# Ordered observations on compiled histories

A declaration can change its value at a later stage only if that
change is invisible to every transported proof. This criterion is
necessary and sufficient for an observation of the realized events.
Apply the same criterion to the representatives of an ind-morphism
to test preservation of all histories.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.AuthoredStages.Roots.Fragments

open _root_.CategoryTheory
open Mettapedia.CategoryTheory (IndDiagram)
open Mettapedia.GSLT.Core.InteractionComposition (EventPath)
open RuleObservations (readings)
open Weights (Keeps keeps_iff)

noncomputable section

variable {V : Type} {X Y : IndDiagram Family} (D : Fragments X) (E : Fragments Y)
    (a : X.I → Weights V) (b : Y.I → Weights V)

def fromOriginal (i : X.I) (p : (X.F.obj i).Replay) : Table.events.Event D.diagram :=
  D.recovers.proofs.symm (replay.atStage X i p)

theorem at_origin (i : X.I) (p : (X.F.obj i).Replay) :
    replay.carry D.project.hom (D.fromOriginal i p) = replay.atStage X i p :=
  D.recovers.proofs.apply_symm_apply _

theorem issued_from (e : Table.events.Event D.diagram) :
    ∃ i p, D.fromOriginal i p = e := by
  obtain ⟨i,p,eq⟩ := replay.representative X (replay.carry D.project.hom e)
  exact ⟨i,p,D.slots.injective ((D.at_origin i p).trans eq)⟩

def Stable :=
  ∀ {i j : X.I} (r : i ⟶ j), Keeps (a i) (a j) (X.F.map r)

def Observed (read : Table.events.Event D.diagram → List (Option V)) :=
  ∀ i p, read (D.fromOriginal i p) = Weights.values (a i) p

theorem descends_iff :
    (∃! read, D.Observed a read) ↔ Stable a := by
  have raw : (∃! measure : replay.Event X → List (Option V),
      ∀ i p, measure (replay.atStage X i p) = Weights.values (a i) p) ↔ Stable a := by
    refine (replay.descends_iff X (fun i p => Weights.values (a i) p)).trans ?_
    exact ⟨fun h _ _ r => (keeps_iff ..).mpr (h r),
      fun h _ _ r => (keeps_iff ..).mp (h r)⟩
  rw [← raw]
  constructor
  · rintro ⟨read,valid,only⟩
    refine ⟨read ∘ D.recovers.proofs.symm,valid,fun measure ok => ?_⟩
    funext x
    obtain ⟨i,p,rfl⟩ := replay.representative X x
    exact (ok i p).trans (valid i p).symm
  · rintro ⟨measure,valid,_⟩
    refine ⟨measure ∘ replay.carry D.project.hom,?_,?_⟩
    · exact fun i p => (congrArg measure (D.at_origin i p)).trans (valid i p)
    · intro read ok
      funext x
      obtain ⟨i,p,rfl⟩ := D.issued_from x
      exact (ok i p).trans ((valid i p).symm.trans (congrArg measure (D.at_origin i p).symm))

theorem at_slot {read} (known : D.Observed a read)
    (s : Index X) (p : (D.table s).family.Original) :
    read (D.slot s p) =
      readings (a s.base) (D.table s).stage ((D.table s).rows p.val).data.sites := by
  let q := (X.F.obj s.base).issued (D.name s p)
  have same := D.slots.injective ((D.slot_at s p).trans (D.at_origin s.base q).symm)
  exact (congrArg read same).trans ((known _ q).trans (Weights.source ..))

theorem sent_from (f : X.value ⟶ Y.value)
    {i : X.I} {j : Y.I} {g : X.F.obj i ⟶ Y.F.obj j}
    (used : IndDiagram.Represents f i j g) (p : (X.F.obj i).Replay) :
    Table.events.carry (D.compile E f) (D.fromOriginal i p) =
      E.fromOriginal j (checked.map g p) := by
  apply E.slots.injective
  erw [D.natural_events E,D.at_origin,E.at_origin,replay.carry_at used]
  rfl

def Respects (f : X.value ⟶ Y.value) :=
  ∀ {i : X.I} {j : Y.I} (g : X.F.obj i ⟶ Y.F.obj j),
    IndDiagram.Represents f i j g → Keeps (a i) (b j) g

theorem respects_iff {read other} (left : D.Observed a read) (right : E.Observed b other)
    (f : X.value ⟶ Y.value) :
    Respects a b f ↔ ∀ p, other (Table.events.carry (D.compile E f) p) = read p := by
  constructor
  · intro respect e
    obtain ⟨i,p,rfl⟩ := D.issued_from e
    obtain ⟨j,g,rep⟩ := IndDiagram.exists_rep f i
    erw [D.sent_from E f rep,right,left]
    exact (keeps_iff ..).mp (respect g rep) p
  · intro same i j g used
    apply (keeps_iff ..).mpr
    intro p
    have eq := same (D.fromOriginal i p)
    erw [D.sent_from E f used,right,left] at eq
    exact eq

def ordered (read : Table.events.Event D.diagram → List (Option V)) {x y}
    (p : Table.events.History D.diagram x y) :=
  (EventPath.sites _ p).map read

theorem histories_iff {read other} (left : D.Observed a read) (right : E.Observed b other)
    (f : X.value ⟶ Y.value) :
    Respects a b f ↔ ∀ x y (p : Table.events.History D.diagram x y),
      E.ordered other (Table.events.carryPath (D.compile E f) p) = D.ordered read p := by
  rw [D.respects_iff E a b left right]
  constructor
  · intro agree _ _ p
    unfold ordered
    erw [Table.events.sites_carryPath,List.map_map]
    exact List.map_congr_left (fun e _ => agree e)
  · intro all e
    let ends := Table.events.boundary D.diagram e
    let history : Table.events.History D.diagram ends.1 ends.2 :=
      EventPath.cons (site := e) ⟨rfl⟩ (.nil _)
    have h := all _ _ history
    unfold ordered at h
    erw [Table.events.sites_carryPath] at h
    exact (List.cons.inj h).1

#print axioms descends_iff
#print axioms at_slot
#print axioms respects_iff
#print axioms histories_iff

end
end Mettapedia.GSLT.Compilation.Correctness.AuthoredStages.Roots.Fragments
