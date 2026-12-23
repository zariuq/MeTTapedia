module

public import Mettapedia.GSLT.Compilation.Correctness.ContextualObservationMaps
public import Mettapedia.GSLT.Compilation.Correctness.ContextualProviderStep
public import Mettapedia.GSLT.Compilation.Correctness.ModalReceipts
public import Mettapedia.GSLT.Core.IndModal

/-!
# Signed answers and transport of particular contextual proofs

A modal witness contains a complete action proof. A negative diamond
also needs a cover. Its search cannot be closed by a timeout.
When a provider table grows we can carry each chosen line in addition
to transporting existence of an answer.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.IndCompiler.Contextual

open _root_.CategoryTheory
open IndexedOperational
open IndexedOperational.OperationalColimits (Test)
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting
open Mettapedia.OSLF.Framework.GSLTTypeSynthesis
open ModalReceipts

namespace Program

variable (P : Program)

universe u

variable {Obj : Type u} {Tm : Obj → Type} {Hom : Obj → Obj → Type} {G : Type}
  (X : Interface.Frames Tm Hom) (a : Obj) (prior : G)

abbrev forward := OperationalTheory.modal (P.comparison X a prior).iso

theorem modalities (V : EquationPredicate (P.executionGraph X a prior)) (x : P.State) :
    let Q := (P.forward X a prior).toOperational.equationMap.pullback V
    (semanticDiamond P.sourceGraph Q x ↔ semanticDiamond (P.executionGraph X a prior) V x) ∧
    (semanticReach P.sourceGraph Q x ↔ semanticReach (P.executionGraph X a prior) V x) ∧
    (allNext Q x ↔ allNext V x) ∧ (mustReach Q x ↔ mustReach V x) ∧
    (semanticBox P.sourceGraph Q x ↔ semanticBox (P.executionGraph X a prior) V x) := by
  let f := P.forward X a prior
  let c := f.toCoveredTranslation
  exact ⟨c.semanticDiamond_iff V x,c.semanticReach_iff V x,c.allNext_iff V x,c.mustReach_iff V x,
    box_of_incoming f V x⟩

theorem behavior {Atom : Type*} (V : Atom → EquationPredicate (P.executionGraph X a prior))
    (p : Question Atom) (x y : P.State) :
    let fromTarget := (P.forward X a prior).toCoveredTranslation.valuation V
    ((logic V).sat p x ↔ (logic fromTarget).sat p x) ∧
    ((IndexedOperational.observed V).Bisimilar x y ↔
      (IndexedOperational.observed fromTarget).Bisimilar x y) := by
  let c := (P.forward X a prior).toCoveredTranslation
  exact ⟨c.formula_iff V p x,c.observed_iff V x y⟩

/-- An executable family of atomic tests. Insensitivity to equation
representatives is the only semantic obligation on an atom. -/
structure Tests (Atom : Type) where
  check : Atom → P.State → Bool
  stable : ∀ a {x y}, P.sourceGraph.Equiv x y → check a x = check a y

namespace Tests

variable {P} {Atom : Type} (T : P.Tests Atom)

def readings : Readings.{0,0} P.sourceGraph Atom where
  valuation a := ⟨fun x => T.check a x,fun {_ _} h => iff_of_eq (congrArg (· = true) (T.stable a h))⟩
  Literal a x b := PLift (T.check a x = b)
  valid := by
    intro a x b h
    change (T.check a x = true ↔ b = true)
    rw [h.down]
  Edge x := {w : P.Action // P.verify x w.finish .contraction w}
  target w := w.val.finish
  checked w := (P.verifies .contraction _ _).mp ⟨w.val,w.property⟩

theorem supplied : Supplied T.readings where
  literal := by
    intro a x b h
    change (T.check a x = true ↔ b = true) at h
    refine ⟨⟨?_⟩⟩
    cases t : T.check a x <;> cases b <;> simp_all
  step := by
    intro (x : P.State) (y : P.State) step
    obtain ⟨w,h⟩ := (P.verifies .contraction x y).mpr step
    have matched : w.start = x ∧ w.finish = y := of_decide_eq_true (Bool.and_eq_true_iff.mp h).1
    have same := matched.2
    cases same
    exact ⟨⟨w,h⟩,rfl⟩

theorem covers {x : P.State} (rows : List (T.readings.Edge x)) :
    Covers T.readings rows ↔ P.coverage x (rows.map T.readings.target) := by
  rw [P.coverage_iff]
  constructor
  · intro h y edge
    obtain ⟨e,inside,same⟩ := h y edge
    exact ⟨_,List.mem_map.mpr ⟨e,inside,rfl⟩,same⟩
  · intro h y edge
    obtain ⟨z,hit,same⟩ := h y edge
    obtain ⟨e,inside,rfl⟩ := List.mem_map.mp hit
    exact ⟨e,inside,same⟩

/-- Completeness of this finite negative-proof format has an exact
condition even when infinitely many derivations yield the same action. -/
theorem signed_iff :
    (∀ p x b, ((logic T.readings.valuation).sat p x ↔ b = true) →
      Nonempty (Receipt T.readings p x b)) ↔
    ∀ x, ∃ rows : List (T.readings.Edge x), P.coverage x (rows.map T.readings.target) :=
  (all_signs_iff_finite T.supplied).trans <| (finite_iff T.supplied).trans <|
    forall_congr' fun _ => exists_congr fun _ => T.covers _

end Tests

#print axioms modalities
#print axioms behavior
#print axioms Tests.signed_iff

end Program

namespace Offer

variable {s : Submission} (r : Offer s) (address : Nat → Nat)
    (stable : s.program.routes r.services address)

def projection : Projection s r.submission where
  claim := id
  images := r.images address stable
  point := id
  law := fun _ _ _ h => h

theorem preserves : (r.projection address stable).preservesSteps := fun _ _ _ h => h

def packetAt (p : s.program.Packet) : r.program.Packet :=
  (p.1,r.move address p.2)

def conversionAt (w : s.program.Conversion) : r.program.Conversion :=
  w.map (Prod.map (r.packetAt address) id)

def actionAt (w : s.program.Action) : r.program.Action :=
  ⟨w.start,w.left,w.right,w.finish,r.conversionAt address w.before,
    r.packetAt address w.central,r.conversionAt address w.after⟩

def evidenceAt : (t : Test) → s.program.Evidence t → r.program.Evidence t
  | .same, _ => ()
  | .equivalent, w => r.conversionAt address w
  | .contraction, w => r.actionAt address w
  | .reach, ws => ws.map (r.actionAt address)
  | .modulo, (z,ws,w) => (z,ws.map (r.actionAt address),r.conversionAt address w)

private theorem follows_map {X Y S : Type} [DecidableEq S]
    (before : X → PathPremises.Shape S) (after : Y → PathPremises.Shape S) (f : X → Y)
    (same : ∀ x, after (f x) = before x) (xs : List X) (x y : S) :
    PathPremises.follows after x y (xs.map f) = PathPremises.follows before x y xs := by
  induction xs generalizing x with
  | nil => rfl
  | cons a xs ih => simp only [List.map_cons,PathPremises.follows,PathPremises.step,same,ih]

theorem view_after (p : s.program.Packet) :
    r.program.inspect (r.packetAt address p) = s.program.inspect p := by
  rfl

include stable in
theorem moveChecked (p : s.program.Packet) (valid : s.program.checked p) :
    r.program.checked (r.packetAt address p) :=
  r.accepted address p.1 p.2 valid stable

include stable in
theorem moveConversion (x y : s.program.State) (w : s.program.Conversion)
    (valid : s.program.converts x y w) :
    r.program.converts x y (r.conversionAt address w) := by
  obtain ⟨ok,all⟩ := Bool.and_eq_true_iff.mp valid
  refine Bool.and_eq_true_iff.mpr ⟨?_,?_⟩
  · exact (follows_map (PathConversion.directed s.program.inspect)
      (PathConversion.directed r.program.inspect) (Prod.map (r.packetAt address) id)
      (fun p => by simp only [PathConversion.directed,Prod.map_fst,Prod.map_snd,
        view_after,id_eq]) w x y).trans ok
  · refine List.all_eq_true.mpr ?_
    intro z hz
    obtain ⟨p,h,rfl⟩ := List.mem_map.mp hz
    exact r.moveChecked address stable p.1 (List.all_eq_true.mp all p h)

include stable in
theorem moveAction (w : s.program.Action) (valid : s.program.fires w) :
    r.program.fires (r.actionAt address w) := by
  simp only [Program.fires,Bool.and_eq_true,decide_eq_true_eq] at valid ⊢
  obtain ⟨⟨l,h,d⟩,k⟩ := valid
  refine ⟨⟨r.moveConversion address stable _ _ _ l,?_,
    r.moveChecked address stable w.central d⟩,r.moveConversion address stable _ _ _ k⟩
  simp only [actionAt,PathPremises.step,view_after]
  exact h

include stable in
theorem moveRun (x y : s.program.State) (ws : List s.program.Action)
    (valid : s.program.runs x y ws) :
    r.program.runs x y (ws.map (r.actionAt address)) := by
  obtain ⟨ok,all⟩ := Bool.and_eq_true_iff.mp valid
  refine Bool.and_eq_true_iff.mpr ⟨?_,?_⟩
  · exact (follows_map s.program.edge r.program.edge (r.actionAt address)
      (fun _ => rfl) ws x y).trans ok
  · refine List.all_eq_true.mpr ?_
    intro z hz
    obtain ⟨p,h,rfl⟩ := List.mem_map.mp hz
    exact r.moveAction address stable p (List.all_eq_true.mp all p h)

include stable in
/-- Every packet, including the packets in reversed conversions on a
detour, keeps its original order, parents and selected service. -/
theorem moveEvidence (x y : s.program.State) (t : Test) (w : s.program.Evidence t)
    (valid : s.program.verify x y t w) :
    r.program.verify x y t (r.evidenceAt address t w) := by
  cases t with
  | same => exact valid
  | equivalent => exact r.moveConversion address stable x y w valid
  | contraction =>
    obtain ⟨ok,d⟩ := Bool.and_eq_true_iff.mp valid
    exact Bool.and_eq_true_iff.mpr ⟨ok,r.moveAction address stable w d⟩
  | reach => exact r.moveRun address stable x y w valid
  | modulo =>
    obtain ⟨z,ws,p⟩ := w
    obtain ⟨ok,d⟩ := Bool.and_eq_true_iff.mp valid
    exact Bool.and_eq_true_iff.mpr ⟨r.moveRun address stable x z ws ok,
      r.moveConversion address stable z y p d⟩

#print axioms moveEvidence

end Offer

end Mettapedia.GSLT.Compilation.Correctness.IndCompiler.Contextual
