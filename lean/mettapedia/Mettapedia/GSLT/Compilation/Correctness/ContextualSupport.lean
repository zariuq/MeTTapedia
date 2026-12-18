module

public import Mettapedia.GSLT.Compilation.Correctness.OpenProgramTrace
public import Mettapedia.GSLT.Compilation.Correctness.FilteredSequents

/-!
# Common support for open Transform runs

A finite network of sequents may mention independent stages, reuse
assumptions, change signatures and rely on later identifications.
At a common receiving stage the exact images of the hypotheses suffice.
We can replay each sequent using a source derivation and a run on the
emitted rules with the same ordered trace.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.ContextualPresentation

open _root_.CategoryTheory
open scoped _root_.CategoryTheory
open Mettapedia.CategoryTheory (IndDiagram)
open Mettapedia.CategoryTheory.IndDiagram (Represents mapHom)
open InferenceTheory (ambient inject transport transport_inject)

universe v w

variable {V : Type v} {E : Type w}

noncomputable def occurrence (X : IndDiagram ContextualPresentation) (i : X.I)
    (x : (X.F.obj i).Fact) := inject (X.F ⋙ source) i (x,())

def Provable (X : IndDiagram ContextualPresentation) (stage : V → X.I)
    (fact : ∀ v, (X.F.obj (stage v)).Fact) (ps : List V) (x : V) : Prop :=
  (ambient (X.F ⋙ source)).Derives
    (· ∈ ps.map (fun v => occurrence X (stage v) (fact v)))
    (occurrence X (stage x) (fact x))

/-- Different representatives of the same ind-morphism may be used for
different vertices. The same choice acts on every use of a vertex. -/
theorem carries {X Y : IndDiagram ContextualPresentation} (f : X.value ⟶ Y.value)
    (s : V → X.I) (t : V → Y.I) (a : ∀ v, X.F.obj (s v) ⟶ Y.F.obj (t v))
    (rep : ∀ v, Represents f (s v) (t v) (a v))
    (facts : ∀ v, (X.F.obj (s v)).Fact) (ps : List V) (x : V)
    (valid : Provable X s facts ps x) :
    Provable Y t (fun v => (a v).judgment (facts v)) ps x := by
  let op := transport (mapHom source f)
  let before : V → (ambient (IndDiagram.mapDiagram source X).F).Judgment :=
    fun v => occurrence X (s v) (facts v)
  let after : V → (ambient (IndDiagram.mapDiagram source Y).F).Judgment :=
    fun v => occurrence Y (t v) ((a v).judgment (facts v))
  have move : op.map ∘ before = after :=
    funext fun v => transport_inject ((rep v).map source) (facts v,())
  have yes := FilteredSequents.map_hypotheses op (ps.map before) valid
  rw [List.map_map,move] at yes
  exact Eq.mp (congrArg ((ambient (IndDiagram.mapDiagram source Y).F).Derives
    (· ∈ ps.map after)) (congrFun move x)) yes

variable {I : Type} [SmallCategory I] [DecidableEq I]
  (P : PresentedRoutes.Presentation I) (free : P.Free) (certs : P.Supported)
  (F : I ⥤ ContextualPresentation) (h : P.Respects F)
  {S : Finset I} {gens : List Nat} (good : P.Inside S gens)
  [Finite E] (origin : V → S) (facts : ∀ v, (F.obj (origin v).val).Fact)
  (premises : E → List V) (goal : E → V)

def moved (k : I) (r : ∀ i ∈ S, i ⟶ k) (v : V) : (F.obj k).Fact :=
  (F.map (r _ (origin v).property)).judgment (facts v)

def Replayed (k : I) (r : ∀ i ∈ S, i ⟶ k) : Prop :=
  ∀ e, Open.Witness (F.obj k) ((premises e).map (moved F origin facts k r))
    (moved F origin facts k r (goal e))

include good in
theorem supported_iff :
    let Y := P.diagram free certs F h
    (∀ e, Provable Y (fun v => P.project.obj (origin v).val) facts (premises e) (goal e)) ↔
      ∃ k w r, P.Certified S gens k w r ∧ Replayed F origin facts premises goal k r := by
  intro Y
  refine (FilteredSequents.simultaneous P free certs (Y.F ⋙ source) good
    origin (fun v => (facts v,())) premises goal).trans ?_
  refine exists_congr fun k => exists_congr fun _ => exists_congr fun r =>
    and_congr_right (fun _ => forall_congr' fun e => ?_)
  refine Iff.trans ?_ (Open.witness_iff (F.obj k) ((premises e).map (moved F origin facts k r))
    (moved F origin facts k r (goal e))).symm
  unfold Open.inputs
  rw [List.map_map]
  exact Iff.rfl

include good in
theorem carry_supported {X : IndDiagram ContextualPresentation}
    (s : V → X.I) (given : ∀ v, (X.F.obj (s v)).Fact)
    (valid : ∀ e, Provable X s given (premises e) (goal e))
    (f : X.value ⟶ (P.diagram free certs F h).value)
    (a : ∀ v, X.F.obj (s v) ⟶ F.obj (origin v).val)
    (rep : ∀ v, Represents f (s v) (P.project.obj (origin v).val) (a v)) :
    ∃ k w r, P.Certified S gens k w r ∧
      Replayed F origin (fun v => (a v).judgment (given v)) premises goal k r :=
  (supported_iff P free certs F h good origin _ premises goal).mp
    (fun e => carries f s (fun v => P.project.obj (origin v).val)
      a rep given (premises e) (goal e) (valid e))

#print axioms carries
#print axioms supported_iff
#print axioms carry_supported

end Mettapedia.GSLT.Compilation.Correctness.ContextualPresentation
