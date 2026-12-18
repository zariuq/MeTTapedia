module

public import Mettapedia.GSLT.Compilation.Correctness.ContextualSeparation.Experiments
public import Mettapedia.GSLT.Core.OperationalColimitStageFactorization

/-!
# Carrying a separation along an interpretation and into a growing language

A certificate retains two chosen proofs. They travel by the receipt transport of
`ModalReceipts`: a proof moves along an equation-respecting map exactly when the literals,
edges and complete frontiers it uses have images in the receiving theory (`transferUsing`,
whose exact criterion is `ModalReceipts.Receipt.images_iff`). The condition concerns the chosen
proofs, not the whole theory; another proof of the same answer may survive different changes.

* **Interpretations** (`Interpretation`) map theories, interfaces and contexts, commute with
  plugging and keep admitted programs admitted. A certificate carries along one when both of its
  proofs have images (`Certificate.transport`), and when a global map of steps lifts at the
  frontier states its proofs used (`Certificate.carryOn`).
* **A proof that uses no complete frontier** carries along every interpretation that maps its
  literals and edges (`carryDecisive`). An accepting proof of an existential test may still use
  a complete frontier below its witness, and then it can be destroyed by a new rule
  (`Controls.FrontierAccept`).
* **A growing language** is a filtered diagram of theories with contexts natural in the stage
  (`NaturalContexts`). The contexts act on the realization (`NaturalContexts.realized`), and each
  stage embeds into it (`NaturalContexts.embed`). A stage certificate carries to the realization
  when no later stage adds a step at the frontier states its proofs used
  (`lift_of_no_new_steps`, `Certificate.toRealization`).

The weakest test makes the boundary exact: a realized state has no step exactly when, after every
later stage, some further stage leaves it without a step (`normal_iff_later`).
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.ContextualSeparation

open _root_.CategoryTheory
open IndexedOperational (logic)
open IndexedOperational
open IndexedOperational.OperationalColimits
open Mettapedia.OSLF.Framework.GSLTTypeSynthesis
open ModalReceipts (Question Readings Receipt Supplied coverageSites transferUsing transferOn)

universe u v w

/-! ## Interpretations of experiments -/

section Interpretations

variable {S T : GSLT.{0}}

/-- **An interpretation of experiments**: a translation of theories with maps of interfaces and
contexts, commuting with plugging and keeping admitted programs admitted. -/
structure Interpretation (A : ContextAction S) (B : ContextAction T) where
  map : OperationalTranslation S T
  interface : A.Interface → B.Interface
  context : {i o : A.Interface} → A.Context i o → B.Context (interface i) (interface o)
  plug : ∀ {i o : A.Interface} (c : A.Context i o) (x : S.Term),
    map.mapTerm (A.plug c x) = B.plug (context c) (map.mapTerm x)
  admits : ∀ {i : A.Interface} {x : S.Term}, A.admits i x → B.admits (interface i) (map.mapTerm x)

variable {A : ContextAction S} {B : ContextAction T} {Atom : Type u}
  {R : Readings.{u,v} S Atom} {D : Readings.{u,w} T Atom} {i : A.Interface} {x y : S.Term}

/-- The experiment read through an interpretation. -/
def Experiment.map (I : Interpretation A B) (e : Experiment A Atom i) :
    Experiment B Atom (I.interface i) :=
  ⟨I.interface e.outer, I.context e.context, e.test⟩

/-- Carry the chosen proof about a plugged state to the plugged image, given images of the
literals, edges and complete frontiers it uses. -/
noncomputable def carryPlugged (I : Interpretation A B) {e : Experiment A Atom i} {b : Bool}
    (r : Receipt R e.test (A.plug e.context x) b) (keep : ModalReceipts.Receipt.Selector R)
    (images : ModalReceipts.Receipt.Images I.map.equationMap D keep (r.uses keep)) :
    Receipt D (e.map I).test (B.plug (e.map I).context (I.map.mapTerm x)) b := by
  have carried := transferUsing I.map.equationMap r keep images
  change Receipt D e.test (I.map.mapTerm (A.plug e.context x)) b at carried
  rw [I.plug] at carried
  exact carried

/-- **A certificate carries along an interpretation** when both chosen proofs have images. By
`ModalReceipts.Receipt.images_iff`, with a receiver that supplies evidence for every true literal
and actual step, such images exist exactly when the used literals keep their truth, the used
edges remain steps, and every complete frontier used is still complete in the receiver. -/
noncomputable def Certificate.transport (I : Interpretation A B) (c : Certificate A R i x y)
    (keep : ModalReceipts.Receipt.Selector R)
    (acceptImages : ModalReceipts.Receipt.Images I.map.equationMap D keep (c.accept.uses keep))
    (rejectImages : ModalReceipts.Receipt.Images I.map.equationMap D keep (c.reject.uses keep)) :
    Certificate B D (I.interface i) (I.map.mapTerm x) (I.map.mapTerm y) where
  experiment := c.experiment.map I
  accept := carryPlugged I c.accept keep acceptImages
  reject := carryPlugged I c.reject keep rejectImages
  admittedLeft := I.admits c.admittedLeft
  admittedRight := I.admits c.admittedRight

/-- Carry a proof about a plugged state along a global map of literals and edges, lifting only at
the frontier states the proof used. -/
noncomputable def carryAt (I : Interpretation A B)
    (atomic : ∀ {a : Atom} {z : S.Term} {b : Bool}, R.Literal a z b →
      D.Literal a (I.map.mapTerm z) b)
    (edge : ∀ {z : S.Term}, R.Edge z → D.Edge (I.map.mapTerm z))
    (endpoints : ∀ {z : S.Term} (d : R.Edge z), D.target (edge d) = I.map.mapTerm (R.target d))
    {e : Experiment A Atom i} {b : Bool} (r : Receipt R e.test (A.plug e.context x) b)
    (lift : ∀ z ∈ coverageSites r, ∀ y', T.Step (I.map.mapTerm z) y' →
      ∃ w, S.Step z w ∧ T.Equiv (I.map.mapTerm w) y') :
    Receipt D (e.map I).test (B.plug (e.map I).context (I.map.mapTerm x)) b := by
  have carried := transferOn I.map atomic edge endpoints r lift
  rw [I.plug] at carried
  exact carried

/-- **A proof that uses no complete frontier carries along every interpretation** that maps its
literals and edges. -/
noncomputable def carryDecisive (I : Interpretation A B)
    (atomic : ∀ {a : Atom} {z : S.Term} {b : Bool}, R.Literal a z b →
      D.Literal a (I.map.mapTerm z) b)
    (edge : ∀ {z : S.Term}, R.Edge z → D.Edge (I.map.mapTerm z))
    (endpoints : ∀ {z : S.Term} (d : R.Edge z), D.target (edge d) = I.map.mapTerm (R.target d))
    {e : Experiment A Atom i} {b : Bool} (r : Receipt R e.test (A.plug e.context x) b)
    (decisive : coverageSites r = []) :
    Receipt D (e.map I).test (B.plug (e.map I).context (I.map.mapTerm x)) b :=
  carryAt I atomic edge endpoints r fun _ h => by rw [decisive] at h; cases h

/-- **A certificate carries along a global map** when the map lifts the steps leaving the image of
every frontier state its two proofs used. -/
noncomputable def Certificate.carryOn (I : Interpretation A B)
    (atomic : ∀ {a : Atom} {z : S.Term} {b : Bool}, R.Literal a z b →
      D.Literal a (I.map.mapTerm z) b)
    (edge : ∀ {z : S.Term}, R.Edge z → D.Edge (I.map.mapTerm z))
    (endpoints : ∀ {z : S.Term} (d : R.Edge z), D.target (edge d) = I.map.mapTerm (R.target d))
    (c : Certificate A R i x y)
    (lift : ∀ z ∈ coverageSites c.accept ++ coverageSites c.reject, ∀ y', T.Step (I.map.mapTerm z) y' →
      ∃ w, S.Step z w ∧ T.Equiv (I.map.mapTerm w) y') :
    Certificate B D (I.interface i) (I.map.mapTerm x) (I.map.mapTerm y) where
  experiment := c.experiment.map I
  accept := carryAt I atomic edge endpoints c.accept fun z h => lift z (List.mem_append_left _ h)
  reject := carryAt I atomic edge endpoints c.reject fun z h => lift z (List.mem_append_right _ h)
  admittedLeft := I.admits c.admittedLeft
  admittedRight := I.admits c.admittedRight

theorem Certificate.carryOn_experiment (I : Interpretation A B)
    (atomic : ∀ {a : Atom} {z : S.Term} {b : Bool}, R.Literal a z b →
      D.Literal a (I.map.mapTerm z) b)
    (edge : ∀ {z : S.Term}, R.Edge z → D.Edge (I.map.mapTerm z))
    (endpoints : ∀ {z : S.Term} (d : R.Edge z), D.target (edge d) = I.map.mapTerm (R.target d))
    (c : Certificate A R i x y)
    (lift : ∀ z ∈ coverageSites c.accept ++ coverageSites c.reject, ∀ y', T.Step (I.map.mapTerm z) y' →
      ∃ w, S.Step z w ∧ T.Equiv (I.map.mapTerm w) y') :
    (c.carryOn I atomic edge endpoints lift).experiment = c.experiment.map I := rfl

end Interpretations

/-! ## Bare evidence: actual steps, no atoms -/

/-- The evidence source whose edges are the actual steps and which has no atoms. -/
def bare (S : GSLT.{0}) : Readings.{0,0} S PEmpty where
  valuation a := a.elim
  Literal a _ _ := a.elim
  valid {a} := a.elim
  Edge z := {y // S.Step z y}
  target e := e.1
  checked e := e.2

theorem bare_supplied (S : GSLT.{0}) : Supplied (bare S) where
  literal a := a.elim
  step _ y step := ⟨⟨y, step⟩, rfl⟩

/-! ## Growing languages -/

section Growth

variable {J : Type} [SmallCategory J]

/-- **Contexts natural in the stage**: one family of contexts acting at every stage, commuting
with transport. -/
structure NaturalContexts (G : J ⥤ OperationalTheory.{0}) where
  Interface : Type
  Context : Interface → Interface → Type
  admits : (j : J) → Interface → (G.obj j).theory.Term → Prop
  plug : (j : J) → {i o : Interface} → Context i o → (G.obj j).theory.Term →
    (G.obj j).theory.Term
  hole : (i : Interface) → Context i i
  comp : {i m o : Interface} → Context m o → Context i m → Context i o
  plug_hole : ∀ (j : J) {i : Interface} (z : (G.obj j).theory.Term), plug j (hole i) z = z
  plug_comp : ∀ (j : J) {i m o : Interface} (c : Context m o) (d : Context i m)
    (z : (G.obj j).theory.Term), plug j (comp c d) z = plug j c (plug j d z)
  plug_admits : ∀ (j : J) {i o : Interface} (c : Context i o) {z : (G.obj j).theory.Term},
    admits j i z → admits j o (plug j c z)
  plug_equiv : ∀ (j : J) {i o : Interface} (c : Context i o) {z z' : (G.obj j).theory.Term},
    (G.obj j).theory.Equiv z z' → (G.obj j).theory.Equiv (plug j c z) (plug j c z')
  natural : ∀ {j k : J} (f : j ⟶ k) {i o : Interface} (c : Context i o)
    (z : (G.obj j).theory.Term), (G.map f).mapTerm (plug j c z) = plug k c ((G.map f).mapTerm z)

namespace NaturalContexts

variable {G : J ⥤ OperationalTheory.{0}} (N : NaturalContexts G)

/-- The contexts at one stage. -/
def stage (j : J) : ContextAction (G.obj j).theory where
  Interface := N.Interface
  Context := N.Context
  admits := N.admits j
  plug := N.plug j
  hole := N.hole
  comp := N.comp
  plug_hole := N.plug_hole j
  plug_comp := N.plug_comp j
  plug_admits := N.plug_admits j
  plug_equiv := N.plug_equiv j

/-- Plugging on the realization, read at any representative. -/
def realizedPlug {i o : N.Interface} (c : N.Context i o) : Term G → Term G :=
  Quot.lift (fun p => inject G p.1 (N.plug p.1 c p.2)) (by
    intro first second transport
    cases transport with
    | along route term =>
        change inject G _ (N.plug _ c term) = inject G _ (N.plug _ c ((G.map route).mapTerm term))
        rw [inject_along G route (N.plug _ c term), N.natural route c term])

@[simp] theorem realizedPlug_inject {i o : N.Interface} (c : N.Context i o) (j : J)
    (z : (G.obj j).theory.Term) :
    N.realizedPlug c (inject G j z) = inject G j (N.plug j c z) := rfl

/-- **The contexts acting on the realization.** A realized class is admitted when some stage
representative is. -/
def realized : ContextAction (theory G) where
  Interface := N.Interface
  Context := N.Context
  admits i z := ∃ j a, inject G j a = z ∧ N.admits j i a
  plug := N.realizedPlug
  hole := N.hole
  comp := N.comp
  plug_hole := by
    intro i z
    obtain ⟨j, a, rfl⟩ := term_from_stage G z
    rw [realizedPlug_inject, N.plug_hole]
  plug_comp := by
    intro i m o c d z
    obtain ⟨j, a, rfl⟩ := term_from_stage G z
    rw [realizedPlug_inject, realizedPlug_inject, realizedPlug_inject, N.plug_comp]
  plug_admits := by
    rintro i o c _ ⟨j, a, rfl, admitted⟩
    exact ⟨j, N.plug j c a, rfl, N.plug_admits j c admitted⟩
  plug_equiv := by
    intro i o c z z' equivalent
    change Relation.EqvGen (Equation G) z z' at equivalent
    change Relation.EqvGen (Equation G) _ _
    induction equivalent with
    | rel _ _ equation =>
        cases equation with
        | stage site same =>
            exact .rel _ _ (.stage site (N.plug_equiv site c same))
    | refl => exact .refl _
    | symm _ _ _ ih => exact .symm _ _ ih
    | trans _ _ _ _ _ first second => exact .trans _ _ _ first second

/-- **Each stage embeds into the realization**, contexts and admission included. -/
def embed (j : J) : Interpretation (N.stage j) N.realized where
  map := inclusion G j
  interface := id
  context c := c
  plug _ _ := rfl
  admits {_ x} admitted := ⟨j, x, rfl, admitted⟩

end NaturalContexts

/-- **No new steps after a stage**: every step of a later transport of `z` is the transport of a
step of `z`. -/
def NoNewSteps (G : J ⥤ OperationalTheory.{0}) (j : J) (z : (G.obj j).theory.Term) : Prop :=
  ∀ (k : J) (f : j ⟶ k) (w' : (G.obj k).theory.Term), (G.obj k).theory.Step ((G.map f).mapTerm z) w' →
    ∃ w, (G.obj j).theory.Step z w ∧ inject G k w' = inject G j w

/-- **A sufficient coverage condition**: with no new steps after the stage, the inclusion lifts
the steps of the realization at that state. -/
theorem lift_of_no_new_steps [IsFilteredOrEmpty J] {G : J ⥤ OperationalTheory.{0}} {j : J}
    {z : (G.obj j).theory.Term} (fixed : NoNewSteps G j z) :
    ∀ y, (theory G).Step ((inclusion G j).mapTerm z) y →
      ∃ w, (G.obj j).theory.Step z w ∧ (theory G).Equiv ((inclusion G j).mapTerm w) y := by
  intro y step
  obtain ⟨k, f, w', stageStep, rfl⟩ := (reduction_from_stage_iff G z y).mp step
  obtain ⟨w, move, same⟩ := fixed k f w' stageStep
  exact ⟨w, move, by rw [same]; exact (theory G).equations.iseqv.refl _⟩

variable {G : J ⥤ OperationalTheory.{0}} {N : NaturalContexts G} {Atom : Type u}
  {R : ∀ j, Readings.{u,v} (G.obj j).theory Atom} {D : Readings.{u,w} (theory G) Atom}

/-- **A stage certificate carries to the realization** when no later stage adds a step at the
frontier states its proofs used. -/
noncomputable def Certificate.toRealization [IsFilteredOrEmpty J] {j : J} {i : N.Interface}
    {x y : (G.obj j).theory.Term}
    (atomic : ∀ {a : Atom} {z : (G.obj j).theory.Term} {b : Bool}, (R j).Literal a z b →
      D.Literal a (inject G j z) b)
    (edge : ∀ {z : (G.obj j).theory.Term}, (R j).Edge z → D.Edge (inject G j z))
    (endpoints : ∀ {z : (G.obj j).theory.Term} (d : (R j).Edge z),
      D.target (edge d) = inject G j ((R j).target d))
    (c : Certificate (N.stage j) (R j) i x y)
    (fixed : ∀ w ∈ coverageSites c.accept ++ coverageSites c.reject, NoNewSteps G j w) :
    Certificate N.realized D i (inject G j x) (inject G j y) :=
  c.carryOn (N.embed j) atomic edge endpoints fun w h => lift_of_no_new_steps (fixed w h)

/-- **The exact boundary for the weakest test**: a realized state has no step exactly when, after
every later stage, some further stage leaves it without a step. -/
theorem normal_iff_later [IsFilteredOrEmpty J] {j : J} (z : (G.obj j).theory.Term) :
    (theory G).IsNormalForm (inject G j z) ↔
      ∀ (k : J) (f : j ⟶ k), ∃ (l : J) (g : k ⟶ l),
        (G.obj l).theory.IsNormalForm ((G.map (f ≫ g)).mapTerm z) := by
  constructor
  · intro normal k f
    refine ⟨k, 𝟙 k, ?_⟩
    rintro ⟨w, step⟩
    apply normal
    refine ⟨inject G k w, ?_⟩
    have mapped := (inclusion G k).mapStep step
    rw [Category.comp_id] at mapped
    rw [inject_along G f z]
    exact mapped
  · rintro later ⟨y, step⟩
    obtain ⟨k, f, w, stageStep, rfl⟩ := (reduction_from_stage_iff G z y).mp step
    obtain ⟨l, g, normal⟩ := later k f
    apply normal
    refine ⟨(G.map g).mapTerm w, ?_⟩
    have mapped := (G.map g).mapStep stageStep
    rw [G.map_comp]
    exact mapped

end Growth

#print axioms Certificate.transport
#print axioms carryDecisive
#print axioms Certificate.carryOn
#print axioms NaturalContexts.realized
#print axioms lift_of_no_new_steps
#print axioms Certificate.toRealization
#print axioms normal_iff_later

end Mettapedia.GSLT.Compilation.Correctness.ContextualSeparation
