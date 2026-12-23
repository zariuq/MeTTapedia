module

public import Mettapedia.GSLT.Compilation.Correctness.Interpretations.Composition
public import Mettapedia.GSLT.Compilation.Correctness.ContextualObservationReceipts
public import Mettapedia.GSLT.Compilation.Correctness.MovementBounds

/-!
# Successor coverage and observation laws along composites
-/

@[expose] public section
set_option autoImplicit false

namespace Mettapedia.GSLT.FamilyInterpretation

open _root_.CategoryTheory
open Mettapedia.GSLT
open Mettapedia.GSLT.LanguageDef.ModuleSource
open Mettapedia.GSLT.Compilation.Correctness
open Mettapedia.GSLT.IndexedOperational
open Mettapedia.GSLT.IndexedOperational.OperationalColimits (Test)
open Mettapedia.Languages.MeTTa.OSLFCore (Atom)
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting
open Mettapedia.OSLF.Framework.GSLTTypeSynthesis
open _root_.Mettapedia.GSLT.Control.ListedStageRoutes (listed)
open PresentedRoutes IndCompiler IndCompiler.Contextual
open LbnfDecode (Decode)
open DependentJudgments

section CoverageAndCompositeLifting

/-- Finite list-based successor-coverage certificate for a `Projection`: at every source
state `x`, a finite list of sound source successors whose image covers all target
successors up to target conversion. -/
structure CoverageCertificate {A B : Submission} (f : Projection A B) where
  rows : A.program.State → List A.program.State
  sound : ∀ x, ∀ z ∈ rows x, A.program.sourceGraph.Step x z
  sourceComplete : ∀ x, A.program.coverage x (rows x)
  targetComplete : ∀ x, B.program.coverage (f.point x) ((rows x).map f.point)

/-- A one-step bound checks the root rules. Each extra contextual
permission must also preserve the bound in its own telescope. -/
structure ContextualBound (P : Program) where
  bound : Motion.Bound P.root.judgments
  checked : bound.check P.root
  grantsClosed : ∀ x use, P.grants x use →
    (∀ y ∈ P.premises use, bound.Holds y.val) → bound.Holds x.val

namespace ContextualBound

variable {P : Program} (c : ContextualBound P)

theorem holds {q : P.Claim} (h : P.closed q) : c.bound.Holds q.val :=
  h c.bound.Holds (fun _ hm => False.elim (List.not_mem_nil hm))
    (fun y _ => c.bound.advances P.root c.checked y) c.grantsClosed

theorem conversion {x y : P.State} (e : P.sourceGraph.Equiv x y) :
    (x.val ∈ c.bound.starts ↔ y.val ∈ c.bound.starts) ∧
    (x.val ∈ c.bound.ends ↔ y.val ∈ c.bound.ends) := by
  apply c.bound.conversion
  change Relation.EqvGen (PathConversion.equation P.view P.closed) x y at e
  induction e with
  | rel a b h =>
    obtain ⟨q,law,proof⟩ := h
    exact .rel _ _ ⟨q.val, (P.view_equation q a b).mp law, c.holds proof⟩
  | refl => exact .refl _
  | symm _ _ _ ih => exact .symm _ _ ih
  | trans _ _ _ _ _ ih jh => exact .trans _ _ _ ih jh

/-- A conservative test for representatives of all successors.
A bound may include extra endpoints, so failure is inconclusive. -/
def checkRows (x : P.State) (rows : List P.State) : Bool :=
  decide (x.val ∈ c.bound.starts) &&
    c.bound.ends.all fun y => decide (y ∈ rows.map Subtype.val)

theorem covers {x : P.State} {rows : List P.State} (ok : c.checkRows x rows) :
    P.coverage x rows := by
  simp only [checkRows, Bool.and_eq_true, decide_eq_true_iff, List.all_eq_true] at ok
  apply (P.coverage_iff x rows).mpr
  rintro y ⟨a,b,left,⟨q,step,proof⟩,right⟩
  have law := (P.view_step q a b).mp step
  have active := c.holds proof
  simp only [Motion.Bound.Holds, Motion.Bound.permits, law, decide_eq_true_iff] at active
  have reached := (c.conversion right).2.mp (active ((c.conversion left).1.mp ok.1))
  obtain ⟨z,member,same⟩ := List.mem_map.mp (ok.2 _ reached)
  exact ⟨z,member,by rw [Subtype.ext same]; exact .refl _⟩

end ContextualBound

/-- Construct the two completeness fields from root checks and closure
under contextual permissions. Source rows still need actual steps. -/
def CoverageCertificate.ofBounds {A B : Submission} (f : Projection A B)
    (rows : A.program.State → List A.program.State)
    (sound : ∀ x, ∀ z ∈ rows x, A.program.sourceGraph.Step x z)
    (src : A.program.State → ContextualBound A.program)
    (dst : A.program.State → ContextualBound B.program)
    (source : ∀ x, (src x).checkRows x (rows x))
    (target : ∀ x, (dst x).checkRows (f.point x) ((rows x).map f.point)) :
    CoverageCertificate f where
  rows := rows
  sound := sound
  sourceComplete x := (src x).covers (source x)
  targetComplete x := (dst x).covers (target x)

theorem CoverageCertificate.outgoing {A B : Submission} {f : Projection A B}
    (c : CoverageCertificate f) (x : A.program.State) : f.outgoing x := by
  refine (f.list_iff x (c.rows x) ?_ (c.sourceComplete x)).mp (c.targetComplete x)
  intro z hz
  have hstep := c.sound x z hz
  obtain ⟨w, hw⟩ := (A.program.fires_iff x z).mpr hstep
  obtain ⟨hstart, hfinish⟩ : w.start = x ∧ w.finish = z := by
    simpa [PathPremises.step, Program.edge] using hw.1
  refine ⟨w, ?_⟩
  change decide (w.start = x ∧ w.finish = z) && A.program.fires w = true
  exact Bool.and_eq_true_iff.mpr ⟨decide_eq_true ⟨hstart, hfinish⟩, hw.2⟩

/-- Full modal, Hennessy-Milner, bisimulation, and reachability transport certified directly
from a finite `CoverageCertificate`. -/
theorem CoverageCertificate.modal_and_reach {Atom : Type*} {A B : Submission}
    {f : Projection A B} (one : f.preservesSteps) (c : CoverageCertificate f)
    (V : Atom → EquationPredicate B.program.sourceGraph)
    (P : EquationPredicate B.program.sourceGraph)
    (φ : HennessyMilner.Formula Atom Unit)
    (x y : A.program.State) :
    let pull := (f.operational one).equationMap.pullback
    let fromTarget := fun a => pull (V a)
    (allNext (pull P) x → allNext P (f.point x)) ∧
    ((logic V).sat φ (f.point x) ↔ (logic fromTarget).sat φ x) ∧
    ((observed V).Bisimilar (f.point x) (f.point y) ↔ (observed fromTarget).Bisimilar x y) ∧
    (semanticReach A.program.sourceGraph (pull P) x ↔
      semanticReach B.program.sourceGraph P (f.point x)) ∧
    (mustReach (pull P) x ↔ mustReach P (f.point x)) := by
  have hout : ∀ s, f.outgoing s := c.outgoing
  have hbox := ((f.boxes one).1.mp hout) P x
  have hobs := f.observations one hout V φ x y
  have hreach := f.reachability one hout P x
  exact ⟨hbox, hobs.1, hobs.2, hreach.1, hreach.2⟩

/-- Contextual invariant certificate lifting `DependentMovementInvariantCheck.Invariant.check`
from the root movement theory `P.root` to the full contextual program `P.system` (`P.closed`). -/
structure ContextualInvariant (P : Program) where
  inv : Motion.Invariant P.root.judgments
  rootChecked : inv.check P.root = true
  grantsClosed : ∀ x use, P.grants x use →
    (∀ y ∈ P.premises use, inv.Holds y.val) → inv.Holds x.val

theorem ContextualInvariant.holds_closed {P : Program} (ci : ContextualInvariant P)
    {q : P.Claim} (h : P.closed q) : ci.inv.Holds q.val := by
  have hClosed := ci.inv.certified P.root ci.rootChecked
  exact h ci.inv.Holds (fun _ hm => False.elim (List.not_mem_nil hm))
    (fun y _ adv => hClosed.advances y adv) ci.grantsClosed

theorem ContextualInvariant.no_equiv {P : Program} (ci : ContextualInvariant P)
    {x y : P.State} (hx : x.val ∈ ci.inv.region) (hy : y.val ∉ ci.inv.region) :
    ¬ P.sourceGraph.Equiv x y := by
  have toConv : ∀ {a b : P.State}, P.sourceGraph.Equiv a b →
      Relation.EqvGen (PathConversion.equation Motion.observe ci.inv.Holds) a.val b.val := by
    intro a b heq
    change Relation.EqvGen (PathConversion.equation P.view P.closed) a b at heq
    induction heq with
    | rel u v h =>
      obtain ⟨q, hq, dq⟩ := h
      exact .rel _ _ ⟨q.val, (P.view_equation q u v).mp hq, ci.holds_closed dq⟩
    | refl => exact .refl _
    | symm _ _ _ ih => exact .symm _ _ ih
    | trans _ _ _ _ _ ih1 ih2 => exact .trans _ _ _ ih1 ih2
  intro heq
  exact hy ((ci.inv.conversion (toConv heq)).mp hx)

theorem ContextualInvariant.no_step {P : Program} (ci : ContextualInvariant P)
    {x y : P.State} (hx : x.val ∈ ci.inv.region) (hy : y.val ∉ ci.inv.region) :
    ¬ P.sourceGraph.Step x y := by
  rintro ⟨a, b, left, ⟨q, hq, dq⟩, right⟩
  have ha : a.val ∈ ci.inv.region := by
    by_contra ha
    exact ci.no_equiv hx ha left
  have hqObs : Motion.observe q.val = .step a.val b.val := (P.view_step q a b).mp hq
  have hHolds : ci.inv.Holds q.val := ci.holds_closed dq
  have hb : b.val ∈ ci.inv.region := by
    have hperm : a.val ∉ ci.inv.region ∨ b.val ∈ ci.inv.region := by
      simpa [Motion.Invariant.Holds, Motion.Invariant.permits, hqObs] using hHolds
    exact hperm.resolve_left (not_not.mpr ha)
  exact ci.no_equiv hb hy right

theorem ContextualInvariant.no_closure_step {P : Program} (ci : ContextualInvariant P)
    {x y : P.State} (hx : x.val ∈ ci.inv.region) (hy : y.val ∉ ci.inv.region) :
    ¬ P.sourceGraph.closure.Step x y := by
  rintro ⟨z, ms, eqv⟩
  have hz : z.val ∈ ci.inv.region := by
    have recMem : ∀ {u v : P.State}, P.sourceGraph.MultiStep u v →
        u.val ∈ ci.inv.region → v.val ∈ ci.inv.region := by
      intro u v m
      exact GSLT.MultiStep.rec (S := P.sourceGraph)
        (motive := fun s t _ => s.val ∈ ci.inv.region → t.val ∈ ci.inv.region)
        (fun _ hs => hs)
        (fun st _ ih hs => by
          apply ih
          by_contra hmid
          exact ci.no_step hs hmid st)
        m
    exact recMem ms hx
  exact ci.no_equiv hz hy eqv

variable {J : Type} [SmallCategory J] [DecidableEq J] {P : PresentedRoutes.Presentation J}

/-- Every composite morphism in an `ObservationAction` has `Projection.expands` when
each listed generator satisfies `expands`. -/
theorem obsAllExpands {s : Actions P} (d : ObservationAction s) (free : P.Free)
    (many : d.expansions free) {i j : J} (u : i ⟶ j) :
    (d.project free u).expands := by
  induction free.generated u with
  | of u hu => exact many u hu
  | id a =>
    intro q x y hstep
    dsimp only [ObservationAction.project]
    rw [s.unit, d.unit, d.unit]
    exact expands_id (s.input a) q x y hstep
  | comp_of u v _ hv ih =>
    have hcomp := expands_comp ih (many v hv)
    intro q x y hstep
    dsimp only [ObservationAction.project]
    rw [s.join, d.join, d.join]
    exact hcomp q x y hstep

/-- Lift `Projection.outgoing` from listed generators to arbitrary composite routes
`u : i ⟶ j` in `ObservationAction`. -/
theorem obsAllOutgoing {s : Actions P} (d : ObservationAction s) (free : P.Free)
    (genOut : ∀ {a b : J} (e : a ⟶ b), listed P.arrows e →
      ∀ x, (d.project free e).outgoing x)
    {i j : J} (u : i ⟶ j) (x : (s.input i).program.State) :
    (d.project free u).outgoing x := by
  induction free.generated u with
  | of u hu => exact genOut u hu x
  | id a =>
    have hid := outgoing_id (s.input a) x
    simpa [Projection.outgoing, ObservationAction.project, projId, d.unit] using hid
  | comp_of u v _ hv ih =>
    have hcomp := outgoing_comp (f := d.project free u) (g := d.project free v)
      (ih x) (genOut v hv (d.point u x))
    simpa [Projection.outgoing, ObservationAction.project, projComp, d.join] using hcomp

/-- Lift `Projection.incoming` from listed generators to arbitrary composite routes. -/
theorem obsAllIncoming {s : Actions P} (d : ObservationAction s) (free : P.Free)
    (genIn : ∀ {a b : J} (e : a ⟶ b), listed P.arrows e →
      ∀ x, (d.project free e).incoming x)
    {i j : J} (u : i ⟶ j) (x : (s.input i).program.State) :
    (d.project free u).incoming x := by
  induction free.generated u with
  | of u hu => exact genIn u hu x
  | id a =>
    have hid := incoming_id (s.input a) x
    simpa [Projection.incoming, ObservationAction.project, projId, d.unit] using hid
  | comp_of u v _ hv ih =>
    have hcomp := incoming_comp (f := d.project free u) (g := d.project free v)
      (ih x) (genIn v hv (d.point u x))
    simpa [Projection.incoming, ObservationAction.project, projComp, d.join] using hcomp

/-- Lift equation reflection from listed generators to arbitrary composite routes. -/
theorem obsAllReflectsEquations {s : Actions P} (d : ObservationAction s)
    (free : P.Free)
    (genRefl : ∀ {a b : J} (e : a ⟶ b), listed P.arrows e →
      reflectsEquations (d.project free e))
    {i j : J} (u : i ⟶ j) :
    reflectsEquations (d.project free u) := by
  induction free.generated u with
  | of u hu => exact genRefl u hu
  | id a =>
    intro x y h
    simpa [ObservationAction.project, d.unit] using h
  | comp_of u v _ hv ih =>
    intro x y h
    have h' : ∃ w, (s.input _).program.converts
        (d.point v (d.point u x)) (d.point v (d.point u y)) w := by
      simpa [ObservationAction.project, d.join] using h
    exact ih x y (genRefl v hv (d.point u x) (d.point u y) h')

/-- Lift literal state injectivity from listed generators to arbitrary composite routes. -/
theorem obsAllLiteralReflection {s : Actions P} (d : ObservationAction s)
    (free : P.Free)
    (genInj : ∀ {a b : J} (e : a ⟶ b), listed P.arrows e →
      Function.Injective (d.project free e).point)
    {i j : J} (u : i ⟶ j) :
    Function.Injective (d.project free u).point := by
  induction free.generated u with
  | of u hu => exact genInj u hu
  | id a =>
    intro x y h
    simpa [ObservationAction.project, d.unit] using h
  | comp_of u v _ hv ih =>
    intro x y h
    have h' : d.point v (d.point u x) = d.point v (d.point u y) := by
      simpa [ObservationAction.project, d.join] using h
    exact ih (genInj v hv h')

/-- Composite-route modal, box, Hennessy-Milner, bisimulation, reachability, and equality
reflection transport across ANY path `u : i ⟶ j` in an `ObservationAction`. -/
theorem obsCompositeObservations {Atom : Type*} {s : Actions P}
    (d : ObservationAction s) (free : P.Free)
    (exactly : d.single free)
    (genOut : ∀ {a b : J} (e : a ⟶ b), listed P.arrows e →
      ∀ x, (d.project free e).outgoing x)
    (genIn : ∀ {a b : J} (e : a ⟶ b), listed P.arrows e →
      ∀ x, (d.project free e).incoming x)
    (genRefl : ∀ {a b : J} (e : a ⟶ b), listed P.arrows e →
      reflectsEquations (d.project free e))
    {i j : J} (u : i ⟶ j)
    (V : Atom → EquationPredicate (s.input j).program.sourceGraph)
    (Q : EquationPredicate (s.input j).program.sourceGraph)
    (φ : HennessyMilner.Formula Atom Unit)
    (x y : (s.input i).program.State) :
    let f := d.project free u
    let one := d.one free exactly u
    let pull := (f.operational one).equationMap.pullback
    let fromTarget := fun a => pull (V a)
    (allNext (pull Q) x → allNext Q (f.point x)) ∧
    (semanticBox (s.input i).program.sourceGraph (pull Q) x ↔
      semanticBox (s.input j).program.sourceGraph Q (f.point x)) ∧
    ((logic V).sat φ (f.point x) ↔ (logic fromTarget).sat φ x) ∧
    ((observed V).Bisimilar (f.point x) (f.point y) ↔ (observed fromTarget).Bisimilar x y) ∧
    (semanticReach (s.input i).program.sourceGraph (pull Q) x ↔
      semanticReach (s.input j).program.sourceGraph Q (f.point x)) ∧
    (mustReach (pull Q) x ↔ mustReach Q (f.point x)) ∧
    Function.Injective (f.operational one).mapSemantic := by
  let f := d.project free u
  let one := d.one free exactly u
  have hout : ∀ z, f.outgoing z := obsAllOutgoing d free genOut u
  have hin : ∀ z, f.incoming z := obsAllIncoming d free genIn u
  have hrefl : reflectsEquations f := obsAllReflectsEquations d free genRefl u
  have hboxes := f.boxes one
  have hobs := f.observations one hout V φ x y
  have hreach := f.reachability one hout Q x
  exact ⟨hboxes.1.mp hout Q x, hboxes.2.mp hin Q x, hobs.1, hobs.2,
    hreach.1, hreach.2, (f.equation_reflection one).mp hrefl⟩

end CoverageAndCompositeLifting

end Mettapedia.GSLT.FamilyInterpretation
