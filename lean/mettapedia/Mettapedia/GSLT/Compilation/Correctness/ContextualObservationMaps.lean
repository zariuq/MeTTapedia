module

public import Mettapedia.GSLT.Compilation.Correctness.ContextualObservations
public import Mettapedia.GSLT.Core.OperationalPathColimits
public import Mettapedia.GSLT.Core.SemanticCoverage

/-!
# What a checked interpretation carries

Rule images transport judgments. A map of the running terms must also
say where each observed question is sent. An action can stay one action
or expand to a path. In the latter case its expansion is an open program
with the image of the source question as its sole additional hypothesis.

For a map preserving individual firings we characterize exactly which
target action certificates have to be lifted to transport modal tests.
Equality of representatives and equivalence by equations have different
reflection conditions.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.IndCompiler.Contextual

open _root_.CategoryTheory
open IndexedOperational
open IndexedOperational.OperationalColimits (Test)
open DependentJudgments
open Mettapedia.OSLF.Framework.GSLTTypeSynthesis

namespace Program

variable (P : Program)

/-- A finite open proof in the target can cite the translated question. -/
def given (q z : P.Claim) : Prop :=
  ∃ w, RuleExecution.accepts P.system P.read [q] z w

theorem discharge {q z : P.Claim} (h : P.closed q) (openProof : P.given q z) : P.closed z := by
  apply (P.closed_iff _).mpr
  apply (InferenceTheory.Translation.id P.system).derives (Γ := (· ∈ [q])) _ <|
    (RuleExecution.accepts_iff _ _ P.presents [q] z).mp openProof
  intro t hit
  obtain rfl : t = q := List.mem_singleton.mp hit
  exact (P.closed_iff _).mp h

def applyProof {q : P.Claim} (h : P.closed q) :
    OperationalTranslation (P.dynamics (P.given q)) P.sourceGraph :=
  generatedMap id
    (fun _ _ ⟨z,k,p⟩ => ⟨z,k,P.discharge h p⟩)
    (fun _ _ ⟨z,k,p⟩ => ⟨z,k,P.discharge h p⟩)

/-- Completeness of a list of representatives for action certificates.
Membership alone does not establish that a representative is possible. -/
def coverage (x : P.State) (rows : List P.State) : Prop :=
  ∀ y (w : P.Action), P.verify x y .contraction w →
    ∃ z ∈ rows, ∃ d, P.converts y z d

theorem coverage_iff (x : P.State) (rows : List P.State) :
    P.coverage x rows ↔ ∀ y, P.sourceGraph.Step x y →
      ∃ z ∈ rows, P.sourceGraph.Equiv y z := by
  simp only [coverage,P.converts_iff]
  constructor
  · intro cover y h
    obtain ⟨w,ok⟩ := (P.verifies .contraction x y).mpr h
    exact cover y w ok
  · intro cover y w ok
    exact cover y ((P.verifies .contraction x y).mp ⟨w,ok⟩)

end Program

/-- An interpretation of declarations together with the observable
action on formed endpoints. The law field compares questions, independent
of whether they have solutions. -/
structure Projection (A B : Submission) where
  claim : A.Claim → B.Claim
  images : Images A B claim
  point : A.program.State → B.program.State
  law : ∀ q x y, Motion.observe q.val = .equation x.val y.val →
    Motion.observe (claim q).val = .equation (point x).val (point y).val

namespace Projection

variable {A B : Submission} (f : Projection A B)

def preservesSteps : Prop :=
  ∀ (q : A.Claim) (x y : A.program.State), Motion.observe q.val = .step x.val y.val →
    Motion.observe (f.claim q).val = .step (f.point x).val (f.point y).val

/-- A proof of the image may itself be used to derive any number of
actions and the final equations. Zero actions are allowed. -/
def expands : Prop :=
  ∀ (q : A.Claim) (x y : A.program.State), Motion.observe q.val = .step x.val y.val →
    (B.program.dynamics (B.program.given (f.claim q))).closure.Step (f.point x) (f.point y)

theorem carries {q : A.Claim} (h : A.program.closed q) : B.program.closed (f.claim q) :=
  (B.program.closed_iff _).mpr <| (systems.map (arrow f.claim f.images)).holds
    ((A.program.closed_iff q).mp h)

theorem law_image (x y : A.program.State)
    (h : PathConversion.equation A.program.view A.program.closed x y) :
    PathConversion.equation B.program.view B.program.closed (f.point x) (f.point y) := by
  obtain ⟨q,e,ok⟩ := h
  exact ⟨_,(B.program.view_equation ..).mpr (f.law q x y
    ((A.program.view_equation ..).mp e)),f.carries ok⟩

theorem preserves {x y : A.program.State} (h : A.program.sourceGraph.Equiv x y) :
    B.program.sourceGraph.Equiv (f.point x) (f.point y) := by
  change Relation.EqvGen (PathConversion.equation A.program.view A.program.closed) x y at h
  induction h with
  | rel x y e => exact .rel _ _ (f.law_image x y e)
  | refl => exact .refl _
  | symm _ _ _ ih => exact .symm _ _ ih
  | trans _ _ _ _ _ ih jh => exact .trans _ _ _ ih jh

def operational (one : f.preservesSteps) :
    OperationalTranslation A.program.sourceGraph B.program.sourceGraph :=
  generatedMap f.point f.law_image (by
    rintro x y ⟨q,h,d⟩
    exact ⟨_,(B.program.view_step ..).mpr (one q x y
      ((A.program.view_step ..).mp h)),f.carries d⟩)

theorem one_expands (one : f.preservesSteps) : f.expands := by
  intro q x y h
  apply GSLT.closure_step_of_step
  refine ⟨_,_,.refl _,⟨f.claim q,(B.program.view_step ..).mpr (one q x y h),?_⟩,.refl _⟩
  exact (RuleExecution.accepts_iff _ _ B.program.presents [f.claim q] _).mpr
    (.hyp List.mem_cons_self)

def path (many : f.expands) : PathTranslation A.program.sourceGraph B.program.sourceGraph where
  mapTerm := f.point
  mapEquiv := f.preserves
  mapStep := by
    rintro x y ⟨a,b,left,⟨q,h,ok⟩,right⟩
    have chain := many q a b ((A.program.view_step ..).mp h)
    have go := Test.carry (B.program.applyProof (f.carries ok)) .modulo chain
    have shift : B.program.sourceGraph.closure.Step (f.point x) (f.point a) :=
      ⟨_,.refl _,f.preserves left⟩
    exact B.program.sourceGraph.closure.rewrites_resp_right
      (GSLT.closure_step_trans shift go) (f.preserves right)

/-- A target certificate for a transported fact may be found afresh.
This does not identify any proof lines across the two installations. -/
theorem fresh (one : f.preservesSteps) (t : Test) (x y : A.program.State)
    (w : A.program.Evidence t) (ok : A.program.verify x y t w) :
    ∃ v, B.program.verify (f.point x) (f.point y) t v :=
  (B.program.verifies ..).mpr (t.carry (f.operational one) ((A.program.verifies ..).mp ⟨w,ok⟩))

theorem fresh_path (many : f.expands) (x y : A.program.State)
    (w : A.program.Evidence .modulo) (ok : A.program.verify x y .modulo w) :
    ∃ v, B.program.verify (f.point x) (f.point y) .modulo v :=
  (B.program.verifies ..).mpr ((f.path many).mapPath ((A.program.verifies ..).mp ⟨w,ok⟩))

/-- For distinguishing written states, injectivity on states themselves
is necessary and sufficient. -/
theorem literal_reflection :
    (∀ x y, (∃ w, B.program.verify (f.point x) (f.point y) .same w) →
      ∃ w, A.program.verify x y .same w) ↔ Function.Injective f.point := by
  simp only [Program.verifies,Test.holds]
  exact ⟨fun h {_ _} => h _ _,fun h _ _ p => h p⟩

/-- For distinctions up to equations, injectivity is needed only on
classes. A newly provable equation is the precise obstruction. -/
theorem equation_reflection (one : f.preservesSteps) :
    (∀ x y, (∃ w, B.program.converts (f.point x) (f.point y) w) →
      ∃ w, A.program.converts x y w) ↔
      Function.Injective (f.operational one).mapSemantic := by
  simp only [Program.converts_iff]
  constructor
  · intro reflect x y
    refine Quotient.inductionOn₂ x y ?_
    intro u v h
    apply Quotient.sound
    exact reflect u v (Quotient.exact h)
  · intro inj x y h
    apply Quotient.exact
    apply inj
    exact Quotient.sound h

/-- Every checked target edge at an image point must be accounted for
by a source edge, up to a checked conversion in the target. -/
def outgoing (x : A.program.State) : Prop :=
  ∀ y (w : B.program.Action), B.program.verify (f.point x) y .contraction w →
    ∃ z, (∃ v, A.program.verify x z .contraction v) ∧ ∃ c, B.program.converts (f.point z) y c

def incoming (x : A.program.State) : Prop :=
  ∀ y (w : B.program.Action), B.program.verify y (f.point x) .contraction w →
    ∃ z, (∃ v, A.program.verify z x .contraction v) ∧ ∃ c, B.program.converts (f.point z) y c

theorem outgoing_iff (one : f.preservesSteps) :
    (∀ x, f.outgoing x) ↔ (f.operational one).CoversClasses := by
  constructor
  · intro lift x y h
    obtain ⟨w,ok⟩ := (B.program.verifies .contraction _ _).mpr h
    obtain ⟨z,edge,conv⟩ := lift x y w ok
    exact ⟨z,(A.program.verifies ..).mp edge,(B.program.converts_iff ..).mp conv⟩
  · intro lift x y w ok
    obtain ⟨z,edge,conv⟩ := lift x y ((B.program.verifies .contraction _ _).mp ⟨w,ok⟩)
    exact ⟨z,(A.program.verifies ..).mpr edge,(B.program.converts_iff ..).mpr conv⟩

theorem incoming_iff (one : f.preservesSteps) :
    (∀ x, f.incoming x) ↔ LiftsPredecessors (f.operational one) := by
  constructor
  · intro lift x y h
    obtain ⟨w,ok⟩ := (B.program.verifies .contraction _ _).mpr h
    obtain ⟨z,edge,conv⟩ := lift x y w ok
    exact ⟨z,(A.program.verifies ..).mp edge,(B.program.converts_iff ..).mp conv⟩
  · intro lift x y w ok
    obtain ⟨z,edge,conv⟩ := lift x y ((B.program.verifies .contraction _ _).mp ⟨w,ok⟩)
    exact ⟨z,(A.program.verifies ..).mpr edge,(B.program.converts_iff ..).mpr conv⟩

/-- With one complete source enumeration there is no need to identify
derivations in the target with derivations in the source. It suffices to
match all target successors to the images of the listed representatives. -/
theorem list_iff (x : A.program.State) (rows : List A.program.State)
    (sound : ∀ z ∈ rows, ∃ v, A.program.verify x z .contraction v)
    (complete : A.program.coverage x rows) :
    B.program.coverage (f.point x) (rows.map f.point) ↔ f.outgoing x := by
  have E := B.program.sourceGraph.equations.iseqv
  constructor
  · intro h y w ok
    obtain ⟨a,hit,conv⟩ := h y w ok
    obtain ⟨z,mem,rfl⟩ := List.mem_map.mp hit
    exact ⟨z,sound z mem,(B.program.converts_iff ..).mpr
      (E.symm ((B.program.converts_iff ..).mp conv))⟩
  · intro h y w ok
    obtain ⟨z,⟨v,p⟩,conv⟩ := h y w ok
    obtain ⟨z',hit,q⟩ := complete z v p
    exact ⟨_,List.mem_map.mpr ⟨z',hit,rfl⟩,(B.program.converts_iff ..).mpr
      (E.trans (E.symm ((B.program.converts_iff ..).mp conv))
        (f.preserves ((A.program.converts_iff ..).mp q)))⟩

/-- The two universal observations inspect opposite directions of an
edge. Each lifting condition is both necessary and sufficient when all
equation-invariant predicates are available. -/
theorem boxes (one : f.preservesSteps) :
    let pull := (f.operational one).equationMap.pullback
    ((∀ x, f.outgoing x) ↔ ∀ V x, allNext (pull V) x → allNext V (f.point x)) ∧
    ((∀ x, f.incoming x) ↔ ∀ V x,
      semanticBox A.program.sourceGraph (pull V) x ↔
        semanticBox B.program.sourceGraph V (f.point x)) :=
  ⟨(f.outgoing_iff one).trans (f.operational one).universal_iff.symm,
   (f.incoming_iff one).trans (box_iff_lifts (f.operational one)).symm⟩

theorem observations {Atom : Type*} (one : f.preservesSteps) (cover : ∀ x, f.outgoing x)
    (V : Atom → EquationPredicate B.program.sourceGraph) (φ : HennessyMilner.Formula Atom Unit)
    (x y : A.program.State) :
    let fromTarget := fun a => (f.operational one).equationMap.pullback (V a)
    ((logic V).sat φ (f.point x) ↔ (logic fromTarget).sat φ x) ∧
    ((observed V).Bisimilar (f.point x) (f.point y) ↔ (observed fromTarget).Bisimilar x y) := by
  let lifted := (f.operational one).covered ((f.outgoing_iff one).mp cover)
  exact ⟨lifted.modal V φ x,lifted.observed_bisimilar V x y⟩

theorem reachability (one : f.preservesSteps) (cover : ∀ x, f.outgoing x)
    (V : EquationPredicate B.program.sourceGraph) (x : A.program.State) :
    let W := (f.operational one).equationMap.pullback V
    (semanticReach A.program.sourceGraph W x ↔ semanticReach B.program.sourceGraph V (f.point x)) ∧
    (mustReach W x ↔ mustReach V (f.point x)) := by
  let lifted := (f.operational one).covered ((f.outgoing_iff one).mp cover)
  exact ⟨lifted.reach V x,lifted.must V x⟩

#print axioms fresh
#print axioms fresh_path
#print axioms equation_reflection
#print axioms list_iff
#print axioms boxes
#print axioms observations
#print axioms reachability

end Projection

open Control.ListedStageRoutes (listed)
open OperationalColimits (inject)

variable {J : Type} [SmallCategory J] [DecidableEq J] {P : PresentedRoutes.Presentation J}

/-- Give the action on states and check observable shapes on just the
generating arrows. The hypotheses on `s` check rule images separately. -/
structure ObservationAction (s : Actions P) where
  point : ∀ {i j : J}, (i ⟶ j) → (s.input i).program.State → (s.input j).program.State
  unit : ∀ i x, point (𝟙 i) x = x
  join : ∀ {i j k : J} (u : i ⟶ j) (v : j ⟶ k) x, point (u ≫ v) x = point v (point u x)
  agree : ∀ {i j} (u v : i ⟶ j), P.relation u v → ∀ x, point u x = point v x
  law : ∀ {i j} (u : i ⟶ j), listed P.arrows u →
    ∀ (q : (s.input i).Claim) x y, Motion.observe q.val = .equation x.val y.val →
      Motion.observe (s.act u q).val = .equation (point u x).val (point u y).val

namespace ObservationAction

variable {s : Actions P} (d : ObservationAction s) (free : P.Free)

def project {i j : J} (u : i ⟶ j) : Projection (s.input i) (s.input j) where
  point := d.point u
  claim := s.act u
  images := s.all_images free u
  law := by
    induction free.generated u with
    | of u h => exact d.law u h
    | id => intro q x y h; rw [s.unit,d.unit,d.unit]; exact h
    | comp_of u v _ hv hu =>
      intro q x y h
      rw [s.join,d.join,d.join]
      exact d.law v hv _ _ _ (hu _ _ _ h)

/-- Single-step observations require a step on each generator. -/
def single : Prop :=
  ∀ {i j} (u : i ⟶ j), listed P.arrows u → (d.project free u).preservesSteps

/-- A diagram allowed to split or erase actions supplies an open
expansion at each generator. This condition makes no claim about
single-action observations in the receiving theory. -/
def expansions : Prop :=
  ∀ {i j} (u : i ⟶ j), listed P.arrows u → (d.project free u).expands

theorem expand_one (exactly : d.single free) : d.expansions free :=
  fun {_ _} u h => (d.project free u).one_expands (exactly u h)

theorem one (exactly : d.single free) {i j : J} (u : i ⟶ j) :
    (d.project free u).preservesSteps := by
  simp only [Projection.preservesSteps,project]
  induction free.generated u with
  | of u h => exact exactly u h
  | id => intro q x y h; rw [s.unit,d.unit,d.unit]; exact h
  | comp_of u v _ hv hu =>
    intro q x y h
    rw [s.join,d.join,d.join]
    exact exactly v hv _ _ _ (hu _ _ _ h)

def stages (exactly : d.single free) : J ⥤ OperationalTheory where
  obj i := ⟨(s.input i).program.sourceGraph⟩
  map u := (d.project free u).operational (d.one free exactly u)
  map_id i := OperationalTranslation.ext (funext (d.unit i))
  map_comp u v := OperationalTranslation.ext (funext (d.join u v))

theorem respects (exactly : d.single free) : P.Respects (d.stages free exactly) :=
  fun _ _ u v h => OperationalTranslation.ext (funext (d.agree u v h))

/-- Once a path is expanded, the next arrow acts on its full path,
without requiring any concatenation to consist of just one edge. -/
def pathMap (many : d.expansions free) {i j : J} (u : i ⟶ j) :
    PathTranslation (s.input i).program.sourceGraph (s.input j).program.sourceGraph where
  mapTerm := d.point u
  mapEquiv := (d.project free u).preserves
  mapStep := by
    induction free.generated u with
    | of u h => exact ((d.project free u).path (many u h)).mapStep
    | id => intro x y h; erw [d.unit,d.unit]; exact GSLT.closure_step_of_step h
    | comp_of u v _ hv hu =>
      intro x y h
      erw [d.join,d.join]
      exact ((d.project free v).path (many v hv)).mapPath (hu h)

def paths (many : d.expansions free) : J ⥤ PathTheory where
  obj i := ⟨(s.input i).program.sourceGraph⟩
  map u := d.pathMap free many u
  map_id i := PathTranslation.ext (funext (d.unit i))
  map_comp u v := PathTranslation.ext (funext (d.join u v))

theorem paths_respect (many : d.expansions free) : P.Respects (d.paths free many) :=
  fun _ _ u v h => PathTranslation.ext (funext (d.agree u v h))

variable [IsFiltered J] {V E : Type*} [Finite V] [Finite E]

/-- At one common stage the original source is reparsable and all
actions and conversions in the batch have checked proof lines. The same
leg serves all vertices originating at the same stage. -/
theorem simultaneous (exactly : d.single free) (site : V → J) (x : ∀ v, (s.input (site v)).program.State)
    (start finish : E → V) (tests : E → Test) :
    let D := d.stages free exactly
    (∀ e, (tests e).holds (OperationalColimits.theory D)
      (inject D (site (start e)) (x (start e))) (inject D (site (finish e)) (x (finish e)))) ↔
      ∃ (j : J) (leg : ∀ i, i ∈ Set.range site → (i ⟶ j)),
        (s.input j).Witnessed ∧ ∀ e, ∃ w, (s.input j).program.verify
          (d.point (leg _ (Set.mem_range_self (start e))) (x (start e)))
          (d.point (leg _ (Set.mem_range_self (finish e))) (x (finish e))) (tests e) w := by
  refine (OperationalColimits.simultaneous (d.stages free exactly) site x start finish tests).trans ?_
  refine exists_congr fun j => exists_congr fun leg => ?_
  rw [and_iff_right (s.input j).witnessed]
  exact forall_congr' fun e => ((s.input j).program.verifies (tests e) _ _).symm

/-- At the path scale a marked equation is a zero-action possibility.
The receiver checks the whole path and its final change of representative. -/
theorem simultaneous_paths (many : d.expansions free) (site : V → J)
    (x : ∀ v, (s.input (site v)).program.State) (start finish : E → V) :
    let D := d.paths free many ⋙ PathTheory.closure
    (∀ e, (OperationalColimits.theory D).Step
      (inject D (site (start e)) (x (start e))) (inject D (site (finish e)) (x (finish e)))) ↔
      ∃ (j : J) (leg : ∀ i, i ∈ Set.range site → (i ⟶ j)),
        (s.input j).Witnessed ∧ ∀ e, ∃ w, (s.input j).program.verify
          (d.point (leg _ (Set.mem_range_self (start e))) (x (start e)))
          (d.point (leg _ (Set.mem_range_self (finish e))) (x (finish e))) .modulo w := by
  refine (OperationalColimits.simultaneous (d.paths free many ⋙ PathTheory.closure)
    site x start finish (fun _ => .contraction)).trans ?_
  refine exists_congr fun j => exists_congr fun leg => ?_
  rw [and_iff_right (s.input j).witnessed]
  exact forall_congr' fun _ => ((s.input j).program.verifies .modulo _ _).symm

#print axioms paths_respect
#print axioms simultaneous_paths
#print axioms respects
#print axioms simultaneous

end ObservationAction

end Mettapedia.GSLT.Compilation.Correctness.IndCompiler.Contextual
