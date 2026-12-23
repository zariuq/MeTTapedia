module

public import Mettapedia.GSLT.Compilation.Correctness.ContextualPresentations
public import Mettapedia.GSLT.Core.OperationalComparison
public import Mettapedia.GSLT.Core.OperationalColimitGraphs

/-!
# Observations on installed contextual programs

The state of a running term includes its telescope, local assumptions and
result sort. Only a formed point is a state. Equations and single actions
are separate questions in one program. A path used to prove a premise is
never itself a generator of a single action.

The operational closure admits a change of representative around a step.
A literal run of length zero requires identical states. A run modulo the
equations can instead end with an explicit conversion certificate.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.IndCompiler.Contextual.Program

open _root_.CategoryTheory
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting
open IndexedOperational
open IndexedOperational.OperationalColimits (Test)
open DependentJudgments
open PathPremises (Shape)

variable (P : Program)

abbrev State := {x // Motion.AtPoint P.root x}

/-- Project an observable pair, retaining both formation proofs.
The two result sorts of a step may differ. -/
def viewAt (T : Motion.Theory) (q : Motion.Consequences.Fact T) :
    Shape {x // Motion.AtPoint T x} :=
  match h : Motion.observe q.val with
  | .equation x y =>
    let ok := Motion.equation_points T h q.property
    .equation ⟨x,ok.1⟩ ⟨y,ok.2⟩
  | .step x y =>
    let ok := (Motion.step_points T h).mp q.property
    .step ⟨x,ok.1⟩ ⟨y,ok.2⟩
  | _ => .ordinary

abbrev view := viewAt P.root

theorem view_equation (q : P.Claim) (x y : P.State) :
    P.view q = .equation x y ↔ Motion.observe q.val = .equation x.val y.val := by
  unfold view viewAt
  split <;> simp_all [Subtype.ext_iff]

theorem view_step (q : P.Claim) (x y : P.State) :
    PathPremises.step P.view q = some (x,y) ↔ Motion.observe q.val = .step x.val y.val := by
  have bridge : PathPremises.step P.view q = some (x,y) ↔ P.view q = .step x y := by
    cases h : P.view q <;> simp [PathPremises.step,h]
  rw [bridge]
  unfold view viewAt
  split <;> simp_all [Subtype.ext_iff]

/-- Form the operational theory using the indicated evaluator for
questions. The observation layer cannot authorize an ill-typed sequent. -/
def dynamics (D : P.Claim → Prop) : GSLT :=
  generated (PathConversion.equation P.view D) (PathPremises.Edge P.view D)

def closed (q : P.Claim) : Prop := P.consequence (· ∈ ([] : List P.Claim)) q.val

abbrev sourceGraph := P.dynamics P.closed

theorem closed_iff (q : P.Claim) : P.closed q ↔ P.system.Holds q := by
  simpa [closed,InferenceTheory.Holds] using (P.derives_iff (· ∈ ([] : List P.Claim)) q).symm

/-- Search over ranks of the stored rule reader. -/
def found (q : P.Claim) : Prop := ∃ n w, P.code.issue ([],q) n = some w

theorem found_iff (q : P.Claim) : P.found q ↔ P.closed q := by
  unfold found
  rw [exists_comm]
  simp only [Code.issued]
  exact (RuleExecution.accepts_iff _ _ P.presents [] q).trans (P.derives_iff _ _)

universe u

variable {Obj : Type u} {Tm : Obj → Type} {Hom : Obj → Obj → Type} {G : Type}
  (X : Interface.Frames Tm Hom) (a : Obj) (prior : G)

abbrev executionGraph := P.dynamics (RuleExecution.proves P.system X a prior [])

theorem executed : RuleExecution.proves P.system X a prior [] = P.closed :=
  funext fun q => propext (P.run_iff X a prior [] q)

/-- The three graphs agree by the execution and enumeration results on
individual typed questions, before any equation closure is taken. -/
theorem presentations :
    P.executionGraph X a prior = P.sourceGraph ∧ P.dynamics P.found = P.sourceGraph :=
  ⟨congrArg P.dynamics (P.executed X a prior),
   congrArg P.dynamics (funext fun q => propext (P.found_iff q))⟩

def comparison : OperationalComparison P.sourceGraph where
  conversion := (P.executionGraph X a prior).Equiv
  reduction := (P.executionGraph X a prior).Step
  converts := by
    unfold executionGraph
    rw [P.executed X a prior]
    exact fun _ _ => Iff.rfl
  steps := by
    unfold executionGraph
    rw [P.executed X a prior]
    exact fun _ _ => Iff.rfl

theorem observed (t : Test) (x y : P.State) :
    t.holds P.sourceGraph x y ↔ t.holds (P.executionGraph X a prior) x y :=
  ⟨t.carry (P.comparison X a prior).iso.hom,t.carry (P.comparison X a prior).iso.inv⟩

/-- A line of operational evidence includes the actual proof offered to
the rule checker. It need not be the earliest reply of a search. -/
abbrev Packet := P.Claim × P.code.Lines

def checked (w : P.Packet) : Bool := RuleExecution.accepts P.system P.read [] w.1 w.2

theorem checked_iff (w : P.Packet) :
    P.checked w ↔ ∃ n, P.code.issue ([],w.1) n = some w.2 :=
  (P.code.issued ([],w.1) w.2).symm

def inspect (w : P.Packet) := P.view w.1

abbrev Conversion := List (P.Packet × Bool)

def converts (x y : P.State) (w : P.Conversion) : Bool :=
  PathPremises.follows (PathConversion.directed P.inspect) x y w &&
    w.all (fun r => P.checked r.1)

theorem converts_iff (x y : P.State) :
    (∃ w, P.converts x y w) ↔ P.sourceGraph.Equiv x y := by
  have law : PathConversion.equation P.inspect (fun w => P.checked w) =
      PathConversion.equation P.view P.closed := by
    funext a b
    apply propext
    constructor
    · rintro ⟨⟨c,w⟩,e,ok⟩
      exact ⟨c,e,(P.found_iff c).mp <| by
        obtain ⟨n,h⟩ := (P.checked_iff _).mp ok
        exact ⟨n,w,h⟩⟩
    · rintro ⟨q,h,d⟩
      obtain ⟨n,w,k⟩ := (P.found_iff _).mpr d
      exact ⟨(q,w),h,(P.checked_iff _).mpr ⟨n,k⟩⟩
  simp only [converts,Bool.and_eq_true,List.all_eq_true]
  rw [PathConversion.conversion_iff P.inspect (fun w => P.checked w),law]
  rfl

structure Action where
  start : P.State
  left : P.State
  right : P.State
  finish : P.State
  before : P.Conversion
  central : P.Packet
  after : P.Conversion

def fires (w : P.Action) : Bool :=
  P.converts w.start w.left w.before &&
  (decide (PathPremises.step P.inspect w.central = some (w.left,w.right)) && P.checked w.central) &&
  P.converts w.right w.finish w.after

def edge (w : P.Action) : Shape P.State := .step w.start w.finish

theorem fires_iff (x y : P.State) :
    PathPremises.Edge P.edge (fun w => P.fires w) x y ↔ P.sourceGraph.Step x y := by
  constructor
  · rintro ⟨w,seen,yes⟩
    obtain ⟨rfl,rfl⟩ : w.start = x ∧ w.finish = y := by
      simpa [PathPremises.step,edge] using seen
    simp only [fires,Bool.and_eq_true,decide_eq_true_eq] at yes
    obtain ⟨⟨left,step,proof⟩,right⟩ := yes
    obtain ⟨n,ok⟩ := (P.checked_iff _).mp proof
    exact ⟨w.left,w.right,(P.converts_iff ..).mp ⟨_,left⟩,
      ⟨w.central.1,step,(P.found_iff _).mp ⟨n,_,ok⟩⟩,(P.converts_iff ..).mp ⟨_,right⟩⟩
  · rintro ⟨a,b,left,⟨q,step,d⟩,right⟩
    obtain ⟨l,hl⟩ := (P.converts_iff ..).mpr left
    obtain ⟨r,hr⟩ := (P.converts_iff ..).mpr right
    obtain ⟨n,w,k⟩ := (P.found_iff _).mpr d
    refine ⟨⟨x,a,b,y,l,(q,w),r⟩,rfl,?_⟩
    simp only [fires,Bool.and_eq_true,decide_eq_true_eq]
    exact ⟨⟨hl,step,(P.checked_iff _).mpr ⟨n,k⟩⟩,hr⟩

def runs (x y : P.State) (ws : List P.Action) : Bool :=
  PathPremises.follows P.edge x y ws && ws.all P.fires

theorem runs_iff (x y : P.State) :
    (∃ ws, P.runs x y ws) ↔ P.sourceGraph.MultiStep x y := by
  have eq : PathPremises.Edge P.edge (fun w => P.fires w) = P.sourceGraph.Step :=
    funext fun _ => funext fun _ => propext (P.fires_iff ..)
  simp only [runs,Bool.and_eq_true,List.all_eq_true]
  rw [PathPremises.follows_iff P.edge (fun w => P.fires w),eq]
  constructor
  · intro h
    induction h using Relation.ReflTransGen.head_induction_on with
    | refl => exact .refl _
    | head p _ ih => exact .step p ih
  · intro h
    exact GSLT.MultiStep.rec (S := P.sourceGraph)
      (motive := fun s t _ => Relation.ReflTransGen P.sourceGraph.Step s t)
      (fun _ => .refl) (fun {_ _ _} p _ ih => .head p ih) h

def Evidence : Test → Type
  | .same => Unit
  | .equivalent => P.Conversion
  | .contraction => P.Action
  | .reach => List P.Action
  | .modulo => P.State × List P.Action × P.Conversion

def verify (x y : P.State) : (t : Test) → P.Evidence t → Bool
  | .same, _ => decide (x = y)
  | .equivalent, w => P.converts x y w
  | .contraction, w => decide (w.start = x ∧ w.finish = y) && P.fires w
  | .reach, ws => P.runs x y ws
  | .modulo, (z,ws,w) => P.runs x z ws && P.converts z y w

theorem verifies (t : Test) (x y : P.State) :
    (∃ w, P.verify x y t w) ↔ t.holds P.sourceGraph x y := by
  cases t with
  | same =>
    constructor
    · rintro ⟨_,ok⟩
      change x = y
      exact of_decide_eq_true ok
    · intro h
      change x = y at h
      exact ⟨(),decide_eq_true h⟩
  | equivalent => exact P.converts_iff x y
  | contraction =>
    change (∃ w : P.Action, P.verify x y .contraction w) ↔ P.sourceGraph.Step x y
    rw [← P.fires_iff]
    simp [verify,PathPremises.Edge,PathPremises.step,edge]
  | reach => exact P.runs_iff x y
  | modulo =>
    constructor
    · rintro ⟨⟨z,ws,w⟩,ok⟩
      obtain ⟨d,e⟩ := Bool.and_eq_true_iff.mp ok
      exact ⟨z,(P.runs_iff ..).mp ⟨_,d⟩,(P.converts_iff ..).mp ⟨_,e⟩⟩
    · rintro ⟨z,d,e⟩
      obtain ⟨ws,h⟩ := (P.runs_iff ..).mpr d
      obtain ⟨w,i⟩ := (P.converts_iff ..).mpr e
      exact ⟨(z,ws,w),Bool.and_eq_true_iff.mpr ⟨h,i⟩⟩

section Sequent

open Relation (EqvGen ReflTransGen)

variable {x y : P.State}

theorem same_sort (e : P.sourceGraph.Equiv x y) :
    x.val.depth = y.val.depth ∧ HEq x.val.context y.val.context ∧
      HEq x.val.assumptions y.val.assumptions ∧ HEq x.val.endpoint.type y.val.endpoint.type := by
  change EqvGen (PathConversion.equation P.view P.closed) x y at e
  induction e with
  | rel _ _ h =>
    obtain ⟨q,seen,_⟩ := h
    exact Motion.equation_fiber ((P.view_equation ..).mp seen)
  | refl => exact ⟨rfl,HEq.rfl,HEq.rfl,HEq.rfl⟩
  | symm _ _ _ ih =>
    exact ⟨ih.1.symm,ih.2.1.symm,ih.2.2.1.symm,ih.2.2.2.symm⟩
  | trans _ _ _ _ _ ih jh =>
    exact ⟨ih.1.trans jh.1,ih.2.1.trans jh.2.1,ih.2.2.1.trans jh.2.2.1,
      ih.2.2.2.trans jh.2.2.2⟩

theorem same_context (e : P.sourceGraph.Step x y) :
    x.val.depth = y.val.depth ∧ HEq x.val.context y.val.context ∧
      HEq x.val.assumptions y.val.assumptions := by
  obtain ⟨a,b,left,⟨q,h,_⟩,right⟩ := e
  obtain ⟨d,c,m,_⟩ := P.same_sort left
  obtain ⟨d',c',m',_⟩ := P.same_sort right
  obtain ⟨n,k,t⟩ := Motion.connection ((P.view_step q a b).mp h)
  exact ⟨(d.trans n).trans d',(c.trans k).trans c',(m.trans t).trans m'⟩

/-- Conversion in the generated theory is already an answer of the
equation reader at the original query. Its proof can contain a reversed
chain, a provider-backed computation, or a contextual law. -/
theorem law_iff (q : P.Claim) (kind : Motion.observe q.val = .equation x.val y.val) :
    P.sourceGraph.Equiv x y ↔ P.closed q := by
  refine ⟨?_,fun h => .rel _ _ ⟨q,(P.view_equation ..).mpr kind,h⟩⟩
  intro same D p h u
  have transfer {s t : P.State} (e : P.sourceGraph.Equiv s t) :
      EqvGen (PathConversion.equation Motion.observe D) s.val t.val := by
    change EqvGen (PathConversion.equation P.view P.closed) s t at e
    induction e with
    | rel _ _ k =>
      obtain ⟨z,seen,proof⟩ := k
      exact .rel _ _ ⟨z.val,(P.view_equation ..).mp seen,proof D p h u⟩
    | refl => exact .refl _
    | symm _ _ _ ih => exact .symm _ _ ih
    | trans _ _ _ _ _ ih jh => exact .trans _ _ _ ih jh
  have chain := transfer same
  apply h _ q.property
  rw [Motion.Advance,kind]
  rcases q with ⟨⟨n,Γ,hs,g⟩,typed⟩
  cases g with
  | equation a l r =>
    obtain ⟨e,f⟩ := Shape.equation.inj kind
    rw [← e,← f] at chain
    exact .conversion Γ hs a l r typed chain
  | _ => cases kind

/-- Every equation gives an actual path answer with zero firings.
In particular its receipt can be found even if no rewrite is enabled. -/
theorem path_of_equation (q : P.Claim) (kind : Motion.observe q.val = .path x.val y.val)
    (same : P.sourceGraph.Equiv x y) : P.found q := by
  obtain ⟨_,_,_,types⟩ := P.same_sort same
  rcases q with ⟨⟨n,Γ,hs,g⟩,typed⟩
  cases g with
  | path l r =>
    obtain ⟨e,f⟩ := Shape.path.inj kind
    rw [← e,← f] at types
    rcases l with ⟨t,a⟩
    rcases r with ⟨t',b⟩
    have eq : t = t' := eq_of_heq types
    subst t'
    let request : P.Claim := ⟨⟨n,Γ,hs,.path ⟨t,a⟩ ⟨t,b⟩⟩,typed⟩
    let law : P.Claim := ⟨⟨n,Γ,hs,.equation t a b⟩,by
      simp only [Motion.Typed,Motion.Sequent.requirements,Motion.Goal.requirements,
        Motion.Endpoint.requirements,Valid,List.mem_append,List.mem_cons,or_imp,forall_and] at typed ⊢
      tauto⟩
    have seen : Motion.observe law.val = .equation x.val y.val := by rw [← e,← f]; rfl
    have proof := (P.law_iff law seen).mp same
    have gate : P.grants request (.inr (.inl (.inl law))) :=
      (P.conversion_iff ..).mpr ⟨rfl,x.val,y.val,kind,seen⟩
    apply (P.found_iff request).mpr
    intro D p k u
    apply u request _ gate
    intro z hz
    obtain rfl : z = law := List.mem_singleton.mp hz
    exact proof D p k u
  | _ => cases kind

/-- A chain of literal action answers can be used as a path premise
without turning its intermediate points into extra assumptions. -/
theorem path_of_steps (q : P.Claim) (kind : Motion.observe q.val = .path x.val y.val)
    (trace : ReflTransGen (PathPremises.Edge P.view P.closed) x y) : P.found q := by
  apply (P.found_iff q).mpr
  intro D p k u
  apply k _ q.property
  rw [Motion.Advance,kind]
  clear kind
  induction trace with
  | refl => exact .refl
  | tail _ step ih =>
    obtain ⟨z,h,t⟩ := step
    exact .tail ih ⟨z.val,by simp [PathPremises.step,(P.view_step ..).mp h],t D p k u⟩

end Sequent

#print axioms presentations
#print axioms observed
#print axioms verifies
#print axioms law_iff
#print axioms path_of_equation
#print axioms path_of_steps

end Mettapedia.GSLT.Compilation.Correctness.IndCompiler.Contextual.Program
