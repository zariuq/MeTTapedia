module

public import Mettapedia.GSLT.Compilation.Correctness.InterpretedOccurrences
public import Mettapedia.GSLT.Core.OperationalColimitExecutions
public import Mettapedia.GSLT.Core.SemanticCoverage

/-! # Lifting contextual steps through a changing authored language

The receiver may enable a step after a change of stage. The source may
then change stage too. At a common receiver the two interpretations
commute on the entire original language, and the endpoints agree up to
a declared conversion. This condition characterizes coverage of the
realized map without assuming coverage of the diagram arrows.

The step witnesses retain their addresses and their emitted programs.
The comparison of the two answers observes their equation classes.
Incoming steps have a separate lifting condition.
-/

@[expose] public section

set_option autoImplicit false
namespace Mettapedia.GSLT.Compilation.Correctness

open _root_.CategoryTheory
open Mettapedia.CategoryTheory (IndDiagram)
open Mettapedia.CategoryTheory.IndDiagram (Represents)
open Mettapedia.OSLF.Framework.GSLTTypeSynthesis
open Mettapedia.OSLF.MeTTaIL.Syntax (Pattern)
open IndexedOperational IndexedOperational.OperationalColimits
open ProofRelevant (StepEvidence)

universe u v w

namespace EventualCoverage

inductive Direction where
  | outgoing
  | incoming

def Direction.read {α : Type u} {β : Sort w} (d : Direction) (R : α → α → β) (x y : α) : β :=
  match d with
  | .outgoing => R x y
  | .incoming => R y x

/-- Either endpoint of the step can be fixed at its supplied representative. -/
private theorem from_stage {I : Type u} [SmallCategory I] [IsFiltered I]
    (D : I ⥤ OperationalTheory.{u}) (d : Direction)
    {i : I} (x : (D.obj i).theory.Term) (y : Term D) :
    d.read (theory D).Step (inject D i x) y ↔
      ∃ (j : I) (f : i ⟶ j) (z : (D.obj j).theory.Term),
        d.read (D.obj j).theory.Step ((D.map f).mapTerm x) z ∧ inject D j z = y := by
  cases d with
  | outgoing => exact reduction_from_stage_iff D x y
  | incoming =>
    constructor
    · intro step
      obtain ⟨j,a,b,s,t,h⟩ := (reduction_iff_has_stage_reduction D).mp step
      exact stage_relation_from_inject D (fun l u v => (D.obj l).theory.Step v u)
        (fun {_ _} g {_ _} => (D.map g).mapStep) x ⟨j,b,a,t,s,h⟩
    · rintro ⟨j,f,z,h,rfl⟩
      exact (reduction_iff_has_stage_reduction D).mpr
        ⟨j,z,_,rfl,(inject_along D f x).symm,h⟩

variable {C : Type v} [Category.{u} C] {F : C ⥤ OperationalTheory.{u}}

/-- Witnesses for the two operations used in a lifting square. -/
structure Witnesses (F : C ⥤ OperationalTheory.{u}) where
  steps : ∀ A, StepEvidence (F.obj A).theory
  Conversion : ∀ A, (F.obj A).theory.Term → (F.obj A).theory.Term → Type u
  converts : ∀ A x y, Nonempty (Conversion A x y) ↔ (F.obj A).theory.Equiv x y

namespace Witnesses

variable (E : Witnesses F) (d : Direction) {X Y : IndDiagram C}

private theorem edge_iff (A : C) (x y : (F.obj A).theory.Term) :
    Nonempty (d.read (E.steps A).Evidence x y) ↔ d.read (F.obj A).theory.Step x y := by
  cases d <;> exact (E.steps A).erases_iff _ _

/-- The later representative agrees on every term of the original
source. Only the newly produced endpoint needs an equation. -/
def Square (f : X.value ⟶ Y.value) {i l : X.I} {j k : Y.I}
    (a : X.F.obj i ⟶ Y.F.obj j) (g : j ⟶ k) (w : i ⟶ l)
    (z : (F.obj (X.F.obj l)).theory.Term) (y : (F.obj (Y.F.obj k)).theory.Term) : Prop :=
  ∃ (m : Y.I) (v : k ⟶ m) (b : X.F.obj l ⟶ Y.F.obj m), Represents f l m b ∧
    X.F.map w ≫ b = a ≫ Y.F.map (g ≫ v) ∧
    Nonempty (E.Conversion (Y.F.obj m) ((F.map b).mapTerm z) ((F.map (Y.F.map v)).mapTerm y))

/-- The two legs first agree at a stage of the receiver. A single
further arrow can witness the conversion there and retain that square. -/
theorem square_iff {f : X.value ⟶ Y.value} {i l : X.I} {j k : Y.I}
    {a : X.F.obj i ⟶ Y.F.obj j} (ha : Represents f i j a) (g : j ⟶ k) (w : i ⟶ l)
    (z : (F.obj (X.F.obj l)).theory.Term) (y : (F.obj (Y.F.obj k)).theory.Term) :
    E.Square f a g w z y ↔
      Equivalent (Y.F ⋙ F) ((transport F f).mapTerm (inject (X.F ⋙ F) l z)) (inject (Y.F ⋙ F) k y) := by
  let D := Y.F ⋙ F
  constructor
  · rintro ⟨m,v,b,hb,_,eq⟩
    rw [transport_inject F hb,inject_along (Y.F ⋙ F) v y]
    exact (inclusion D m).mapEquiv ((E.converts _ _ _).mp eq)
  · intro same
    obtain ⟨r,c,hc⟩ := IndDiagram.exists_rep f l
    have meet : Y.EventuallyEqual (X.F.map w ≫ c) (a ≫ Y.F.map g) := by
      rw [← IndDiagram.eq_iff]
      unfold Represents at ha hc
      simp only [Functor.map_comp,Category.assoc,IndDiagram.ι_naturality,hc,ha,
        IndDiagram.ι_naturality_assoc]
    obtain ⟨q,u,v,square⟩ := meet
    have eq : Equivalent D
        (inject D q ((D.map u).mapTerm ((F.map c).mapTerm z)))
        (inject D q ((D.map v).mapTerm y)) := by
      rw [← inject_along D u,← inject_along D v]
      rwa [transport_inject F hc] at same
    obtain ⟨m,t,proof⟩ := (stage_relation_same_route_iff D (fun i => (D.obj i).theory.Equiv)
      (fun {_ _} f {_ _} => (D.map f).mapEquiv) _ _).mp
        ((equivalent_iff_has_stage_equation D).mp eq)
    refine ⟨m,v ≫ t,c ≫ Y.F.map (u ≫ t),?_,?_,(E.converts _ _ _).mpr ?_⟩
    · unfold Represents
      rw [Functor.map_comp,Category.assoc,IndDiagram.ι_naturality]
      exact hc
    · simpa only [Functor.map_comp,Category.assoc] using
        congrArg (fun h => h ≫ Y.F.map t) square
    · rw [F.map_comp,Y.F.map_comp,Y.F.map_comp,F.map_comp,F.map_comp]
      exact proof

/-- A representative must answer all steps available after any further
receiver arrow. Its witness can use a later stage of the source. -/
def LiftsAt (f : X.value ⟶ Y.value) {i : X.I} {j : Y.I} (a : X.F.obj i ⟶ Y.F.obj j) : Prop :=
  ∀ (x : (F.obj (X.F.obj i)).theory.Term) {k : Y.I} (g : j ⟶ k) y,
    Nonempty (d.read (E.steps (Y.F.obj k)).Evidence
      ((F.map (Y.F.map g)).mapTerm ((F.map a).mapTerm x)) y) →
    ∃ (l : X.I) (w : i ⟶ l) (z : (F.obj (X.F.obj l)).theory.Term),
      Nonempty (d.read (E.steps (X.F.obj l)).Evidence ((F.map (X.F.map w)).mapTerm x) z) ∧
      E.Square f a g w z y

def Lifts (f : X.value ⟶ Y.value) : Prop :=
  ∀ {i : X.I} {j : Y.I} {a : X.F.obj i ⟶ Y.F.obj j}, Represents f i j a → E.LiftsAt d f a

/-- Local exactness depends only on the source stage and the realized
map. Different choices of representative need not be compared by hand. -/
theorem liftsAt_iff {f : X.value ⟶ Y.value} {i : X.I} {j : Y.I}
    {a : X.F.obj i ⟶ Y.F.obj j} (ha : Represents f i j a) :
    E.LiftsAt d f a ↔ ∀ (x : (F.obj (X.F.obj i)).theory.Term) y,
      d.read (theory (Y.F ⋙ F)).Step ((transport F f).mapTerm (inject (X.F ⋙ F) i x)) y →
      ∃ z, d.read (theory (X.F ⋙ F)).Step (inject (X.F ⋙ F) i x) z ∧
        Equivalent (Y.F ⋙ F) ((transport F f).mapTerm z) y := by
  constructor
  · intro lift x y h
    rw [transport_inject F ha x] at h
    obtain ⟨k,g,b,edge,rfl⟩ := (from_stage (Y.F ⋙ F) d _ y).mp h
    obtain ⟨l,w,z,move,square⟩ := lift x g b ((E.edge_iff d _ _ _).mpr edge)
    exact ⟨inject (X.F ⋙ F) l z,
      (from_stage (X.F ⋙ F) d x _).mpr ⟨l,w,z,(E.edge_iff d _ _ _).mp move,rfl⟩,
      (E.square_iff ha g w z b).mp square⟩
  · intro cover x k g y edge
    have target : d.read (theory (Y.F ⋙ F)).Step
        ((transport F f).mapTerm (inject (X.F ⋙ F) i x)) (inject (Y.F ⋙ F) k y) := by
      rw [transport_inject F ha]
      exact (from_stage (Y.F ⋙ F) d _ _).mpr ⟨k,g,y,(E.edge_iff d _ _ _).mp edge,rfl⟩
    obtain ⟨z,move,same⟩ := cover x _ target
    obtain ⟨l,w,b,step,rfl⟩ := (from_stage (X.F ⋙ F) d x z).mp move
    exact ⟨l,w,b,(E.edge_iff d _ _ _).mpr step,(E.square_iff ha g w b y).mpr same⟩

theorem lifts_iff (f : X.value ⟶ Y.value) :
    E.Lifts d f ↔ ∀ x y, d.read (theory (Y.F ⋙ F)).Step ((transport F f).mapTerm x) y →
      ∃ z, d.read (theory (X.F ⋙ F)).Step x z ∧ Equivalent (Y.F ⋙ F) ((transport F f).mapTerm z) y := by
  constructor
  · intro lifts x
    obtain ⟨i,p,rfl⟩ := term_from_stage (X.F ⋙ F) x
    obtain ⟨j,a,ha⟩ := IndDiagram.exists_rep f i
    exact (E.liftsAt_iff d ha).mp (lifts ha) p
  · intro cover i j a ha
    exact (E.liftsAt_iff d ha).mpr fun x => cover (inject (X.F ⋙ F) i x)

/-- Testing one chosen family of representatives suffices. -/
theorem family_iff (a : IndDiagram.Family X Y) :
    E.Lifts d a.hom ↔ ∀ i, E.LiftsAt d a.hom (a.leg i) := by
  refine ⟨fun h i => h (a.rep i),fun h i j b hb => ?_⟩
  exact (E.liftsAt_iff d hb).mpr ((E.liftsAt_iff d (a.rep i)).mp (h i))

theorem outgoing_iff (f : X.value ⟶ Y.value) :
    E.Lifts .outgoing f ↔ (transport F f).CoversClasses :=
  E.lifts_iff .outgoing f

theorem incoming_iff (f : X.value ⟶ Y.value) :
    E.Lifts .incoming f ↔ LiftsPredecessors (transport F f) :=
  E.lifts_iff .incoming f

/-- A change of filtered presentation preserves both directions of
lifting, even if its individual stage maps cannot lift. -/
theorem lifts_iso (e : X.value ≅ Y.value) : E.Lifts d e.hom := by
  apply (E.lifts_iff d e.hom).mpr
  intro x y step
  have back : d.read (theory (X.F ⋙ F)).Step
      ((transport F e.inv).mapTerm ((transport F e.hom).mapTerm x)) ((transport F e.inv).mapTerm y) := by
    cases d <;> exact (transport F e.inv).mapStep step
  rw [inverse_term F e x] at back
  refine ⟨_,back,?_⟩
  rw [show (transport F e.hom).mapTerm ((transport F e.inv).mapTerm y) = y from inverse_term F e.symm y]
  exact .refl _

/-- Composition allows the intermediate witness and its image to
differ by a declared equation. -/
theorem lifts_comp {Z : IndDiagram C} {f : X.value ⟶ Y.value} {g : Y.value ⟶ Z.value}
    (first : E.Lifts d f) (second : E.Lifts d g) : E.Lifts d (f ≫ g) := by
  have across (x : Term (X.F ⋙ F)) :
      (transport F (f ≫ g)).mapTerm x = (transport F g).mapTerm ((transport F f).mapTerm x) :=
    congrArg (fun h : (cocone (X.F ⋙ F)).pt ⟶ (cocone (Z.F ⋙ F)).pt => h.mapTerm x)
      (IndDiagram.descend_comp F (realization F X) (realization F Y) (realization F Z) f g)
  apply (E.lifts_iff d _).mpr
  intro x z step
  rw [across x] at step
  obtain ⟨y,mid,last⟩ := (E.lifts_iff d g).mp second _ _ step
  obtain ⟨b,move,same⟩ := (E.lifts_iff d f).mp first _ _ mid
  refine ⟨b,move,?_⟩
  rw [across b]
  exact .trans _ _ _ ((transport F g).mapEquiv same) last

noncomputable def covered {f : X.value ⟶ Y.value} (h : E.Lifts .outgoing f) :
    SemanticCoveredTranslation (theory (X.F ⋙ F)) (theory (Y.F ⋙ F)) :=
  (transport F f).covered ((E.outgoing_iff f).mp h)

/-- Existential reflection and universal preservation independently
characterize these squares. The other directions are automatic. -/
theorem modal_iff (f : X.value ⟶ Y.value) :
    let S := theory (X.F ⋙ F)
    let T := theory (Y.F ⋙ F)
    let m := transport F f
    (E.Lifts .outgoing f ↔ ∀ (P : EquationPredicate T) x,
      semanticDiamond T P (m.mapTerm x) ↔ semanticDiamond S (m.equationMap.pullback P) x) ∧
    (E.Lifts .outgoing f ↔ ∀ (P : EquationPredicate T) x,
      allNext (m.equationMap.pullback P) x ↔ allNext P (m.mapTerm x)) := by
  intro S T m
  rw [E.outgoing_iff]
  constructor
  · exact ⟨fun h P x => ⟨m.reflects_iff.mpr h P x,m.preserves_semanticDiamond P x⟩,
      fun h => m.reflects_iff.mp fun P x => (h P x).mp⟩
  · exact ⟨fun h P x => ⟨m.universal_iff.mpr h P x,m.allNext_of_map P x⟩,
      fun h => m.universal_iff.mp fun P x => (h P x).mp⟩

theorem box_iff (f : X.value ⟶ Y.value) :
    let m := transport F f
    E.Lifts .incoming f ↔ ∀ (P : EquationPredicate (theory (Y.F ⋙ F))) x,
      semanticBox (theory (X.F ⋙ F)) (m.equationMap.pullback P) x ↔
        semanticBox (theory (Y.F ⋙ F)) P (m.mapTerm x) :=
  (E.incoming_iff f).trans (box_iff_lifts (transport F f)).symm

/-- All visits are linked by actual stage arrows. Any representative
of the start state can be fixed in advance. -/
theorem lift_stream {f : X.value ⟶ Y.value} (h : E.Lifts .outgoing f)
    (x : StageTerm (X.F ⋙ F)) (path : ℕ → Term (Y.F ⋙ F))
    (start : Equivalent (Y.F ⋙ F) ((transport F f).mapTerm (project (X.F ⋙ F) x)) (path 0))
    (next : ∀ n, Reduction (Y.F ⋙ F) (path n) (path (n+1))) :
    ∃ run : Execution (X.F ⋙ F) (fun i => E.steps (X.F.obj i)), run.state 0 = x ∧
      ∀ n, Equivalent (Y.F ⋙ F)
        ((transport F f).mapTerm (project (X.F ⋙ F) (run.state n))) (path n) := by
  obtain ⟨r,init,moves,same⟩ := (E.covered h).infinite _ path start next
  obtain ⟨p,hp,at_⟩ := (execution_iff (X.F ⋙ F) (fun i => E.steps (X.F.obj i)) x r).mp
    ⟨init.symm,moves⟩
  exact ⟨p,hp,fun n => by rw [at_]; exact same n⟩

abbrev Run (X : IndDiagram C) := Execution (X.F ⋙ F) (fun i => E.steps (X.F.obj i))

/-- The interpretations at successive visits commute as arrows. Each
visit also carries a conversion from the interpreted state to the actual
state of the receiving execution. -/
structure Paired (f : X.value ⟶ Y.value) where
  left : E.Run X
  right : E.Run Y
  leg : ∀ n, X.F.obj (left.state n).1 ⟶ Y.F.obj (right.state n).1
  represents : ∀ n, Represents f _ _ (leg n)
  commutes : ∀ n, X.F.map (left.route n) ≫ leg (n+1) = leg n ≫ Y.F.map (right.route n)
  compare : ∀ n, E.Conversion (Y.F.obj (right.state n).1)
    ((F.map (leg n)).mapTerm (left.state n).2) (right.state n).2

variable {E} {f : X.value ⟶ Y.value}

theorem Paired.aligned (p : E.Paired f) (n : ℕ) :
    Equivalent (Y.F ⋙ F)
      ((transport F f).mapTerm (project (X.F ⋙ F) (p.left.state n)))
      (project (Y.F ⋙ F) (p.right.state n)) := by
  unfold project
  rw [transport_inject F (p.represents n)]
  exact (inclusion (Y.F ⋙ F) _).mapEquiv ((E.converts _ _ _).mp ⟨p.compare n⟩)

private structure Visit (E : Witnesses F) (f : X.value ⟶ Y.value)
    (x : StageTerm (X.F ⋙ F)) (y : Term (Y.F ⋙ F)) where
  site : Y.I
  term : (F.obj (Y.F.obj site)).theory.Term
  leg : X.F.obj x.1 ⟶ Y.F.obj site
  rep : Represents f _ _ leg
  projects : inject (Y.F ⋙ F) site term = y
  proof : E.Conversion (Y.F.obj site) ((F.map leg).mapTerm x.2) term

private theorem first_visit (E : Witnesses F) {x : StageTerm (X.F ⋙ F)} {y : Term (Y.F ⋙ F)}
    (same : Equivalent (Y.F ⋙ F) ((transport F f).mapTerm (project (X.F ⋙ F) x)) y) :
    Nonempty (E.Visit f x y) := by
  obtain ⟨j,a,ha⟩ := IndDiagram.exists_rep f x.1
  rw [project,transport_inject F ha] at same
  obtain ⟨k,g,b,eq,hb⟩ := (equivalent_from_stage_iff (Y.F ⋙ F) _ _).mp same
  have rep : Represents f x.1 k (a ≫ Y.F.map g) := by
    unfold Represents
    rw [Functor.map_comp,Category.assoc,IndDiagram.ι_naturality]
    exact ha
  have issued := (E.converts (Y.F.obj k) _ _).mpr eq
  refine ⟨⟨k,b,a ≫ Y.F.map g,rep,hb,?_⟩⟩
  rw [F.map_comp]
  exact Classical.choice issued

/-- Keep the chosen source run. At the receiver, move each actual
step far enough to obtain both its endpoint certificate and the square
relating the next leg to the previous one. -/
theorem synchronize (p : E.Run X) (path : ℕ → Term (Y.F ⋙ F))
    (same : ∀ n, Equivalent (Y.F ⋙ F)
      ((transport F f).mapTerm (project (X.F ⋙ F) (p.state n))) (path n))
    (next : ∀ n, Reduction (Y.F ⋙ F) (path n) (path (n+1))) :
    ∃ run : E.Paired f, run.left = p ∧ ∀ n, project (Y.F ⋙ F) (run.right.state n) = path n := by
  let D := Y.F ⋙ F
  let At (n : ℕ) := E.Visit f (p.state n) (path n)
  obtain ⟨start⟩ := E.first_visit (same 0)
  have extend (n : ℕ) (u : At n) :
      ∃ (v : At (n+1)) (g : u.site ⟶ v.site),
        X.F.map (p.route n) ≫ v.leg = u.leg ≫ Y.F.map g ∧
        Nonempty ((E.steps (Y.F.obj v.site)).Evidence ((D.map g).mapTerm u.term) v.term) := by
    obtain ⟨k,g,y,step,atY⟩ := (reduction_from_stage_iff D (site := u.site) u.term (path (n+1))).mp
      (by rw [u.projects]; exact next n)
    obtain ⟨m,v,b,hb,square,⟨proof⟩⟩ :=
      (E.square_iff u.rep g (p.route n) (p.state (n+1)).2 y).mpr
        (by rw [atY]; exact same (n+1))
    refine ⟨⟨m,(D.map v).mapTerm y,b,hb,(inject_along D v y).symm.trans atY,proof⟩,
      g ≫ v,square,(E.steps _).witness ?_⟩
    rw [D.map_comp]
    exact (D.map v).mapStep step
  choose more route square event using extend
  let visits : ∀ n, At n := Nat.rec (motive := At) start more
  let q : E.Run Y :=
    ⟨fun n => ⟨(visits n).site,(visits n).term⟩,fun n => route n (visits n),
      fun n => Classical.choice (event n (visits n))⟩
  exact ⟨⟨p,q,fun n => (visits n).leg,fun n => (visits n).rep,
    fun n => square n (visits n),fun n => (visits n).proof⟩,rfl,fun n => (visits n).projects⟩

theorem paired_iff (E : Witnesses F) (h : E.Lifts .outgoing f)
    (x : StageTerm (X.F ⋙ F)) (path : ℕ → Term (Y.F ⋙ F)) :
    (Equivalent (Y.F ⋙ F) ((transport F f).mapTerm (project (X.F ⋙ F) x)) (path 0) ∧
      ∀ n, Reduction (Y.F ⋙ F) (path n) (path (n+1))) ↔
    ∃ run : E.Paired f, run.left.state 0 = x ∧ ∀ n, project (Y.F ⋙ F) (run.right.state n) = path n := by
  constructor
  · rintro ⟨start,next⟩
    obtain ⟨p,initial,aligned⟩ := E.lift_stream h x path start next
    obtain ⟨r,left,right⟩ := synchronize p path aligned next
    exact ⟨r,by rw [left]; exact initial,right⟩
  · rintro ⟨r,rfl,points⟩
    obtain ⟨start,next⟩ := (execution_iff (Y.F ⋙ F) (fun i => E.steps (Y.F.obj i))
      (r.right.state 0) path).mpr ⟨r.right,rfl,points⟩
    exact ⟨by rw [← start]; exact r.aligned 0,next⟩

end Witnesses
end EventualCoverage

namespace AuthoredStages

open EventualCoverage (Witnesses)

/-- A selected emission and a witness on that very program. At
`.contraction` this is a contextual edge, at `.equivalent` a finite
layer of the conditional equations. -/
structure Stage.Replay (A : Stage) (query : Test) (x y : Pattern) where
  bound : Nat
  persists : ∀ n ≥ bound, A.Offered n A.result
  witness : A.Evidence A.result x y query

theorem Stage.replay_iff (A : Stage) (query : Test) (x y : Pattern) :
    Nonempty (A.Replay query x y) ↔ query.holds A.source x y := by
  constructor
  · exact fun ⟨e⟩ => (A.evidence_iff x y query).mpr ⟨e.witness⟩
  · intro step
    obtain ⟨t,n,seen,⟨ev⟩⟩ := (A.one_program (fun _ : Unit => x) (fun _ => y) (fun _ => query)).mp
      (fun _ => step)
    obtain rfl := A.offered_eq (seen n le_rfl)
    exact ⟨⟨n,seen,ev ()⟩⟩

def sourceProofs : Witnesses source where
  steps A := ⟨(data A).Replay .contraction,(data A).replay_iff .contraction⟩
  Conversion A := (data A).Replay .equivalent
  converts A := (data A).replay_iff .equivalent

def programProofs : Witnesses program where
  steps A := ⟨(data A).Replay .contraction,fun x y =>
    ((data A).replay_iff .contraction x y).trans ((data A).fires_iff x y).symm⟩
  Conversion A := (data A).Replay .equivalent
  converts A x y := ((data A).replay_iff .equivalent x y).trans ((data A).converts x y).symm

section
variable {X Y : IndDiagram Language}

/-- A later step out of an interpreted state can be matched after
growing both diagrams. The lifted step and endpoint conversion each
come with their own persistent emitted program. -/
abbrev Lifts (f : X.value ⟶ Y.value) := programProofs.Lifts .outgoing f

abbrev Incoming (f : X.value ⟶ Y.value) := programProofs.Lifts .incoming f

theorem lifts_iff_coversClasses (f : X.value ⟶ Y.value) :
    Lifts f ↔ (transport program f).CoversClasses :=
  programProofs.outgoing_iff f

/-- The same finite squares work before and after compilation, even
though the two ambient reductions were generated independently. -/
theorem source_coverage_iff (f : X.value ⟶ Y.value) :
    (transport source f).CoversClasses ↔ (transport program f).CoversClasses :=
  (sourceProofs.outgoing_iff f).symm.trans (lifts_iff_coversClasses f)

theorem incoming_iff (f : X.value ⟶ Y.value) :
    Incoming f ↔ LiftsPredecessors (transport program f) :=
  programProofs.incoming_iff f

theorem source_incoming_iff (f : X.value ⟶ Y.value) :
    LiftsPredecessors (transport source f) ↔ LiftsPredecessors (transport program f) :=
  (sourceProofs.incoming_iff f).symm.trans (incoming_iff f)

/-- Each kind of successor test is exact precisely under eventual lifting. -/
theorem modal_iff (f : X.value ⟶ Y.value) :
    let S := theory (system X)
    let T := theory (system Y)
    let m := transport program f
    (Lifts f ↔ ∀ (P : EquationPredicate T) x,
      semanticDiamond T P (m.mapTerm x) ↔ semanticDiamond S (m.equationMap.pullback P) x) ∧
    (Lifts f ↔ ∀ (P : EquationPredicate T) x,
      allNext (m.equationMap.pullback P) x ↔ allNext P (m.mapTerm x)) :=
  programProofs.modal_iff f

/-- The right adjoint quantifies over predecessors. Its criterion does
not assume any lifting of outgoing reductions. -/
theorem box_iff (f : X.value ⟶ Y.value) :
    let m := transport program f
    Incoming f ↔ ∀ (P : EquationPredicate (theory (system Y))) x,
      semanticBox (theory (system X)) (m.equationMap.pullback P) x ↔
        semanticBox (theory (system Y)) P (m.mapTerm x) :=
  programProofs.box_iff f

variable {f : X.value ⟶ Y.value} (h : Lifts f)
include h

theorem reach_iff (P : EquationPredicate (theory (system Y))) (x : Term (system X)) :
    let m := transport program f
    semanticReach (theory (system X)) (m.equationMap.pullback P) x ↔
      semanticReach (theory (system Y)) P (m.mapTerm x) :=
  (programProofs.covered h).reach P x

theorem must_iff (P : EquationPredicate (theory (system Y))) (x : Term (system X)) :
    let m := transport program f
    mustReach (m.equationMap.pullback P) x ↔ mustReach P (m.mapTerm x) :=
  (programProofs.covered h).must P x

theorem formula_iff {Atom : Type v} (V : Atom → EquationPredicate (theory (system Y)))
    (φ : HennessyMilner.Formula Atom Unit) (x : Term (system X)) :
    let m := transport program f
    (logic V).sat φ (m.mapTerm x) ↔ (logic fun a => m.equationMap.pullback (V a)).sat φ x :=
  (programProofs.covered h).modal V φ x

theorem observed_bisimilar_iff {Atom : Type v} (V : Atom → EquationPredicate (theory (system Y)))
    (x y : Term (system X)) :
    let m := transport program f
    (observed V).Bisimilar (m.mapTerm x) (m.mapTerm y) ↔
      (observed fun a => m.equationMap.pullback (V a)).Bisimilar x y :=
  (programProofs.covered h).observed_bisimilar V x y

theorem bisimilar_iff (x y : Term (system X)) :
    let m := transport program f
    (theory (system Y)).Bisimilar (m.mapTerm x) (m.mapTerm y) ↔ (theory (system X)).Bisimilar x y := by
  let cover := programProofs.covered h
  exact ⟨fun p => cover.project.cover.reflectsBisimilar
    ((quotientProjection (theory (system Y))).cover.preservesBisimilar p), cover.preservesBisimilar⟩

/-- A single source execution aligned throughout with the given stream.
Every visit has a route to the next stage and a contextual firing in
an actual emitted program there. Neither the stage nor the bound needs
to be uniform along the stream. -/
theorem lift_stream_with_programs (i : X.I) (x : Pattern) (path : ℕ → Term (system Y))
    (start : Equivalent (system Y) ((transport program f).mapTerm (atStage X i x)) (path 0))
    (next : ∀ n, Reduction (system Y) (path n) (path (n+1))) :
    ∃ run : Execution (system X) (fun j => programProofs.steps (X.F.obj j)),
      run.state 0 = ⟨i,x⟩ ∧ ∀ n, Equivalent (system Y)
        ((transport program f).mapTerm (project (system X) (run.state n))) (path n) :=
  programProofs.lift_stream h ⟨i,x⟩ path start next

/-- Both sides can retain their compiled executions. Each comparison
is a finite conditional conversion at the receiving visit, and the two
stage routes commute with the chosen interpretation at every step. -/
theorem paired_stream_iff (i : X.I) (x : Pattern) (path : ℕ → Term (system Y)) :
    (Equivalent (system Y) ((transport program f).mapTerm (atStage X i x)) (path 0) ∧
      ∀ n, Reduction (system Y) (path n) (path (n+1))) ↔
    ∃ run : programProofs.Paired f, run.left.state 0 = ⟨i,x⟩ ∧
      ∀ n, project (system Y) (run.right.state n) = path n :=
  programProofs.paired_iff h ⟨i,x⟩ path

end

namespace Interpretations

/-- Here the selected occurrence also retains the fresh openings and
the inner proof tree that the interpretation acts on. -/
structure Occurrence (A : Object) (x y : Pattern) where
  bound : Nat
  persists : ∀ n ≥ bound, A.stage.Offered n A.stage.result
  event : executed.events.obj A
  incident : executed.endpoints A event = (x,y)

theorem occurrence_iff (A : Object) (x y : Pattern) :
    Nonempty (Occurrence A x y) ↔ A.stage.execution.Step x y := by
  constructor
  · exact fun ⟨e⟩ => (executed.covers A x y).mp ⟨e.event,e.incident⟩
  · intro step
    obtain ⟨event,ends⟩ := (executed.covers A x y).mpr step
    obtain ⟨issued⟩ := (A.stage.replay_iff .contraction x y).mpr ((A.stage.fires_iff x y).mp step)
    exact ⟨⟨issued.bound,issued.persists,event,ends⟩⟩

def occurrences : Witnesses emitted where
  steps A := ⟨Occurrence A,occurrence_iff A⟩
  Conversion A := A.stage.Replay .equivalent
  converts A x y := (A.stage.replay_iff .equivalent x y).trans (A.stage.converts x y).symm

def originalOccurrences : Witnesses source where
  steps A := ⟨Occurrence A,fun x y => (occurrence_iff A x y).trans (A.stage.fires_iff x y)⟩
  Conversion A := A.stage.Replay .equivalent
  converts A := A.stage.replay_iff .equivalent

variable {X Y : IndDiagram Object}

abbrev Lifts (f : X.value ⟶ Y.value) := occurrences.Lifts .outgoing f

theorem lifts_iff_coversClasses (f : X.value ⟶ Y.value) :
    Lifts f ↔ (transport emitted f).CoversClasses :=
  occurrences.outgoing_iff f

theorem source_coverage_iff (f : X.value ⟶ Y.value) :
    (transport source f).CoversClasses ↔ (transport emitted f).CoversClasses :=
  (originalOccurrences.outgoing_iff f).symm.trans (lifts_iff_coversClasses f)

theorem source_incoming_iff (f : X.value ⟶ Y.value) :
    LiftsPredecessors (transport source f) ↔ LiftsPredecessors (transport emitted f) :=
  (originalOccurrences.incoming_iff f).symm.trans (occurrences.incoming_iff f)

abbrev Visits (X : IndDiagram Object) :=
  Execution (X.F ⋙ emitted) (fun i => occurrences.steps (X.F.obj i))

/-- The selected stage event itself represents the ambient firing.
No new choice of proof at the endpoints is needed. -/
noncomputable def eventAt (p : Visits X) (n : Nat) :
    (executed.realized X).steps.Evidence (project (X.F ⋙ emitted) (p.state n))
      (project (X.F ⋙ emitted) (p.state (n+1))) := by
  let e : Occurrence (X.F.obj (p.state (n+1)).1)
      (((X.F ⋙ emitted).map (p.route n)).mapTerm (p.state n).2) (p.state (n+1)).2 := p.fire n
  refine ⟨executed.atStage X _ e.event,?_⟩
  rw [executed.boundary_at,e.incident]
  exact Prod.ext (inject_along (X.F ⋙ emitted) (p.route n) (p.state n).2).symm rfl

theorem lift_stream_with_occurrences {f : X.value ⟶ Y.value} (h : Lifts f)
    (i : X.I) (x : Pattern) (path : ℕ → Term (Y.F ⋙ emitted))
    (start : Equivalent (Y.F ⋙ emitted)
      ((transport emitted f).mapTerm (inject (X.F ⋙ emitted) i x)) (path 0))
    (next : ∀ n, Reduction (Y.F ⋙ emitted) (path n) (path (n+1))) :
    ∃ run : Visits X, run.state 0 = ⟨i,x⟩ ∧ ∀ n, Equivalent (Y.F ⋙ emitted)
      ((transport emitted f).mapTerm (project (X.F ⋙ emitted) (run.state n))) (path n) :=
  occurrences.lift_stream h ⟨i,x⟩ path start next

/-- The selected occurrences in the two runs each have their own
proof trees. Only their observed states are compared by conversion. -/
theorem paired_stream_iff {f : X.value ⟶ Y.value} (h : Lifts f)
    (i : X.I) (x : Pattern) (path : ℕ → Term (Y.F ⋙ emitted)) :
    (Equivalent (Y.F ⋙ emitted) ((transport emitted f).mapTerm (inject (X.F ⋙ emitted) i x)) (path 0) ∧
      ∀ n, Reduction (Y.F ⋙ emitted) (path n) (path (n+1))) ↔
    ∃ run : occurrences.Paired f, run.left.state 0 = ⟨i,x⟩ ∧
      ∀ n, project (Y.F ⋙ emitted) (run.right.state n) = path n :=
  occurrences.paired_iff h ⟨i,x⟩ path

end Interpretations

#print axioms lifts_iff_coversClasses
#print axioms source_coverage_iff
#print axioms modal_iff
#print axioms box_iff
#print axioms paired_stream_iff
#print axioms Interpretations.eventAt
#print axioms Interpretations.paired_stream_iff

end AuthoredStages
end Mettapedia.GSLT.Compilation.Correctness
