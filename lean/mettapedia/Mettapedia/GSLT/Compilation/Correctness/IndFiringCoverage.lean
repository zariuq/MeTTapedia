module

public import Mettapedia.GSLT.Compilation.Correctness.IndFiringHistories
public import Mettapedia.GSLT.Compilation.Correctness.AuthoredCoverage
public import Mettapedia.GSLT.Compilation.Correctness.TypedContractions
public import Mettapedia.GSLT.Core.FilteredEventComparisons

/-!
# Eventual coverage of typed firings

The endpoint comparison in a lifting square checks conversion of the actual
indices as well as equality of the objects. The latter can use an ordered
list of answers from the dependent caller. All checks refer to the common
receiving stage, which may be later than either representative.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.DependentGuardStageTransport.SharedStage.Movement

open _root_.CategoryTheory _root_.CategoryTheory.Limits
open Mettapedia.CategoryTheory (IndDiagram)
open Mettapedia.OSLF.Framework.GSLTTypeSynthesis
open Mettapedia.GSLT.IndexedOperational
open OperationalColimits (StageTerm project)
open Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation
open StructuralConversionCode (Code)
open DependentFormation.Standard (decoder)
open EventualCoverage (Witnesses)

variable {n : Nat} {A : SharedStage n}

local instance : DecidableRel Tower.rules.headEq :=
  fun x y => LevelTower.instDecidableHeadEq x y

/-- The caller and its replies are replayed before the conversion search
can consult them. In particular a change of environment can invalidate
the packet even if the two displayed terms have not changed. -/
structure ConversionPacket (A : SharedStage n) where
  context : A.reading.ScopeEvidence A.caller
  replies : List A.reading.Reply
  indices : Code Tower.Head decoder.Code n

def ConversionPacket.objects (p : ConversionPacket A) (x y : A.State) :=
  ResolvedSteps.conversion A.reading.entry.literals A.program.reading
    (RelationReads.extend A.env (p.replies.map (·.use))) x.term y.term

def ConversionPacket.verify (p : ConversionPacket A) (x y : A.State) (k : Nat) : Bool :=
  A.reading.submitted A.caller p.context && p.replies.all (A.reading.approved A.caller) &&
    decide (x.sort = y.sort) &&
    p.indices.check Tower.rules.headEq decoder.decode x.ty y.ty && (p.objects x y).run k

theorem ConversionPacket.sound {p : ConversionPacket A} {x y : A.State} {k : Nat}
    (h : p.verify x y k) : A.Equiv x y := by
  simp only [verify,Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨_,approved⟩,shape⟩,code⟩,compared⟩ := h
  refine ⟨shape,Code.check_sound (headEq := Tower.rules.headEq) decoder code,
    p.replies.map (·.use),(A.reading.batch A.caller _).mp ⟨p.replies,rfl,approved⟩,?_⟩
  exact (p.objects x y).sound k compared

/-- One packet suffices at every sufficiently large bound. Its two
evidence sources are a checked scoped conversion and an authorized
finite collection of premise replies. -/
theorem packet_iff (x y : A.State) :
    A.Equiv x y ↔ ∃ p : ConversionPacket A, ∃ k, ∀ m ≥ k, p.verify x y m := by
  constructor
  · rintro ⟨shape,conv,uses,authorized,eq⟩
    obtain ⟨code,checked⟩ := (Code.conversion_iff_checked
      (headEq := Tower.rules.headEq) decoder).mp conv
    obtain ⟨ctx,ready⟩ := (A.reading.submitted_iff A.caller).mpr A.ready
    obtain ⟨rs,rfl,approved⟩ := (A.reading.batch A.caller uses).mpr authorized
    let p : ConversionPacket A := ⟨ctx,rs,code⟩
    obtain ⟨k,later⟩ := (p.objects x y).complete eq
    refine ⟨p,k,fun m le => ?_⟩
    simp only [ConversionPacket.verify,p,shape,decide_true,checked,Bool.true_and,ready,approved]
    exact later m le
  · rintro ⟨p,k,later⟩
    exact ConversionPacket.sound (later k le_rfl)

structure CheckedConversion (x y : A.State) where
  packet : ConversionPacket A
  bound : Nat
  verified : ∀ k ≥ bound, packet.verify x y k

theorem conversion_iff (x y : A.State) : Nonempty (CheckedConversion x y) ↔ A.Equiv x y := by
  rw [packet_iff]
  exact ⟨fun ⟨p⟩ => ⟨p.packet,p.bound,p.verified⟩,fun ⟨p,k,h⟩ => ⟨⟨p,k,h⟩⟩⟩

/-- Check both boundaries and recover the same central firing at a
finite search rank. The middle evidence retains order and repetitions. -/
theorem finite_evidence (m : Movement A) (hint : DependentJudgments.Objects.Advice) :
    ∃ (first last : ConversionPacket A) (bound : Nat),
      (∃ k ≤ bound, m.firing.fields ∈ Firing.discover m.firing.source m.firing.target hint k) ∧
      ∀ k ≥ bound, first.verify m.source m.firing.source k ∧
        last.verify m.firing.target m.target k := by
  obtain ⟨a,i,ha⟩ := (packet_iff ..).mp m.before
  obtain ⟨b,j,hb⟩ := (packet_iff ..).mp m.after
  obtain ⟨r,found⟩ := m.firing.issued_at hint
  exact ⟨a,b,max r (max i j),⟨r,by omega,found⟩,fun k h => ⟨ha k (by omega),hb k (by omega)⟩⟩

noncomputable section

def witnesses (n : Nat) : Witnesses (sharedOperational n) where
  steps := evidence
  Conversion _ := CheckedConversion
  converts _ := conversion_iff

variable {X Y : IndDiagram (SharedStage n)} (f : X.value ⟶ Y.value)

/-- A receiver may first move to a later stage. The source can answer
thereafter, with commuting representatives and a checked conversion. -/
abbrev Outgoing := (witnesses n).Lifts .outgoing f
abbrev Incoming := (witnesses n).Lifts .incoming f

def viewed (e : Movement A) (d : EventualCoverage.Direction) :=
  d.read Prod.mk e.source e.target

theorem viewed_iff (d : EventualCoverage.Direction) (x y : A.State) :
    Nonempty (d.read (evidence A).Evidence x y) ↔
      ∃ e : Movement A, e.viewed d = (x,y) := by
  cases d
  · exact nonempty_subtype ..
  · constructor
    · rintro ⟨⟨e,h⟩⟩
      exact ⟨e,congrArg Prod.swap h⟩
    · rintro ⟨e,h⟩
      exact ⟨⟨e,congrArg Prod.swap h⟩⟩

/-- One may fix the representatives of an ind-morphism in advance.
For each movement at a later target it suffices to find a source
movement and a finite conversion at a commuting square. The two
movements can have different witnesses and different intermediate terms. -/
theorem by_legs (a : IndDiagram.Family X Y) (d : EventualCoverage.Direction) :
    (witnesses n).Lifts d a.hom ↔
    ∀ (i : X.I) (x : (X.F.obj i).State) {k : Y.I} (g : a.stage i ⟶ k)
      (m : Movement (Y.F.obj k)),
      (m.viewed d).1 = (Y.F.map g).mapState ((a.leg i).mapState x) →
      ∃ (l : X.I) (u : i ⟶ l) (q : Movement (X.F.obj l)),
        (q.viewed d).1 = (X.F.map u).mapState x ∧
        ∃ (j : Y.I) (v : k ⟶ j) (b : X.F.obj l ⟶ Y.F.obj j),
          IndDiagram.Represents a.hom l j b ∧ X.F.map u ≫ b = a.leg i ≫ Y.F.map (g ≫ v) ∧
          ∃ (p : ConversionPacket (Y.F.obj j)) (rank : Nat),
            p.verify (b.mapState (q.viewed d).2) ((Y.F.map v).mapState (m.viewed d).2) rank := by
  rw [(witnesses n).family_iff d a]
  constructor
  · intro lift i x k g m near
    obtain ⟨l,u,z,ran,j,v,b,rep,square,⟨cert⟩⟩ :=
      lift i x g (m.viewed d).2 ((viewed_iff d _ _).mpr ⟨m,Prod.ext near rfl⟩)
    obtain ⟨q,h⟩ := (viewed_iff d _ _).mp ran
    refine ⟨l,u,q,congrArg Prod.fst h,j,v,b,rep,square,cert.packet,cert.bound,?_⟩
    rw [congrArg Prod.snd h]
    exact cert.verified _ le_rfl
  · intro lift i x k g y ran
    obtain ⟨m,h⟩ := (viewed_iff d _ _).mp ran
    obtain ⟨l,u,q,near,j,v,b,rep,square,p,r,ok⟩ := lift i x g m (congrArg Prod.fst h)
    refine ⟨l,u,(q.viewed d).2,(viewed_iff d _ _).mpr ⟨q,Prod.ext near rfl⟩,
      j,v,b,rep,square,?_⟩
    rw [congrArg Prod.snd h] at ok
    exact (conversion_iff ..).mpr (ConversionPacket.sound ok)

/-- The two inequalities needing no lift have opposite variance. -/
theorem forward (P : EquationPredicate (indAmbient Y)) (x : (indAmbient X).Term) :
    let m := indCarry f
    (semanticDiamond (indAmbient X) (m.equationMap.pullback P) x →
      semanticDiamond (indAmbient Y) P (m.mapTerm x)) ∧
    (semanticReach (indAmbient X) (m.equationMap.pullback P) x →
      semanticReach (indAmbient Y) P (m.mapTerm x)) ∧
    (allNext P (m.mapTerm x) → allNext (m.equationMap.pullback P) x) ∧
    (semanticBox (indAmbient Y) P (m.mapTerm x) →
      semanticBox (indAmbient X) (m.equationMap.pullback P) x) := by
  let m := indCarry f
  refine ⟨m.preserves_semanticDiamond P x,m.may P x,m.allNext_of_map P x,?_⟩
  intro given
  exact (gsltBox_spec ..).mpr fun _ step => (gsltBox_spec ..).mp given _ (m.mapStep step)

/-- The two successor tests each detect eventual outgoing coverage.
The right adjoint of the diamond detects incoming coverage instead. -/
theorem modal_iff :
    let m := indCarry f
    (Outgoing f ↔ ∀ (P : EquationPredicate (indAmbient Y)) x,
      semanticDiamond (indAmbient Y) P (m.mapTerm x) ↔
        semanticDiamond (indAmbient X) (m.equationMap.pullback P) x) ∧
    (Outgoing f ↔ ∀ (P : EquationPredicate (indAmbient Y)) x,
      allNext (m.equationMap.pullback P) x ↔ allNext P (m.mapTerm x)) ∧
    (Incoming f ↔ ∀ (P : EquationPredicate (indAmbient Y)) x,
      semanticBox (indAmbient X) (m.equationMap.pullback P) x ↔
        semanticBox (indAmbient Y) P (m.mapTerm x)) :=
  ⟨((witnesses n).modal_iff f).1,((witnesses n).modal_iff f).2,(witnesses n).box_iff f⟩

variable {f}

theorem eventual (h : Outgoing f) (P : EquationPredicate (indAmbient Y))
    (x : (indAmbient X).Term) :
    let m := indCarry f
    (semanticReach (indAmbient X) (m.equationMap.pullback P) x ↔
      semanticReach (indAmbient Y) P (m.mapTerm x)) ∧
    (mustReach (m.equationMap.pullback P) x ↔ mustReach P (m.mapTerm x)) :=
  ⟨((witnesses n).covered h).reach P x,((witnesses n).covered h).must P x⟩

/-- A lift preserves the branching tests as well as finite reachability. -/
theorem branching (h : Outgoing f) {Atom : Type*} (V : Atom → EquationPredicate (indAmbient Y))
    (x y : (indAmbient X).Term) :
    let m := indCarry f
    (observed V).Bisimilar (m.mapTerm x) (m.mapTerm y) ↔
      (observed fun a => m.equationMap.pullback (V a)).Bisimilar x y :=
  ((witnesses n).covered h).observed_bisimilar V x y

/-- The lifted and receiving streams have actual movements on both sides.
Each alignment contains its own checked conversion packet. -/
theorem paired_stream (h : Outgoing f) (s : StageTerm (X.F ⋙ sharedOperational n))
    (path : ℕ → (indAmbient Y).Term) :
    ((indAmbient Y).Equiv ((indCarry f).mapTerm (project (X.F ⋙ sharedOperational n) s)) (path 0) ∧
      ∀ k, (indAmbient Y).Step (path k) (path (k+1))) ↔
    ∃ run : (witnesses n).Paired f, run.left.state 0 = s ∧
      ∀ k, project (Y.F ⋙ sharedOperational n) (run.right.state k) = path k :=
  (witnesses n).paired_iff h s path

/-- No individual structure arrow is required to cover the next stage. -/
theorem cofinal_coverage (X : IndDiagram (SharedStage n)) {J : Type} [SmallCategory J]
    [IsFiltered J] (p : J ⥤ X.I) [p.Final] :
    Outgoing (X.reindexIso p).hom ∧ Incoming (X.reindexIso p).hom ∧
      Outgoing (X.reindexIso p).inv ∧ Incoming (X.reindexIso p).inv :=
  ⟨(witnesses n).lifts_iso .outgoing _,(witnesses n).lifts_iso .incoming _,
    (witnesses n).lifts_iso .outgoing (X.reindexIso p).symm,
    (witnesses n).lifts_iso .incoming (X.reindexIso p).symm⟩

#print axioms packet_iff
#print axioms finite_evidence
#print axioms by_legs
#print axioms forward
#print axioms modal_iff
#print axioms eventual
#print axioms branching
#print axioms paired_stream
#print axioms cofinal_coverage

end

end Mettapedia.GSLT.Compilation.Correctness.DependentGuardStageTransport.SharedStage.Movement

namespace Mettapedia.GSLT.Compilation.Correctness.DependentGuardStageTransport.SharedStage

open _root_.CategoryTheory
open Mettapedia.CategoryTheory (IndDiagram)
open Mettapedia.OSLF.MeTTaIL Syntax ReferenceStep
open Mettapedia.GSLT.IndexedOperational
open DependentJudgments.Objects (Advice)
open ResolvedCollections (Visit)

variable {n : Nat} {A : SharedStage n}

/-! ## Exact proof observations on a shared table -/

namespace Firing

open TypedFirings (compile)
open TypedFirings.Contraction (Valid Observed)

/-- Fix the endpoints, whole recursive witness and every chosen declaration. -/
def IssuedOn (x y : A.State) (w : Fields A) (rows : A.Rows) :=
  ∃ (i : A.program.Visit) (rest : List A.program.Visit),
    (i :: rest).map Visit.offer = w.2.1 ∧
    Observed (compile A.env A.program.sites) A.judge i
      (.request A.callerTypes.reverse x.sort x.term)
      (.answer y.sort w.1 y.term (i :: rest)) rows

theorem issuedOn_iff (x y : A.State) (w : Fields A) :
    (∃ d : Firing A, d.source = x ∧ d.target = y ∧ d.fields = w) ↔
    ∃ rows, A.Supplied w.2.2 rows ∧ IssuedOn x y w rows := by
  constructor
  · rintro ⟨d,rfl,rfl,rfl⟩
    obtain ⟨v,used,ran⟩ := d.issued
    have approved := (A.reading.batch A.caller d.support).mp ⟨v.answers,used,v.approved⟩
    cases order : d.visits with
    | nil => exact (TypedFirings.Contraction.has_site ran order).elim
    | cons i rest =>
      rw [order] at ran
      obtain ⟨rows,valid,fired⟩ := TypedFirings.Contraction.fires_iff.mp ran
      exact ⟨rows,⟨approved,by
        change ∀ q ∈ rows, Valid (compile (RelationReads.extend A.env d.support) _) _ q
        rw [← used]
        exact valid⟩,i,rest,congrArg (List.map Visit.offer) order.symm,fired⟩
  · rintro ⟨rows,⟨approved,valid⟩,i,rest,where_,fired⟩
    obtain ⟨ctx,checked⟩ := (A.reading.submitted_iff A.caller).mpr A.ready
    obtain ⟨ps,same,good⟩ := (A.reading.batch A.caller _).mpr approved
    rw [← same] at valid
    exact ⟨⟨x,y,w.1,i :: rest,w.2.2,⟨ctx,checked,ps,good⟩,same,
      TypedFirings.Contraction.fires_iff.mpr ⟨rows,valid,fired⟩⟩,rfl,rfl,
      Prod.ext rfl (Prod.ext where_ rfl)⟩

universe u
variable {E : Type u}

/-- Every request can already run on a block justified by its own supplied
answers. This prevents a different request from authorizing a missing
premise. Each selected firing still runs on the whole table. -/
def Joint (x y : E → A.State) (w : E → Fields A) :=
  ∃ (v : A.reading.Supply A.caller) (es : List E) (tables : E → A.Rows),
    es.Nodup ∧ (∀ e, e ∈ es) ∧ v.answers.map (·.use) = es.flatMap (fun e => (w e).2.2) ∧
    A.Supplied (v.answers.map (·.use)) (es.flatMap tables) ∧
    ∀ e, A.Supplied (w e).2.2 (tables e) ∧ IssuedOn (x e) (y e) (w e) (tables e) ∧
      IssuedOn (x e) (y e) (w e) (es.flatMap tables)

theorem joint_iff [Finite E] (x y : E → A.State) (w : E → Fields A) (hint : Advice) :
    Joint x y w ↔
      ∃ bound, ∀ e, ∃ k ≤ bound, w e ∈ discover (x e) (y e) hint k := by
  classical
  let _ := Fintype.ofFinite E
  constructor
  · rintro ⟨_,_,tables,_,_,_,_,runs⟩
    have each (e : E) : ∃ k, w e ∈ discover (x e) (y e) hint k := by
      obtain ⟨supplied,fired,_⟩ := runs e
      exact (discover_iff ..).mpr ((issuedOn_iff ..).mpr ⟨tables e,supplied,fired⟩)
    choose levels found using each
    exact ⟨Finset.univ.sup levels,fun e =>
      ⟨_,Finset.le_sup (f := levels) (Finset.mem_univ e),found e⟩⟩
  · rintro ⟨_,all⟩
    have each (e : E) : ∃ rows, A.Supplied (w e).2.2 rows ∧ IssuedOn (x e) (y e) (w e) rows := by
      obtain ⟨k,_,seen⟩ := all e
      exact (issuedOn_iff ..).mp ((discover_iff _ _ hint _).mp ⟨k,seen⟩)
    choose tables supplied run using each
    obtain ⟨v,es,nodup,contains,order,valid⟩ := A.merge supplied
    refine ⟨v,es,tables,nodup,contains,order,valid,fun e => ⟨supplied e,run e,?_⟩⟩
    obtain ⟨i,rest,sites,hit⟩ := run e
    have inc : tables e ⊆ es.flatMap tables :=
      fun {_} h => List.mem_flatMap.mpr ⟨e,contains e,h⟩
    exact ⟨i,rest,sites,TypedFirings.Contraction.monotone inc hit⟩

/-- No amount of additional table data can repair an unapproved
entry in a request's own support. -/
theorem refused {x y : E → A.State} {w : E → Fields A} (e : E)
    {u : RelationReads.Use} (mentioned : u ∈ (w e).2.2)
    (invalid : ¬ A.reading.grant A.caller u) : ¬ Joint x y w := by
  rintro ⟨_,_,_,_,_,_,_,runs⟩
  exact invalid ((runs e).1.1 u mentioned)

#print axioms issuedOn_iff
#print axioms joint_iff
#print axioms refused

end Firing

namespace Movement

open EventSpan

universe u v
variable {E : Type u} [Finite E]

/-- At one stage the two boundary conversions are checked for every
event. The middle proofs share a table. A common upper bound on the
search ranks and both checks can depend on that stage. -/
def Replayed (d : E → Movement A) (hint : Advice) :=
  Firing.Joint (fun e => (d e).firing.source) (fun e => (d e).firing.target)
    (fun e => (d e).firing.fields) ∧
  ∃ (begins finishes : E → ConversionPacket A) (bound : ℕ), ∀ e,
    let a := d e
    (∃ k ≤ bound, a.firing.fields ∈ Firing.discover a.firing.source a.firing.target hint k) ∧
    ∀ k ≥ bound, (begins e).verify a.source a.firing.source k ∧
      (finishes e).verify a.firing.target a.target k

theorem replayed (d : E → Movement A) (hint : Advice) : Replayed d hint := by
  classical
  let _ := Fintype.ofFinite E
  choose first last bounds found verified using fun e => finite_evidence (d e) hint
  let b := Finset.univ.sup bounds
  have within (e : E) : bounds e ≤ b := Finset.le_sup (f := bounds) (Finset.mem_univ e)
  have hits (e : E) : ∃ k ≤ b, (d e).firing.fields ∈
      Firing.discover (d e).firing.source (d e).firing.target hint k := by
    obtain ⟨k,le,yes⟩ := found e
    exact ⟨k,le.trans (within e),yes⟩
  exact ⟨(Firing.joint_iff _ _ _ hint).mpr ⟨b,hits⟩,first,last,b,fun e =>
    ⟨hits e,fun k le => verified e k ((within e).trans le)⟩⟩

noncomputable section

variable {X Y : IndDiagram (SharedStage n)} {L : Type v} [Finite L]

/-- Transport actual proofs along arbitrary representatives. All chosen
squares commute and every test of identity or endpoint incidence in the
receiving colimit is exact from one stage onward. At each such stage the
corresponding native firings can use one table. This says nothing about
reflecting identities lost by the original language translation. -/
theorem receive {I H : Type*} [Fintype H] (atSite : I → X.I) (origin : E → I)
    (events : ∀ e, Movement (X.F.obj (atSite (origin e))))
    (target : H → Y.I) (whereAt : I → H)
    (action : ∀ i, X.F.obj (atSite i) ⟶ Y.F.obj (target (whereAt i)))
    (f : X.value ⟶ Y.value)
    (rep : ∀ i, IndDiagram.Represents f (atSite i) (target (whereAt i)) (action i))
    (links : List (Σ i j : I, atSite i ⟶ atSite j))
    (others : List (Σ i j : H, target i ⟶ target j))
    (p r : L → E) (query : L → Test) (hint : Advice) :
    ∃ k, ∃ legs : ∀ i, target i ⟶ k, (∀ d ∈ others, d.2.2 ≫ legs d.2.1 = legs d.1) ∧
      (∀ d ∈ links, X.F.map d.2.2 ≫ action d.2.1 ≫ Y.F.map (legs (whereAt d.2.1)) =
        action d.1 ≫ Y.F.map (legs (whereAt d.1))) ∧
      ∀ l, ∀ h : k ⟶ l,
        let reached : E → Movement (Y.F.obj l) := fun e => (events e).map
          (action (origin e) ≫ Y.F.map (legs (whereAt (origin e)) ≫ h))
        let actual := fun e => (span n).carry f ((span n).atStage X _ (events e))
        (∀ e, (span n).atStage Y l (reached e) = actual e) ∧
          (∀ i, (query i).holds (span n) (actual (p i)) (actual (r i)) ↔
            (query i).here (span n) (reached (p i)) (reached (r i))) ∧
          Replayed reached hint := by
  obtain ⟨k,legs,comm,squares,seen⟩ := (span n).receive atSite origin events
    target whereAt action f rep links others p r query
  refine ⟨k,legs,comm,squares,fun l h => ?_⟩
  exact ⟨(seen l h).1,(seen l h).2,replayed _ _⟩

/-- No representations of stages or of the ind-morphism have to be
provided. One choice works simultaneously for the whole family, even
when several edges name the same event. -/
theorem realize (f : X.value ⟶ Y.value) (events : E → (span n).Event X)
    (p r : L → E) (query : L → Test) (hint : Advice) :
    ∃ (j : Y.I) (ds : E → Movement (Y.F.obj j)),
      (∀ e, (span n).atStage Y j (ds e) = (span n).carry f (events e)) ∧
      (∀ i, (query i).holds (span n) ((span n).carry f (events (p i)))
          ((span n).carry f (events (r i))) ↔
        (query i).here (span n) (ds (p i)) (ds (r i))) ∧ Replayed ds hint := by
  classical
  let _ := Fintype.ofFinite E
  choose source d atSource using fun e => (span n).representative X (events e)
  choose target action rep using fun e => IndDiagram.exists_rep f (source e)
  obtain ⟨j,legs,_,_,all⟩ :=
    receive source id d target id action f rep [] [] p r query hint
  obtain ⟨here,tests,ran⟩ := all j (𝟙 j)
  simp only [id_eq, atSource] at here tests ran
  exact ⟨j,fun e => (d e).map (action e ≫ Y.F.map (legs e ≫ 𝟙 j)),here,tests,ran⟩

end
#print axioms realize
#print axioms replayed
#print axioms receive

end Movement

end Mettapedia.GSLT.Compilation.Correctness.DependentGuardStageTransport.SharedStage
