module

public import Mettapedia.GSLT.Compilation.Correctness.DependentMaps
public import Mettapedia.GSLT.Compilation.Correctness.DependentMovementTheory

/-!
# The action of a signature map on movement

A map of signatures renames the object constants and interprets each
judgment by an open call. It therefore acts on every question that a
movement can ask, together with its context and its hypotheses. The
action commutes with substitution and with composition of maps. The
endpoints observed in an image are the images of the endpoints.

A bound name that is absent from a term is absent from its image. An
inequality needs more. A map that identifies two constants also
identifies the terms which differ only by them.

Every rule that a stage has before any declaration is preserved: chains
of steps, conversion around a step, chains of equations, assumptions and
formation. A particular map has to supply images of the declared rules.
-/

@[expose] public section
set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness

open Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation

/-- The endpoints of an observation under a map of points. -/
def PathPremises.Shape.map {X Y : Type} (g : X → Y) : Shape X → Shape Y
  | .ordinary => .ordinary
  | .step x y => .step (g x) (g y)
  | .equation x y => .equation (g x) (g y)
  | .path x y => .path (g x) (g y)

namespace DependentJudgments

open TypedEquality (RulesRenaming)
open Motion (Endpoint Goal Sequent Point)

variable {ds ts us : Signature} {n m : Nat}

namespace Templates

variable (f : Templates ds ts)

def endpoint (x : Endpoint n) : Endpoint n :=
  ⟨x.type.mapConst f.names,x.value.mapConst f.names⟩

def goal : Goal ds n → Goal ts n
  | .judgment q => .judgment (f.call q)
  | .step x y => .step (f.endpoint x) (f.endpoint y)
  | .path x y => .path (f.endpoint x) (f.endpoint y)
  | .absent x y => .absent (f.endpoint x) (f.endpoint y)
  | .equation a x y => .equation (a.mapConst f.names) (x.mapConst f.names) (y.mapConst f.names)
  | .apart a x y => .apart (a.mapConst f.names) (x.mapConst f.names) (y.mapConst f.names)

def sequent (q : Sequent ds) : Sequent ts :=
  ⟨q.depth,q.context.mapConst f.names,q.assumptions.map f.call,f.goal q.goal⟩

def point (x : Point ds) : Point ts :=
  ⟨x.depth,x.context.mapConst f.names,x.assumptions.map f.call,f.endpoint x.endpoint⟩

theorem endpoint_atSub (σ : Assignment n m) (x : Endpoint n) :
    f.endpoint (x.atSub σ) = (f.endpoint x).atSub (f.arguments σ) := by
  simp only [endpoint,Endpoint.atSub,Tm.mapConst_subst]
  rfl

theorem goal_atSub (σ : Assignment n m) (g : Goal ds n) :
    f.goal (g.atSub σ) = (f.goal g).atSub (f.arguments σ) := by
  cases g <;> simp only [goal,Goal.atSub,f.atSub,f.endpoint_atSub,Tm.mapConst_subst] <;> rfl

theorem identity_endpoint (x : Endpoint n) : (identity ds).endpoint x = x := by
  simp [endpoint,identity]

theorem identity_goal (g : Goal ds n) : (identity ds).goal g = g := by
  cases g <;> simp only [goal,identity_call,identity_endpoint] <;> simp [identity]

theorem identity_assumptions (hs : List (Call ds n)) : hs.map (identity ds).call = hs := by
  rw [show (identity ds).call (n := n) = id from funext identity_call,List.map_id]

theorem identity_sequent (q : Sequent ds) : (identity ds).sequent q = q := by
  simp only [sequent,identity_goal,identity_assumptions]
  simp [identity]

theorem identity_point (x : Point ds) : (identity ds).point x = x := by
  simp only [point,identity_endpoint,identity_assumptions]
  simp [identity]

section Composition

variable (g : Templates ts us)

theorem composite_endpoint (x : Endpoint n) :
    (f.thenMap g).endpoint x = g.endpoint (f.endpoint x) := by
  simp only [endpoint,thenMap,Tm.mapConst_mapConst]

theorem composite_goal (q : Goal ds n) : (f.thenMap g).goal q = g.goal (f.goal q) := by
  cases q <;> simp only [goal,composite,composite_endpoint] <;>
    simp only [thenMap,Tm.mapConst_mapConst]

theorem composite_assumptions (hs : List (Call ds n)) :
    hs.map (f.thenMap g).call = (hs.map f.call).map g.call := by
  rw [List.map_map]
  exact List.map_congr_left fun q _ => f.composite g q

theorem composite_sequent (q : Sequent ds) :
    (f.thenMap g).sequent q = g.sequent (f.sequent q) := by
  simp only [sequent,composite_goal,composite_assumptions]
  simp only [thenMap,Ctx.mapConst_mapConst]

theorem composite_point (x : Point ds) :
    (f.thenMap g).point x = g.point (f.point x) := by
  simp only [point,composite_endpoint,composite_assumptions]
  simp only [thenMap,Ctx.mapConst_mapConst]

end Composition

/-- The points seen in the image are the images of the points. -/
theorem observe_sequent (q : Sequent ds) :
    Motion.observe (f.sequent q) = (Motion.observe q).map f.point := by
  rcases q with ⟨_,_,_,g⟩
  cases g <;> rfl

/-! ### Tests of names and inequality -/

theorem absent_image {i : Fin n} {x : Term n} (h : Motion.absent i x) :
    Motion.absent i (x.mapConst f.names) := by
  unfold Motion.absent at h ⊢
  rw [decide_eq_true_iff] at h ⊢
  rw [← Tm.mapConst_rename,← Tm.mapConst_rename,h]

end Templates

/-- Constant renaming loses nothing when it identifies no constants. -/
theorem mapConst_injective {g : DeclName → DeclName} (one : Function.Injective g) :
    ∀ {n : Nat}, Function.Injective (Tm.mapConst g : Term n → Term n) := by
  intro n x
  induction x with
  | const c =>
    intro y same
    cases y with
    | const d => rw [one (Tm.const.inj same)]
    | _ => cases same
  | _ =>
    intro y same
    cases y <;> simp only [Tm.mapConst,Tm.var.injEq,Tm.head.injEq,Tm.pi.injEq,Tm.sigma.injEq,
      Tm.id.injEq,Tm.app.injEq,Tm.pair.injEq,Tm.lam.injEq,Tm.fst.injEq,Tm.snd.injEq,
      Tm.refl.injEq,reduceCtorEq] at same
    grind

/-! ### Formation -/

/-- A formation question about the image of a term. -/
def Check.mapConst (g : DeclName → DeclName) : Check → Check
  | .scope Γ => .scope (Γ.mapConst g)
  | .field Γ x a => .field (Γ.mapConst g) (x.mapConst g) (a.mapConst g)

theorem Valid.mapConst {e e' : Entry} {g : DeclName → DeclName}
    (constants : RulesRenaming (rules e) (rules e') g) {cs : List Check} (ok : Valid e cs) :
    Valid e' (cs.map (Check.mapConst g)) := by
  intro c mem
  obtain ⟨d,inside,rfl⟩ := List.mem_map.mp mem
  have seen := ok d inside
  cases d with
  | scope Γ =>
    simp only [Check.answer,Check.mapConst,DependentFormation.answers_iff] at seen ⊢
    exact FormationSensitive.ContextFormation.mapConst constants seen
  | field Γ x a =>
    simp only [Check.answer,Check.mapConst,DependentFormation.answers_iff] at seen ⊢
    exact ⟨FormationSensitive.ContextFormation.mapConst constants seen.context,
      FormationSensitive.Typing.mapConst constants seen.typing⟩

namespace Typed

variable {L K : Language} {f : Templates L.judgments K.judgments}

theorem assumptions (h : Typed (L := L) (K := K) f) {Γ : Context n}
    {hs : List (Call L.judgments n)}
    (ok : Valid L.entry (hs.flatMap (Call.requirements Γ))) :
    Valid K.entry ((hs.map f.call).flatMap (Call.requirements (Γ.mapConst f.names))) := by
  intro c mem
  obtain ⟨_,mapped,cmem⟩ := List.mem_flatMap.mp mem
  obtain ⟨j,old,rfl⟩ := List.mem_map.mp mapped
  exact h.requirements (fun z p => ok z (List.mem_flatMap.mpr ⟨j,old,p⟩)) _ cmem

/-- The image of a well formed question is well formed. -/
theorem sequent (h : Typed (L := L) (K := K) f) {q : Sequent L.judgments}
    (ok : Valid L.entry q.requirements) : Valid K.entry (f.sequent q).requirements := by
  rcases q with ⟨n,Γ,hs,g⟩
  obtain ⟨before,goal⟩ := List.forall_mem_append.mp ok
  refine List.forall_mem_append.mpr ⟨h.assumptions before,?_⟩
  cases g with
  | judgment q => exact h.requirements goal
  | _ => exact Valid.mapConst h.constants goal

end Typed

/-! ### The rules of movement -/

namespace Motion

open Relation (EqvGen ReflTransGen)
open PathPremises (Shape)
open Mettapedia.GSLT.LanguageDef.ModuleSource

/-- The signature of a stage, without the rules declared over it. -/
abbrev Theory.signature (T : Theory) : Language :=
  { target := [], entry := T.entry, judgments := T.judgments, instructions := [] }

/-- Closure under the rules of a stage at its well formed questions. -/
def Theory.Saturated (U : Theory) (D : Query U → Prop) : Prop :=
  ∀ q, Typed U q → Advance U D q → D q

variable {T U : Theory}

theorem observed_step {ds : Signature} {q : Sequent ds} {x y : Point ds} :
    PathPremises.step observe q = some (x,y) ↔ observe q = .step x y := by
  unfold PathPremises.step
  cases observe q <;> simp

private def pathGoal {ds : Signature} {n : Nat} : Goal ds n → Bool
  | .path .. => true
  | _ => false

private theorem written_goal {e : Entry} {guess : Suggestions} {s : Scope n}
    {out : ParametricDecode.Goal} {g : Goal ds n} (read : result e ds guess s out = some g) :
    pathGoal g = false := by
  cases out <;>
    simp only [result,comparison,bind,pure,Option.bind_eq_some_iff,Option.some.injEq] at read
  · obtain ⟨_,_,rfl⟩ := read
    rfl
  · obtain ⟨_,_,_,_,_,_,_,_,_,_,rfl⟩ := read
    rfl
  · obtain ⟨_,_,_,_,_,_,rfl⟩ := read
    rfl

private theorem not_observed {ds : Signature} {n m : Nat} {Γ : Context m}
    {hs : List (Call ds m)} {σ : Assignment n m} {g : Goal ds n} (plain : pathGoal g = false)
    (x y : Point ds) : observe ⟨m,Γ,hs,g.atSub σ⟩ ≠ .path x y := by
  cases g with
  | path => cases plain
  | _ => intro seen; cases seen

/-- Declared rules conclude judgments, equations and single steps. A path
is always assembled from its steps. -/
theorem concludes_no_path (T : Theory) {D : Query T → Prop} {q : Query T}
    (inst : InstanceAt T D q) (x y : Point T.judgments) : observe q ≠ .path x y := by
  obtain ⟨i,n,Γ,hs,σ,rfl,_⟩ := inst
  have plain : pathGoal (T.atIndex i).conclusion = false := by
    obtain ⟨e,_,_,p,_,_,ps,g,_,read,eq⟩ := written _ _ _ (T.occurred i)
    have old := written_goal read
    generalize T.atIndex i = value at eq ⊢
    generalize (T.original i).statement = decl at eq
    cases h : LocalReplies.column decl with
    | none =>
      simp [LocalReplies.adapt,h] at eq
      cases eq
      exact old
    | some c =>
      cases a : LocalReplies.domains e c with
      | none => simp [LocalReplies.adapt,h,a] at eq
      | some xs =>
        by_cases good : c.source < p.size
        · simp [LocalReplies.adapt,h,a,good] at eq
          cases eq
          exact old
        · simp [LocalReplies.adapt,h,a,good] at eq
  exact not_observed plain x y

/-- Incidence data common to a renaming and an interpretation by
open terms. A movement observes the two images of its endpoints.
A reference to a local hypothesis stays a local hypothesis. -/
structure ShapeAction (T U : Theory) where
  sequent : Query T → Query U
  point : Point T.judgments → Point U.judgments
  observe_sequent : ∀ q, observe (sequent q) = (observe q).map point
  localFact : ∀ {n} (Γ : Context n) (hs : List (Call T.judgments n)) x, x ∈ hs →
    ∃ k, ∃ (Δ : Context k) (ks : List (Call U.judgments k)), ∃ y,
      y ∈ ks ∧ sequent ⟨n,Γ,hs,.judgment x⟩ = ⟨k,Δ,ks,.judgment y⟩

namespace ShapeAction

variable (f : ShapeAction T U) (D : Query U → Prop)

theorem image_edge {x y : Point T.judgments}
    (e : PathPremises.Edge observe (fun r : Query T => D (f.sequent r)) x y) :
    PathPremises.Edge observe D (f.point x) (f.point y) := by
  obtain ⟨q,seen,ok⟩ := e
  exact ⟨f.sequent q,observed_step.mpr (by
    rw [f.observe_sequent,observed_step.mp seen]; rfl),ok⟩

theorem image_equations {x y : Point T.judgments}
    (e : EqvGen (PathConversion.equation observe (fun r : Query T => D (f.sequent r))) x y) :
    EqvGen (PathConversion.equation observe D) (f.point x) (f.point y) := by
  induction e with
  | rel a b h =>
    obtain ⟨q,seen,ok⟩ := h
    exact .rel _ _ ⟨f.sequent q,by rw [f.observe_sequent,seen]; rfl,ok⟩
  | refl => exact .refl _
  | symm _ _ _ ih => exact .symm _ _ ih
  | trans _ _ _ _ _ first second => exact .trans _ _ _ first second

private theorem asConversion {q : Query U} (ok : Typed U q) {x y : Point U.judgments}
    (seen : observe q = .equation x y)
    (chain : EqvGen (PathConversion.equation observe D) x y) : Direct U D q := by
  obtain ⟨_,_,_,g⟩ := q
  cases g with
  | equation =>
    obtain ⟨rfl,rfl⟩ := Shape.equation.inj seen
    exact .conversion _ _ _ _ _ ok chain
  | _ => cases seen

/-- Chains and conversions follow from incidence. Structural tests
and instances of the declared rules have their own conditions. -/
theorem advance_image (typed : ∀ {q}, Typed T q → Typed U (f.sequent q))
    (apart : ∀ q : Query T, Typed T q → separated q → separated (f.sequent q))
    (declared : ∀ q : Query T, Typed T q →
      InstanceAt T (fun r => D (f.sequent r)) q → Advance U D (f.sequent q))
    {q : Query T} (ok : Typed T q) (go : Advance T (fun r => D (f.sequent r)) q) :
    Advance U D (f.sequent q) := by
  have formed : Typed U (f.sequent q) := typed ok
  have straight (go : Direct T (fun r => D (f.sequent r)) q)
      (other : ∀ x y, observe q ≠ .step x y ∧ observe q ≠ .path x y) :
      Advance U D (f.sequent q) := by
    have same : Advance U D (f.sequent q) = Direct U D (f.sequent q) := by
      unfold Advance
      rw [f.observe_sequent]
      cases seen : observe q with
      | step x y => exact absurd seen (other x y).1
      | path x y => exact absurd seen (other x y).2
      | _ => rfl
    cases go with
    | source inst => exact declared _ ok inst
    | assumption Γ hs x member _ =>
      rw [same]
      obtain ⟨_,_,_,_,present,same⟩ := f.localFact Γ hs x member
      rw [same] at formed ⊢
      exact .assumption _ _ _ present formed
    | structural _ different _ =>
      rw [same]
      exact .structural _ (apart _ ok different) formed
    | conversion Γ hs a x y _ equal =>
      rw [same]
      exact asConversion D formed (by rw [f.observe_sequent]; rfl) (image_equations f D equal)
  cases seen : observe q with
  | ordinary | equation =>
    refine straight ?_ (fun x y => by rw [seen]; exact ⟨nofun,nofun⟩)
    unfold Advance at go
    rwa [seen] at go
  | path x y =>
    unfold Advance at go ⊢
    rw [seen] at go
    rw [f.observe_sequent,seen]
    exact ReflTransGen.lift f.point (fun _ _ e => image_edge f D e) _ _ go
  | step x y =>
    unfold Advance at go ⊢
    rw [seen] at go
    rw [f.observe_sequent,seen]
    obtain ⟨a,b,left,⟨r,arrow,inst⟩,right⟩ := go
    have image := declared r (opened_children T _ inst).1 inst
    unfold Advance at image
    rw [f.observe_sequent,observed_step.mp arrow] at image
    obtain ⟨c,d,before,edge,after⟩ := image
    exact ⟨c,d,.trans _ _ _ (image_equations f D left) before,edge,
      .trans _ _ _ after (image_equations f D right)⟩

theorem directed_image (p : Query T × Bool) :
    PathConversion.directed observe (f.sequent p.1,p.2) =
      (PathConversion.directed observe p).map f.point := by
  obtain ⟨q,back⟩ := p
  unfold PathConversion.directed
  dsimp only
  rw [f.observe_sequent]
  cases observe q <;> cases back <;> rfl

theorem follows_image {x z : Point T.judgments} {qs : List (Query T × Bool)}
    (h : PathPremises.follows (PathConversion.directed observe) x z qs) :
    PathPremises.follows (PathConversion.directed observe) (f.point x) (f.point z)
      (qs.map fun p => (f.sequent p.1,p.2)) := by
  induction qs generalizing x with
  | nil =>
    obtain rfl := of_decide_eq_true h
    exact decide_eq_true rfl
  | cons p qs ih =>
    rw [List.map_cons]
    unfold PathPremises.follows PathPremises.step at h ⊢
    rw [directed_image]
    cases seen : PathConversion.directed observe p with
    | step a y =>
      rw [seen] at h
      obtain ⟨same,rest⟩ := Bool.and_eq_true_iff.mp h
      obtain rfl := of_decide_eq_true same
      exact Bool.and_eq_true_iff.mpr ⟨decide_eq_true rfl,ih rest⟩
    | _ => rw [seen] at h; cases h

theorem aligned_image {q : Query T} {u : PathConversion.Use (Query T)}
    (h : PathConversion.aligned observe q u) :
    PathConversion.aligned observe (f.sequent q)
      ⟨u.left.map fun p => (f.sequent p.1,p.2),f.sequent u.center,
        u.right.map fun p => (f.sequent p.1,p.2)⟩ := by
  unfold PathConversion.aligned at h ⊢
  split at h
  · rename_i x y a b outer inner
    have outer' := observed_step.mp outer
    have inner' := observed_step.mp inner
    rw [observed_step.mpr (show observe (f.sequent q) = .step (f.point x) (f.point y) by
        rw [f.observe_sequent,outer']; rfl),
      observed_step.mpr (show observe (f.sequent u.center) = .step (f.point a) (f.point b) by
        rw [f.observe_sequent,inner']; rfl)]
    obtain ⟨left,right⟩ := Bool.and_eq_true_iff.mp h
    exact Bool.and_eq_true_iff.mpr ⟨follows_image f left,follows_image f right⟩
  · contradiction

end ShapeAction

section Transport

variable (f : Templates T.judgments U.judgments) (D : Query U → Prop)

def renameAction : ShapeAction T U where
  sequent := f.sequent
  point := f.point
  observe_sequent := f.observe_sequent
  localFact Γ hs x mem := ⟨_,Γ.mapConst f.names,hs.map f.call,f.call x,List.mem_map_of_mem mem,rfl⟩

theorem advance_image (typed : DependentJudgments.Typed (L := T.signature) (K := U.signature) f)
    (apart : ∀ q : Query T, Typed T q → separated q → separated (f.sequent q))
    (declared : ∀ q : Query T, Typed T q →
      InstanceAt T (fun r => D (f.sequent r)) q → Advance U D (f.sequent q))
    {q : Query T} (ok : Typed T q) (go : Advance T (fun r => D (f.sequent r)) q) :
    Advance U D (f.sequent q) :=
  (renameAction f).advance_image D (fun h => typed.sequent h) apart declared ok go

theorem aligned_image {q : Query T} {u : PathConversion.Use (Query T)}
    (h : PathConversion.aligned observe q u) :
    PathConversion.aligned observe (f.sequent q)
      ⟨u.left.map fun p => (f.sequent p.1,p.2),f.sequent u.center,
        u.right.map fun p => (f.sequent p.1,p.2)⟩ :=
  (renameAction f).aligned_image h

end Transport

/-! ### Paths as assumptions -/

/-- No declared rule of the stage asks for a path. -/
def Theory.NoPathPremise (T : Theory) : Prop :=
  ∀ (i : T.Index) {n : Nat} (Γ : Context n) (hs : List (Call T.judgments n))
    (σ : Assignment (T.atIndex i).size n),
    ∀ q ∈ (applyAt (T.atIndex i) Γ hs σ).obligations.children, ∀ x y, observe q ≠ .path x y

/-- Assumed paths do not compose. In a stage whose rules ask for no path,
assuming any paths proves those paths and nothing else that was not
already provable. A map which sends one step to a path therefore needs
composition of paths as a rule. -/
theorem assumed_paths (none : T.NoPathPremise) {P : Consequences.Fact T → Prop}
    (paths : ∀ p, P p → ∃ x y, observe p.val = .path x y) (q : Query T) :
    Consequences.Consequence T P q ↔ (∃ ok, P ⟨q,ok⟩) ∨ TypedDerives T q := by
  constructor
  · intro proof
    have known {r : Query T} (r_ok : (∃ ok, P ⟨r,ok⟩) ∨ TypedDerives T r)
        (other : ∀ x y, observe r ≠ .path x y) : TypedDerives T r := by
      rcases r_ok with ⟨ok,mem⟩ | done
      · obtain ⟨x,y,seen⟩ := paths _ mem
        exact absurd seen (other x y)
      · exact done
    let D : Query T → Prop := fun r => (∃ ok, P ⟨r,ok⟩) ∨ TypedDerives T r
    have edge {x y} (e : PathPremises.Edge observe D x y) :
        PathPremises.Edge observe (TypedDerives T) x y := by
      obtain ⟨r,seen,ok⟩ := e
      refine ⟨r,seen,known ok fun a b no => ?_⟩
      simp [PathPremises.step,no] at seen
    have equations {x y} (e : EqvGen (PathConversion.equation observe D) x y) :
        EqvGen (PathConversion.equation observe (TypedDerives T)) x y :=
      e.mono fun a b ⟨r,seen,ok⟩ => ⟨r,seen,known ok fun _ _ no => by simp [seen] at no⟩
    have fired {r} (inst : InstanceAt T D r) : InstanceAt T (TypedDerives T) r := by
      obtain ⟨i,n,Γ,hs,σ,rfl,ready,formed,children⟩ := inst
      exact ⟨i,n,Γ,hs,σ,rfl,ready,formed,
        fun c mem => known (children c mem) (none i Γ hs σ c mem)⟩
    have straight {r} (go : Direct T D r) : Direct T (TypedDerives T) r := by
      cases go with
      | source inst => exact .source (fired inst)
      | assumption Γ hs x mem ok => exact .assumption Γ hs x mem ok
      | structural r different ok => exact .structural r different ok
      | conversion Γ hs a x y ok equal => exact .conversion Γ hs a x y ok (equations equal)
    refine proof D (fun p mem => .inl ⟨p.property,mem⟩) (fun r ok go => .inr ?_)
    have step : Advance T (TypedDerives T) r := by
      unfold Advance at go ⊢
      cases seen : observe r with
      | ordinary | equation =>
        rw [seen] at go
        exact straight go
      | path x y =>
        rw [seen] at go
        exact ReflTransGen.mono (fun _ _ e => edge e) _ _ go
      | step x y =>
        rw [seen] at go
        obtain ⟨a,b,left,⟨s,arrow,inst⟩,right⟩ := go
        exact ⟨a,b,equations left,⟨s,arrow,fired inst⟩,equations right⟩
    exact fun E closed => closed r ok (advance_mono T (fun _ h => h E closed) step)
  · rintro (⟨ok,mem⟩ | done)
    · exact fun D available _ => available _ mem
    · exact fun D _ closed => done D closed

/-- A link of a path may be a step or may itself be a path. -/
def Theory.Link (T : Theory) (D : Query T → Prop) (x y : Point T.judgments) : Prop :=
  ∃ q, D q ∧ (observe q = .step x y ∨ observe q = .path x y)

/-- Composition of paths can be added as a rule. It changes what follows
from assumed paths, and no statement becomes provable without them. -/
theorem composition_conservative (q : Query T) :
    (∀ D : Query T → Prop, T.Saturated D →
      (∀ r x y, Typed T r → observe r = .path x y → ReflTransGen (T.Link D) x y → D r) →
        D q) ↔ TypedDerives T q := by
  refine ⟨fun h => ?_,fun h D closed _ => h D closed⟩
  refine h _ (fun r ok go E closed =>
    closed r ok (advance_mono T (fun _ h => h E closed) go)) ?_
  intro r x y ok seen chain
  refine (typed_iff T r).mpr ⟨ok,(path T seen).mpr ?_⟩
  clear seen
  induction chain with
  | refl => exact .refl
  | tail _ link ih =>
    obtain ⟨s,done,step | path'⟩ := link
    · exact ih.tail ⟨s,by simp [PathPremises.step,step],((typed_iff T s).mp done).2⟩
    · exact ih.trans ((path T path').mp ((typed_iff T s).mp done).2)

end Motion

end DependentJudgments

end Mettapedia.GSLT.Compilation.Correctness
