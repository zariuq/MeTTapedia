module

public import Mettapedia.GSLT.Compilation.Correctness.Interpretations.Stages
public import Mettapedia.GSLT.Core.InferenceColimits
public import Mettapedia.GSLT.Core.OperationalColimitGraphs
public import Mettapedia.GSLT.Core.OperationalPathColimits
public import Mettapedia.GSLT.Meredith.GSLT
public import Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.FormationSensitiveConstantInterpretation
import all Init.Prelude
import all Init.Data.String.Basic
import all Init.Data.List.Basic
import all Init.Data.Repr
import all Mettapedia.GSLT.Compilation.Correctness.DependentPrograms
import all Mettapedia.GSLT.LanguageDef.ModuleSource.LbnfDecode

/-!
# Interpretations that send a step to a path

One step of a stage may correspond to several steps of another, as when a
call becomes an admission followed by a release. It may also correspond to
none. This module says when a map of signatures sends each provable
statement to a true one, where the image of a step may be a path.

A provable path need not be a chain of steps modulo equations, because the
sorts at its ends may be written differently from those along the chain.
Paths are therefore read as composites of provable paths. A narrower reading
asks for at least one step, with the sort changing at most once, and at a
step. Such a run also passes through a position where a step is allowed, if
the part there can be exchanged for any other term of its sort.

The conditions on a map concern its declared rules, positions, providers,
displays and constructor fields. They are equivalent to the conclusion.
Chains, conversions, assumptions and formation need no condition. For a
diagram of such maps, finitely many statements are true in the family
exactly when one stage settles all of them.
-/

@[expose] public section
set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness

open Relation (EqvGen ReflTransGen)
open PathPremises (Shape Edge)

namespace DependentJudgments.Motion

open Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation

theorem path_points {T : Theory} {q : Query T} {x y : Point T.judgments}
    (seen : observe q = .path x y) : Typed T q ↔ AtPoint T x ∧ AtPoint T y := by
  rcases q with ⟨_,Γ,hs,g⟩
  cases g with
  | path =>
    obtain ⟨rfl,rfl⟩ := Shape.path.inj seen
    simp only [AtPoint,Typed,Sequent.requirements,Goal.requirements,Valid,List.mem_append,
      or_imp,forall_and]
    tauto
  | _ => cases seen

namespace Display

variable {T : Theory} {n : Nat}

theorem compare_same (k : Nat) (x : Term n) : (compare T (k+1) x x).isSome := by
  rw [compare]
  simp

theorem compare_computed (k : Nat) {x y : Term n} (h : agreesAt (k+1) x y) :
    (compare T (k+1) x y).isSome := by
  rw [compare]
  split <;> rfl

theorem compared_same (k : Nat) (x : Term n) : (compared T (k+1) x x).isSome :=
  direct (compare_same k x)

theorem compared_computed (k : Nat) {x y : Term n} (h : agreesAt (k+1) x y) :
    (compared T (k+1) x y).isSome :=
  direct (compare_computed k h)

theorem agrees_iff {fuel : Nat} {Γ Δ : Context n} {hs ks : List (Call T.judgments n)}
    {g h : Goal T.judgments n} :
    agrees T fuel ⟨n,Γ,hs,g⟩ ⟨n,Δ,ks,h⟩ ↔ Γ = Δ ∧ (∀ a, a ∈ hs ↔ a ∈ ks) ∧
      ∃ ps, fields g h = some ps ∧ ∀ p ∈ ps, (compared T fuel p.1 p.2).isSome := by
  simp only [agrees,dite_true,Bool.and_eq_true,decide_eq_true_eq,sameFacts_iff,Option.any_eq_true,
    List.all_eq_true,and_assoc]
  constructor
  · rintro ⟨same,facts,ps,seen,all⟩
    cases same
    exact ⟨rfl,facts,ps,seen,all⟩
  · rintro ⟨rfl,facts,ps,seen,all⟩
    exact ⟨rfl,facts,ps,seen,all⟩

/-- Only a step question displays a step question. -/
theorem shows_step {fuel : Nat} {r q : Query T} {x y : Point T.judgments}
    (ok : agrees T fuel r q) (seen : observe q = .step x y) : ∃ u v, observe r = .step u v := by
  rcases r with ⟨n,Γ,hs,g⟩
  obtain ⟨h,ks,ps,rfl,_,written,_⟩ := agrees_sound T ok
  cases g with
  | step u v => exact ⟨_,_,rfl⟩
  | _ => cases h with
    | step => simp [fields] at written
    | _ => cases seen

/-- Only a path question displays a path question. -/
theorem shows_path {fuel : Nat} {r q : Query T} {x y : Point T.judgments}
    (ok : agrees T fuel r q) (seen : observe q = .path x y) : ∃ u v, observe r = .path u v := by
  rcases r with ⟨n,Γ,hs,g⟩
  obtain ⟨h,ks,ps,rfl,_,written,_⟩ := agrees_sound T ok
  cases g with
  | path u v => exact ⟨_,_,rfl⟩
  | _ => cases h with
    | path => simp [fields] at written
    | _ => cases seen

end Display
end DependentJudgments.Motion

namespace IndCompiler.Contextual.Program

open DependentJudgments
open Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation
open Motion (Query observe InstanceAt Advance Direct)

/-! ### Provable statements -/

section Provable

variable {P : Program}

/-- A rule of movement whose premises are provable has a provable conclusion. -/
theorem closed_by_rule {x : P.Claim}
    (go : Advance P.root (fun r => ∃ ok, P.closed ⟨r,ok⟩) x.val) : P.closed x :=
  fun D none close permit => close _ x.property
    (Motion.advance_mono P.root (fun _ ⟨_,proof⟩ => proof D none close permit) go)

/-- An instance of a declared rule with provable premises is provable. -/
theorem closed_by_instance {x : P.Claim}
    (inst : InstanceAt P.root (fun r => ∃ ok, P.closed ⟨r,ok⟩) x.val) : P.closed x := by
  have go := instance_image (f := Templates.identity P.root.judgments)
    (by rwa [Templates.identity_sequent]) (Motion.concludes_no_path P.root inst)
  rw [Templates.identity_sequent] at go
  exact closed_by_rule go

/-- A granted use of a context, a provider, a display or a field is provable
when its premises are. -/
theorem closed_by_use {x : P.Claim} {use : P.Use} (granted : P.grants x use)
    (available : ∀ y ∈ P.premises use, P.closed y) : P.closed x :=
  fun D none close permit => permit x use granted
    fun y mem => available y mem D none close permit

/-- Inequalities and absent names are provable as they stand. -/
theorem closed_of_separated {P : Program} {q : P.Claim} (apart : Motion.separated q.val) :
    P.closed q := by
  have seen : observe q.val = .ordinary := by
    rcases q with ⟨⟨n,Γ,hs,g⟩,_⟩
    cases g <;> first | rfl | cases apart
  refine closed_by_rule ?_
  unfold Advance
  rw [seen]
  exact .structural _ apart q.property

/-- Induction on a proof without assumptions. The premises of each rule
are provable and have the property. -/
theorem closed_induction {M : P.Claim → Prop}
    (rule : ∀ x : P.Claim,
      Advance P.root (fun r => ∃ ok, P.closed ⟨r,ok⟩ ∧ M ⟨r,ok⟩) x.val → M x)
    (extra : ∀ x use, P.grants x use → (∀ y ∈ P.premises use, P.closed y ∧ M y) → M x)
    {x : P.Claim} (proof : P.closed x) : M x := by
  suffices ∃ ok, P.closed ⟨x.val,ok⟩ ∧ M ⟨x.val,ok⟩ from this.choose_spec.2
  refine proof (fun r => ∃ ok, P.closed ⟨r,ok⟩ ∧ M ⟨r,ok⟩) nofun ?_ ?_
  · intro r ok go
    exact ⟨ok,closed_by_rule (Motion.advance_mono P.root (fun _ ⟨ok,h,_⟩ => ⟨ok,h⟩) go),
      rule ⟨r,ok⟩ go⟩
  · intro r use granted available
    have ready : ∀ y ∈ P.premises use, P.closed y ∧ M y :=
      fun y mem => (available y mem).choose_spec
    exact ⟨r.property,closed_by_use granted fun y mem => (ready y mem).1,extra r use granted ready⟩

theorem display_iff {q r : P.Claim} {fuel : Nat} :
    P.grants q (.inr (.inr (.inl fuel,r))) ↔ Motion.Display.agrees P.root fuel r.val q.val := by
  simp [grants,allows]

/-- One question displays another. The assumptions may be listed differently,
and each sort and value may be written as another term that computes to it. -/
def Shows (r q : P.Claim) : Prop := ∃ fuel, Motion.Display.agrees P.root fuel r.val q.val

theorem closed_of_shows {r q : P.Claim} (shown : Shows r q) (proof : P.closed r) : P.closed q := by
  obtain ⟨fuel,ok⟩ := shown
  exact closed_by_use (display_iff.mpr ok) fun y mem => List.mem_singleton.mp mem ▸ proof

/-- Contexts, providers and constructor fields never conclude a path. -/
theorem path_use {q : P.Claim} {use : P.Use} {x y : Motion.Point P.root.judgments}
    (seen : observe q.val = .path x y) (granted : P.grants q use) :
    (∃ law, use = .inr (.inl (.inl law))) ∨ ∃ fuel r, use = .inr (.inr (.inl fuel,r)) := by
  rcases q with ⟨⟨n,Γ,hs,g⟩,ok⟩
  cases g with
  | path a b =>
    rcases use with ⟨k,center,before,inner,after⟩ | (law | ⟨i,j,ps⟩) | ⟨fuel | i,r⟩
    · obtain ⟨child,shape⟩ := Bool.and_eq_true_iff.mp granted
      dsimp only at shape
      split at shape
      · obtain rfl := of_decide_eq_true shape
        have child := of_decide_eq_true child
        rcases k with j | j
        · obtain ⟨_,_,_,_,_,_,bad⟩ := P.at_position child
          simp [Port.child] at bad
        · obtain ⟨s,_,bad⟩ := Option.bind_eq_some_iff.mp child
          simp [Service.child] at bad
      · simp [PathConversion.aligned,PathPremises.step,Motion.observe] at shape
    · exact .inl ⟨law,rfl⟩
    · obtain ⟨s,_,bad⟩ := (P.provider_iff .modulo _ i j ps).mp granted
      unfold Service.supports Service.picks at bad
      split at bad
      · contradiction
      · split at bad
        · contradiction
        · simp at bad
    · exact .inr ⟨fuel,r,rfl⟩
    · obtain ⟨_,_,bad⟩ := (P.congruence_iff .modulo _ r i).mp granted
      simp [equationContext] at bad
  | _ => cases seen

/-- The end of a chain of provable steps is formed when its start is. -/
theorem chain_states {D : Query P.root → Prop} (known : ∀ r, D r → ∃ ok, P.closed ⟨r,ok⟩)
    {a b : Motion.Point P.root.judgments} (go : ReflTransGen (PathPremises.Edge observe D) a b)
    (start : Motion.AtPoint P.root a) :
    ∃ finish, ReflTransGen (PathPremises.Edge P.view P.closed) ⟨a,start⟩ ⟨b,finish⟩ := by
  induction go with
  | refl => exact ⟨start,.refl⟩
  | tail _ edge ih =>
    obtain ⟨r,seen,proof⟩ := edge
    obtain ⟨ok,proof⟩ := known r proof
    have seen := Motion.observed_step.mp seen
    obtain ⟨mid,run⟩ := ih
    have finish := ((Motion.step_points P.root seen).mp ok).2
    exact ⟨finish,run.tail ⟨⟨r,ok⟩,(P.view_step ⟨r,ok⟩ ⟨_,mid⟩ ⟨_,finish⟩).mpr seen,proof⟩⟩

/-- A path question is provable exactly when it displays a chain of provable
steps, or a conversion. The sorts at its ends need not be written as they
are along the chain. -/
theorem closed_path_iff {q : P.Claim} {x y : P.State} (seen : observe q.val = .path x.val y.val) :
    P.closed q ↔ ∃ (r : P.Claim) (u v : P.State), ReflTransGen Shows r q ∧
      observe r.val = .path u.val v.val ∧
        (ReflTransGen (PathPremises.Edge P.view P.closed) u v ∨ P.sourceGraph.Equiv u v) := by
  constructor
  · intro proof
    refine closed_induction (M := fun q => ∀ x y : P.State, observe q.val = .path x.val y.val →
      ∃ (r : P.Claim) (u v : P.State), ReflTransGen Shows r q ∧
        observe r.val = .path u.val v.val ∧
          (ReflTransGen (PathPremises.Edge P.view P.closed) u v ∨ P.sourceGraph.Equiv u v))
      ?_ ?_ proof x y seen
    · intro q go x y seen
      unfold Advance at go
      rw [seen] at go
      obtain ⟨_,run⟩ := chain_states (fun r ⟨ok,h,_⟩ => ⟨ok,h⟩) go x.property
      exact ⟨q,x,y,.refl,seen,.inl run⟩
    · intro q use granted available x y seen
      rcases path_use seen granted with ⟨law,rfl⟩ | ⟨fuel,r,rfl⟩
      · obtain ⟨_,a,b,path,equal⟩ := (P.conversion_iff .modulo q law).mp granted
        obtain ⟨rfl,rfl⟩ := Shape.path.inj (seen.symm.trans path)
        exact ⟨q,x,y,.refl,seen,.inr ((P.law_iff law equal).mpr
          (available law List.mem_cons_self).1)⟩
      · have ok := display_iff.mp granted
        obtain ⟨u,v,shape⟩ := Motion.Display.shows_path ok seen
        obtain ⟨hu,hv⟩ := (Motion.path_points shape).mp r.property
        obtain ⟨s,a,b,shown,rest⟩ := (available r List.mem_cons_self).2 ⟨u,hu⟩ ⟨v,hv⟩ shape
        exact ⟨s,a,b,shown.tail ⟨fuel,ok⟩,rest⟩
  · rintro ⟨r,u,v,shown,shape,chain⟩
    have start : P.closed r := chain.elim
      (fun run => (P.found_iff r).mp (P.path_of_steps r shape run))
      (fun same => (P.found_iff r).mp (P.path_of_equation r shape same))
    exact shown.head_induction_on (motive := fun s _ => P.closed s → P.closed q) id
      (fun step _ ih proof => ih (closed_of_shows step proof)) start

/-- The first universe, at its own universe written as a given level. -/
def universeAt (P : Program) (l : Mettapedia.TypeTheory.UniverseLevel.LevelExpr Nat) :
    Motion.Point P.root.judgments :=
  ⟨0,.nil,[],⟨.head (.sort l),.head (.sort Tower.zero)⟩⟩

theorem universeAt_formed (P : Program) {l : Mettapedia.TypeTheory.UniverseLevel.LevelExpr Nat}
    (high : Tower.Cumulative (.sort (.succ Tower.zero)) (.sort l)) :
    Motion.AtPoint P.root (P.universeAt l) := by
  have scope : FormationSensitive.ContextFormation (rules P.root.entry)
      (.snoc .nil (.head (.sort l))) :=
    .snoc (u := .sort (.succ l)) .nil (.headType (.sort l)) (.sort _)
  have least : FormationSensitive.Typing (rules P.root.entry) .nil
      (.head (.sort Tower.zero)) (.head (.sort (.succ Tower.zero))) := .headType (.sort _)
  intro c mem
  simp only [universeAt,List.flatMap_nil,List.nil_append,Motion.Endpoint.requirements,
    List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl | rfl
  · exact (DependentFormation.answers_iff (P := program P.root.entry) (.context _)).mpr scope
  · exact (DependentFormation.answers_iff (P := program P.root.entry) (.check _)).mpr
      ⟨.nil,least.cumul high⟩

/-- A path question between two ways to write one sort is provable, although
nothing converts the first state to the second and nothing has to move. -/
theorem path_between_displays (P : Program) :
    ∃ (q : P.Claim) (x y : P.State), observe q.val = .path x.val y.val ∧ P.closed q ∧
      ¬ P.sourceGraph.Equiv x y := by
  let x : P.State := ⟨P.universeAt (.succ Tower.zero),P.universeAt_formed fun _ => le_rfl⟩
  let y : P.State := ⟨P.universeAt (.const 1),P.universeAt_formed fun _ => le_rfl⟩
  let loop : P.Claim := ⟨⟨0,.nil,[],.path x.val.endpoint x.val.endpoint⟩,
    (Motion.path_points (x := x.val) (y := x.val) rfl).mpr ⟨x.property,x.property⟩⟩
  let q : P.Claim := ⟨⟨0,.nil,[],.path x.val.endpoint y.val.endpoint⟩,
    (Motion.path_points (x := x.val) (y := y.val) rfl).mpr ⟨x.property,y.property⟩⟩
  have equal : Motion.agreesAt 1 (.head (.sort (.succ Tower.zero)) : Term 0)
      (.head (.sort (.const 1))) = true := by kernel_reflexivity
  have shown : Shows loop q := ⟨1,Motion.Display.agrees_iff.mpr
    ⟨rfl,fun _ => Iff.rfl,_,rfl,by
      intro p mem
      simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
      rcases mem with rfl | rfl | rfl | rfl
      · exact Motion.Display.compared_same 0 _
      · exact Motion.Display.compared_same 0 _
      · exact Motion.Display.compared_computed 0 equal
      · exact Motion.Display.compared_same 0 _⟩⟩
  refine ⟨q,x,y,rfl,closed_of_shows shown ?_,fun same => ?_⟩
  · exact (closed_path_iff (x := x) (y := x) rfl).mpr ⟨loop,x,x,.refl,rfl,.inl .refl⟩
  · have types := (P.same_sort same).2.2.2
    exact absurd (eq_of_heq types) (by simp [x,y,universeAt])

/-- Without declared rules and services there are no steps. -/
theorem no_step (plain : P.source.sites = []) (alone : P.services = []) (x y : P.State) :
    ¬ P.sourceGraph.Step x y := by
  rintro ⟨a,b,_,⟨q,seen,proof⟩,_⟩
  refine closed_induction (M := fun q => ∀ x y, observe q.val ≠ .step x y) ?_ ?_ proof _ _
    ((P.view_step ..).mp seen)
  · intro q go x y seen
    unfold Advance at go
    rw [seen] at go
    obtain ⟨_,_,_,⟨_,_,i,_⟩,_⟩ := go
    have none : P.root.source.sites = [] := by simp [P.selected,contractions,plain]
    exact absurd i.isLt (by simp [none])
  · intro q use granted available x y seen
    rcases use with ⟨k,center,before,inner,after⟩ | (law | ⟨i,j,ps⟩) | ⟨fuel | i,r⟩
    · have part := P.central granted
      rcases k with j | j
      · simp [child,plain] at part
      · simp [child,alone] at part
    · obtain ⟨_,_,_,path,_⟩ := (P.conversion_iff .modulo q law).mp granted
      rw [seen] at path
      cases path
    · obtain ⟨_,found,_⟩ := (P.provider_iff .modulo q i j ps).mp granted
      simp [alone] at found
    · obtain ⟨u,v,shape⟩ := Motion.Display.shows_step (display_iff.mp granted) seen
      exact (available r List.mem_cons_self).2 u v shape
    · obtain ⟨_,_,inside⟩ := (P.congruence_iff .modulo q r i).mp granted
      rcases q with ⟨⟨n,Γ,hs,g⟩,_⟩
      cases g with
      | step => simp [equationContext] at inside
      | _ => cases seen

/-- The selection with no declarations. -/
def blank : Mettapedia.GSLT.LanguageDef.ModuleSource.MovementTelescopes.Selection where
  parts := []
  sites := []
  target := []
  distinct := by simp

/-- The reading of a provable path as a chain of steps modulo equations is
too narrow. It fails already in a program that declares nothing. -/
theorem closure_too_narrow : ∃ (P : Program) (q : P.Claim) (x y : P.State),
    observe q.val = .path x.val y.val ∧ P.closed q ∧ ¬ P.sourceGraph.closure.Step x y := by
  have loads : (compile blank [] Motion.infer).toOption.isSome := by kernel_reflexivity
  obtain ⟨P,made⟩ := Option.isSome_iff_exists.mp loads
  have ⟨plain,alone⟩ : P.source = blank ∧ P.services = [] := by
    unfold compile at made
    split at made
    · cases made
    · cases made
      exact ⟨rfl,rfl⟩
  obtain ⟨q,x,y,seen,proof,apart⟩ := P.path_between_displays
  refine ⟨P,q,x,y,seen,proof,?_⟩
  rintro ⟨z,run,same⟩
  rcases ((Meredith.multiStep_iff_reflTransGen _ _ _).mp run).cases_head with rfl | ⟨_,first,_⟩
  · exact apart same
  · exact no_step (by rw [plain]; rfl) alone _ _ first

end Provable

end IndCompiler.Contextual.Program

namespace DependentJudgments.Typed

variable {L K : Language} {f : Templates L.judgments K.judgments}

/-- The image of a formed point is formed. -/
theorem point {T U : Motion.Theory} {f : Templates T.judgments U.judgments}
    (typed : Typed (L := T.signature) (K := U.signature) f) {x : Motion.Point T.judgments}
    (ok : Motion.AtPoint T x) : Motion.AtPoint U (f.point x) := by
  obtain ⟨before,here⟩ := List.forall_mem_append.mp ok
  exact List.forall_mem_append.mpr ⟨typed.assumptions before,Valid.mapConst typed.constants here⟩

end DependentJudgments.Typed

namespace IndCompiler.Contextual.Program

open DependentJudgments
open Motion (Query observe InstanceAt Advance Direct)

/-! ### Paths between states -/

section Paths

variable (P : Program)

/-- Provable paths, composed at the states where they meet. -/
def Reaches : P.State → P.State → Prop :=
  ReflTransGen fun x y => ∃ q : P.Claim, observe q.val = .path x.val y.val ∧ P.closed q

variable {P} {x y z : P.State}

theorem Reaches.of_path {q : P.Claim} (seen : observe q.val = .path x.val y.val)
    (proof : P.closed q) : P.Reaches x y := .single ⟨q,seen,proof⟩

/-- Two states in one context have a path question between them. -/
theorem path_question (d : x.val.depth = y.val.depth) (c : HEq x.val.context y.val.context)
    (h : HEq x.val.assumptions y.val.assumptions) :
    ∃ q : P.Claim, observe q.val = .path x.val y.val := by
  obtain ⟨⟨n,Γ,hs,a⟩,first⟩ := x
  obtain ⟨⟨m,Δ,ks,b⟩,second⟩ := y
  dsimp only at d
  subst d
  obtain rfl := eq_of_heq c
  obtain rfl := eq_of_heq h
  exact ⟨⟨⟨n,Γ,hs,.path a b⟩,(Motion.path_points rfl).mpr ⟨first,second⟩⟩,rfl⟩

theorem Reaches.of_step {q : P.Claim} (seen : observe q.val = .step x.val y.val)
    (proof : P.closed q) : P.Reaches x y := by
  obtain ⟨d,c,h⟩ := Motion.connection seen
  obtain ⟨r,path⟩ := path_question d c h
  exact .of_path path ((P.found_iff r).mp
    (P.path_of_steps r path (.single ⟨q,(P.view_step q x y).mpr seen,proof⟩)))

/-- A conversion is a path in either direction. -/
theorem Reaches.of_conversion (same : P.sourceGraph.Equiv x y) : P.Reaches x y := by
  obtain ⟨d,c,h,_⟩ := P.same_sort same
  obtain ⟨r,path⟩ := path_question d c h
  exact .of_path path ((P.found_iff r).mp (P.path_of_equation r path same))

theorem Reaches.of_edge (edge : P.sourceGraph.Step x y) : P.Reaches x y := by
  obtain ⟨a,b,left,⟨q,seen,proof⟩,right⟩ := edge
  exact ((of_conversion left).trans (of_step ((P.view_step ..).mp seen) proof)).trans
    (of_conversion right)

theorem Reaches.of_closure (run : P.sourceGraph.closure.Step x y) : P.Reaches x y := by
  obtain ⟨z,steps,same⟩ := run
  exact ReflTransGen.trans (ReflTransGen.lift' id (fun _ _ edge => of_edge edge) _ _
    ((Meredith.multiStep_iff_reflTransGen _ _ _).mp steps)) (of_conversion same)

theorem Reaches.same_context (go : P.Reaches x y) : x.val.depth = y.val.depth ∧
    HEq x.val.context y.val.context ∧ HEq x.val.assumptions y.val.assumptions := by
  induction go with
  | refl => exact ⟨rfl,HEq.rfl,HEq.rfl⟩
  | tail _ last ih =>
    obtain ⟨⟨⟨n,Γ,hs,g⟩,_⟩,seen,_⟩ := last
    cases g with
    | path a b =>
      obtain ⟨left,right⟩ := Shape.path.inj seen
      rw [← left] at ih
      rw [← right]
      exact ih
    | _ => cases seen

/-- The graph of a program at the scale of paths. Its equations are the provable
ones and its single steps are the composites of provable paths. -/
def pathGraph (P : Program) : GSLT where
  Term := P.State
  equations := P.sourceGraph.equations
  rewrites := P.Reaches
  rewrites_resp_left same go :=
    ⟨_,(Reaches.of_conversion (P.sourceGraph.equations.iseqv.symm same)).trans go,
      P.sourceGraph.equations.iseqv.refl _⟩
  rewrites_resp_right go same := ReflTransGen.trans go (Reaches.of_conversion same)

end Paths

/-- What the image of a step may be. It contains each single step, it stays
within the provable paths, and it takes up the equations at either end. -/
structure Reading (P : Program) where
  step : P.State → P.State → Prop
  single : ∀ {x y}, P.sourceGraph.Step x y → step x y
  path : ∀ {x y}, step x y → P.Reaches x y
  around : ∀ {x a b y}, P.sourceGraph.Equiv x a → step a b → P.sourceGraph.Equiv b y → step x y

namespace Reading

/-- A step is sent to one step. -/
def one (P : Program) : Reading P where
  step := P.sourceGraph.Step
  single := id
  path := Reaches.of_edge
  around left go right := by
    obtain ⟨a,b,before,edge,after⟩ := go
    exact ⟨a,b,.trans _ _ _ left before,edge,.trans _ _ _ after right⟩

/-- A step is sent to any number of steps, modulo the equations. -/
def run (P : Program) : Reading P where
  step := P.sourceGraph.closure.Step
  single := GSLT.closure_step_of_step
  path := Reaches.of_closure
  around left go right := P.sourceGraph.closure.rewrites_resp_right
    (GSLT.closure_step_trans ⟨_,.refl _,left⟩ go) right

/-- A step is sent to any provable path, composed where necessary. -/
def any (P : Program) : Reading P where
  step := P.Reaches
  single := Reaches.of_edge
  path := id
  around left go right :=
    ((Reaches.of_conversion left).trans go).trans (Reaches.of_conversion right)

end Reading

/-- The truth of a statement in a program where a step can be a path. All
statements other than steps and paths have to be proved as they stand. -/
inductive Reads {P : Program} (R : Reading P) (q : P.Claim) : Prop where
  | step {x y : P.State} (seen : observe q.val = .step x.val y.val) (go : R.step x y)
  | path {x y : P.State} (seen : observe q.val = .path x.val y.val) (go : P.Reaches x y)
  | proved (proof : P.closed q)

namespace Reads

variable {P : Program} {R : Reading P} {q : P.Claim} {x y : P.State}

theorem step_iff (seen : observe q.val = .step x.val y.val) : Reads R q ↔ R.step x y := by
  refine ⟨fun read => ?_,.step seen⟩
  cases read with
  | step other go =>
    obtain ⟨a,b⟩ := Shape.step.inj (seen.symm.trans other)
    rwa [Subtype.ext a,Subtype.ext b]
  | path other _ => cases seen.symm.trans other
  | proved proof => exact R.single ⟨_,_,.refl _,⟨q,(P.view_step ..).mpr seen,proof⟩,.refl _⟩

theorem path_iff (seen : observe q.val = .path x.val y.val) : Reads R q ↔ P.Reaches x y := by
  refine ⟨fun read => ?_,.path seen⟩
  cases read with
  | step other _ => cases seen.symm.trans other
  | path other go =>
    obtain ⟨a,b⟩ := Shape.path.inj (seen.symm.trans other)
    rwa [Subtype.ext a,Subtype.ext b]
  | proved proof => exact .of_path seen proof

theorem other_iff (still : ∀ x y, observe q.val ≠ .step x y)
    (short : ∀ x y, observe q.val ≠ .path x y) : Reads R q ↔ P.closed q := by
  refine ⟨fun read => ?_,.proved⟩
  cases read with
  | step seen _ => exact absurd seen (still _ _)
  | path seen _ => exact absurd seen (short _ _)
  | proved proof => exact proof

theorem equation_iff (seen : observe q.val = .equation x.val y.val) :
    Reads R q ↔ P.sourceGraph.Equiv x y :=
  (other_iff (by simp [seen]) (by simp [seen])).trans (P.law_iff q seen).symm

end Reads

/-! ### Images of statements -/

variable {A B : Program} {f : Templates A.root.judgments B.root.judgments}

/-- The image of a well formed question. -/
abbrev image (typed : Typed (L := A.root.signature) (K := B.root.signature) f) (q : A.Claim) :
    B.Claim := ⟨f.sequent q.val,typed.sequent q.property⟩

/-- The image of a state. -/
abbrev imageAt (typed : Typed (L := A.root.signature) (K := B.root.signature) f) (x : A.State) :
    B.State := ⟨f.point x.val,typed.point x.property⟩

/-- What a map of signatures has to supply for provable statements to have
true images. The premises are provable, and their images are true. Chains of
steps, conversions around a step or read as a path, assumptions and formation
hold for every typed map and are not listed. -/
structure PathImages (f : Templates A.root.judgments B.root.judgments) (R : Reading B) : Prop where
  typed : Typed (L := A.root.signature) (K := B.root.signature) f
  /-- Inequalities and absent names have provable images. -/
  structural : ∀ q : A.Claim, Motion.separated q.val → B.closed (image typed q)
  /-- An instance of a declared rule. -/
  declared : ∀ q : A.Claim,
    InstanceAt A.root (fun r => ∃ ok, A.closed ⟨r,ok⟩ ∧ Reads R (image typed ⟨r,ok⟩)) q.val →
      Reads R (image typed q)
  /-- A position, without equations around the step. -/
  position : ∀ k (x y : A.Claim), A.child k x.val = some y.val →
    A.closed y → Reads R (image typed y) → Reads R (image typed x)
  /-- A fact of a provider. -/
  provider : ∀ (x : A.Claim) i j ps, A.grants x (.inr (.inl (.inr (i,j,ps)))) →
    (∀ y ∈ ps, A.closed y ∧ Reads R (image typed y)) → Reads R (image typed x)
  /-- Another display of a statement. -/
  display : ∀ x y : A.Claim, Shows y x →
    A.closed y → Reads R (image typed y) → Reads R (image typed x)
  /-- An equation inside a constructor. -/
  field : ∀ (x y : A.Claim) i, A.grants x (.inr (.inr (.inr i,y))) →
    A.closed y → Reads R (image typed y) → Reads R (image typed x)

section Images

variable (typed : Typed (L := A.root.signature) (K := B.root.signature) f) {R : Reading B}

/-- Conversions with true images are conversions of the images. -/
theorem image_conversion {D : Query A.root → Prop}
    (known : ∀ r, D r → ∃ ok, Reads R (image typed ⟨r,ok⟩)) {a b : Motion.Point A.root.judgments}
    (chain : EqvGen (PathConversion.equation observe D) a b) :
    (Motion.AtPoint A.root a ↔ Motion.AtPoint A.root b) ∧ ∀ ha hb,
      B.sourceGraph.Equiv (imageAt typed ⟨a,ha⟩) (imageAt typed ⟨b,hb⟩) := by
  induction chain with
  | rel a b h =>
    obtain ⟨r,seen,proof⟩ := h
    obtain ⟨ok,read⟩ := known r proof
    obtain ⟨left,right⟩ := Motion.equation_points A.root seen ok
    refine ⟨iff_of_true left right,fun ha hb => (Reads.equation_iff ?_).mp read⟩
    change observe (f.sequent r) = _
    rw [f.observe_sequent,seen]
    rfl
  | refl => exact ⟨Iff.rfl,fun _ _ => .refl _⟩
  | symm _ _ _ ih => exact ⟨ih.1.symm,fun ha hb => .symm _ _ (ih.2 hb ha)⟩
  | trans _ _ _ _ _ first second =>
    exact ⟨first.1.trans second.1,fun ha hc =>
      .trans _ _ _ (first.2 ha (first.1.mp ha)) (second.2 (first.1.mp ha) hc)⟩

/-- A chain of steps with true images is a path between the images. -/
theorem image_chain {D : Query A.root → Prop}
    (known : ∀ r, D r → ∃ ok, Reads R (image typed ⟨r,ok⟩)) {a b : Motion.Point A.root.judgments}
    (chain : ReflTransGen (PathPremises.Edge observe D) a b) (ha hb) :
    B.Reaches (imageAt typed ⟨a,ha⟩) (imageAt typed ⟨b,hb⟩) := by
  induction chain with
  | refl => exact .refl
  | tail _ edge ih =>
    obtain ⟨r,seen,proof⟩ := edge
    obtain ⟨ok,read⟩ := known r proof
    have seen := Motion.observed_step.mp seen
    obtain ⟨left,right⟩ := (Motion.step_points A.root seen).mp ok
    refine ReflTransGen.trans (ih left) (R.path ((Reads.step_iff ?_).mp read))
    change observe (f.sequent r) = _
    rw [f.observe_sequent,seen]
    rfl

end Images

namespace PathImages

variable {R : Reading B}

/-- Every provable statement has a true image. -/
theorem reads (h : PathImages f R) {q : A.Claim} (proof : A.closed q) :
    Reads R (image h.typed q) := by
  have shape (q : A.Claim) : observe (image h.typed q).val = (observe q.val).map f.point :=
    f.observe_sequent q.val
  refine closed_induction (M := fun q => Reads R (image h.typed q)) ?_ ?_ proof
  · intro q go
    have known : ∀ r, (∃ ok, A.closed ⟨r,ok⟩ ∧ Reads R (image h.typed ⟨r,ok⟩)) →
      ∃ ok, Reads R (image h.typed ⟨r,ok⟩) := fun _ ⟨ok,_,read⟩ => ⟨ok,read⟩
    have straight (go : Direct A.root (fun r => ∃ ok, A.closed ⟨r,ok⟩ ∧
        Reads R (image h.typed ⟨r,ok⟩)) q.val) : Reads R (image h.typed q) := by
      rcases q with ⟨q,ok⟩
      cases go with
      | source inst => exact h.declared ⟨q,ok⟩ inst
      | assumption Γ hs x member _ =>
        exact .proved (closed_by_rule (.assumption _ _ _ (List.mem_map_of_mem member)
          (h.typed.sequent ok)))
      | structural _ different _ => exact .proved (h.structural ⟨q,ok⟩ different)
      | conversion Γ hs a x y _ equal =>
        obtain ⟨left,right⟩ := Motion.equation_points A.root (q := ⟨_,Γ,hs,.equation a x y⟩) rfl ok
        exact (Reads.equation_iff rfl).mpr ((image_conversion h.typed known equal).2 left right)
    cases seen : observe q.val with
    | ordinary | equation =>
      unfold Advance at go
      rw [seen] at go
      exact straight go
    | path x y =>
      unfold Advance at go
      rw [seen] at go
      obtain ⟨left,right⟩ := (Motion.path_points seen).mp q.property
      exact .path (by rw [shape,seen]; rfl) (image_chain h.typed known go left right)
    | step x y =>
      unfold Advance at go
      rw [seen] at go
      obtain ⟨left,right⟩ := (Motion.step_points A.root seen).mp q.property
      obtain ⟨a,b,before,⟨r,arrow,inst⟩,after⟩ := go
      have arrow := Motion.observed_step.mp arrow
      have ok := (Motion.opened_children A.root _ inst).1
      obtain ⟨start,finish⟩ := (Motion.step_points A.root arrow).mp ok
      refine .step (x := imageAt h.typed ⟨x,left⟩) (y := imageAt h.typed ⟨y,right⟩)
        (by rw [shape,seen]; rfl) (R.around ((image_conversion h.typed known before).2 left start)
          ((Reads.step_iff ?_).mp (h.declared ⟨r,ok⟩ inst))
          ((image_conversion h.typed known after).2 finish right))
      rw [shape,arrow]
      rfl
  · intro q use granted available
    rcases use with ⟨k,center,before,inner,after⟩ | (law | ⟨i,j,ps⟩) | ⟨fuel | i,r⟩
    · obtain ⟨child,ends⟩ := Bool.and_eq_true_iff.mp granted
      have inside := available inner (List.mem_append_right _ List.mem_cons_self)
      have core := h.position k center inner (of_decide_eq_true child) inside.1 inside.2
      dsimp only at ends
      split at ends
      · obtain rfl := of_decide_eq_true ends
        exact core
      · let D : Query A.root → Prop := fun r => ∃ ok, Reads R (image h.typed ⟨r,ok⟩)
        have chain {zs : List A.Claim} (part : zs ⊆ before ++ inner :: after)
            {u v : Motion.Point A.root.judgments}
            (linked : PathPremises.follows (PathConversion.directed observe) u v
              (zs.map fun z => (z.val,false))) :
            EqvGen (PathConversion.equation observe D) u v := by
          refine (PathConversion.conversion_iff observe D u v).mp ⟨_,linked,fun z mem => ?_⟩
          obtain ⟨y,found,rfl⟩ := List.mem_map.mp mem
          exact ⟨y.property,(available y (part found)).2⟩
        unfold PathConversion.aligned at ends
        split at ends
        · rename_i x y a b outer middle
          have outer := Motion.observed_step.mp outer
          have middle := Motion.observed_step.mp middle
          obtain ⟨left,right⟩ := Bool.and_eq_true_iff.mp ends
          obtain ⟨hx,hy⟩ := (Motion.step_points A.root outer).mp q.property
          obtain ⟨ha,hb⟩ := (Motion.step_points A.root middle).mp center.property
          refine .step (x := imageAt h.typed ⟨x,hx⟩) (y := imageAt h.typed ⟨y,hy⟩)
            (by rw [shape,outer]; rfl) (R.around
              ((image_conversion h.typed (fun _ => id)
                (chain (List.subset_append_left _ _) left)).2 hx ha)
              ((Reads.step_iff ?_).mp core)
              ((image_conversion h.typed (fun _ => id) (chain (fun _ mem =>
                List.mem_append_right _ (List.mem_cons_of_mem _ mem)) right)).2 hb hy))
          rw [shape,middle]
          rfl
        · contradiction
    · obtain ⟨_,a,b,path,equal⟩ := (A.conversion_iff .modulo q law).mp granted
      obtain ⟨left,right⟩ := (Motion.path_points path).mp q.property
      refine .path (x := imageAt h.typed ⟨a,left⟩) (y := imageAt h.typed ⟨b,right⟩)
        (by rw [shape,path]; rfl) (.of_conversion ((Reads.equation_iff ?_).mp
          (available law List.mem_cons_self).2))
      rw [shape,equal]
      rfl
    · exact h.provider q i j ps granted available
    · exact h.display q r ⟨fuel,display_iff.mp granted⟩ (available r List.mem_cons_self).1
        (available r List.mem_cons_self).2
    · exact h.field q r i granted (available r List.mem_cons_self).1
        (available r List.mem_cons_self).2

/-- The conditions are exactly what is needed. -/
theorem iff_reads : PathImages f R ↔
    ∃ typed : Typed (L := A.root.signature) (K := B.root.signature) f,
      ∀ q : A.Claim, A.closed q → Reads R (image typed q) := by
  refine ⟨fun h => ⟨h.typed,fun _ => h.reads⟩,fun ⟨typed,all⟩ => ?_⟩
  refine ⟨typed,fun q apart => ?_,fun q inst => ?_,fun k x y child proof _ => ?_,
    fun x i j ps granted available => ?_,fun x y shown proof _ => ?_,
    fun x y i granted proof _ => ?_⟩
  · have seen : observe q.val = .ordinary := by
      rcases q with ⟨⟨n,Γ,hs,g⟩,_⟩
      cases g <;> first | rfl | cases apart
    have image_seen : observe (image typed q).val = .ordinary := by
      rw [f.observe_sequent,seen]
      rfl
    exact (Reads.other_iff (R := R) (by simp [image_seen]) (by simp [image_seen])).mp
      (all q (closed_of_separated apart))
  · exact all q (closed_by_instance (Motion.instance_mono A.root (fun _ ⟨ok,h,_⟩ => ⟨ok,h⟩) inst))
  · refine all x (closed_by_use (use := .inl (k,x,[],y,[])) ?_ ?_)
    · simp [grants,allows,permits,child]
    · intro z mem
      obtain rfl : z = y := by simpa [premises] using mem
      exact proof
  · exact all x (closed_by_use granted fun y mem => (available y mem).1)
  · exact all x (closed_of_shows shown proof)
  · refine all x (closed_by_use granted fun z mem => ?_)
    obtain rfl := List.mem_singleton.mp mem
    exact proof

/-- Statements other than steps and paths have provable images. -/
theorem closed (h : PathImages f R) {q : A.Claim} (still : ∀ x y, observe q.val ≠ .step x y)
    (short : ∀ x y, observe q.val ≠ .path x y) (proof : A.closed q) :
    B.closed (image h.typed q) := by
  refine (Reads.other_iff (R := R) (fun x y => ?_) (fun x y => ?_)).mp (h.reads proof)
  all_goals
    rw [f.observe_sequent]
    cases seen : observe q.val <;> simp_all [Shape.map]

/-- A conversion is sent to a conversion. -/
theorem conversion (h : PathImages f R) {x y : A.State} (same : A.sourceGraph.Equiv x y) :
    B.sourceGraph.Equiv (imageAt h.typed x) (imageAt h.typed y) := by
  change EqvGen (PathConversion.equation A.view A.closed) x y at same
  refine (image_conversion h.typed (R := R) (D := fun r => ∃ ok, A.closed ⟨r,ok⟩)
    (fun _ ⟨ok,proof⟩ => ⟨ok,h.reads proof⟩) ?_).2 x.property y.property
  induction same with
  | rel a b law =>
    obtain ⟨q,seen,proof⟩ := law
    exact .rel _ _ ⟨q.val,(A.view_equation ..).mp seen,q.property,proof⟩
  | refl => exact .refl _
  | symm _ _ _ ih => exact .symm _ _ ih
  | trans _ _ _ _ _ first second => exact .trans _ _ _ first second

/-- A step is sent to what the reading admits. -/
theorem step (h : PathImages f R) {x y : A.State} (go : A.sourceGraph.Step x y) :
    R.step (imageAt h.typed x) (imageAt h.typed y) := by
  obtain ⟨a,b,left,⟨q,seen,proof⟩,right⟩ := go
  refine R.around (h.conversion left) ((Reads.step_iff ?_).mp (h.reads proof)) (h.conversion right)
  rw [f.observe_sequent,(A.view_step ..).mp seen]
  rfl

/-- A path is sent to a path. -/
theorem path (h : PathImages f R) {x y : A.State} (go : A.Reaches x y) :
    B.Reaches (imageAt h.typed x) (imageAt h.typed y) := by
  refine ReflTransGen.lift' (imageAt h.typed) (fun a b ⟨q,seen,proof⟩ => ?_) _ _ go
  refine (Reads.path_iff ?_).mp (h.reads proof)
  rw [f.observe_sequent,seen]
  rfl

open IndexedOperational

/-- The map of states acts on the graphs at the scale of paths. -/
def pathMap (h : PathImages f R) : OperationalTranslation A.pathGraph B.pathGraph where
  mapTerm := imageAt h.typed
  mapEquiv := h.conversion
  mapStep := h.path

/-- When the image of a step is a run of steps, the map of states sends steps
to runs. -/
def runMap (h : PathImages f R) (runs : ∀ {x y}, R.step x y → B.sourceGraph.closure.Step x y) :
    PathTranslation A.sourceGraph B.sourceGraph where
  mapTerm := imageAt h.typed
  mapEquiv := h.conversion
  mapStep go := runs (h.step go)

/-- A reading that admits more needs no new images. -/
theorem weaken (h : PathImages f R) {S : Reading B} (more : ∀ {x y}, R.step x y → S.step x y) :
    PathImages f S :=
  iff_reads.mpr ⟨h.typed,fun q proof => by
    cases h.reads proof with
    | step seen go => exact .step seen (more go)
    | path seen go => exact .path seen go
    | proved proof => exact .proved proof⟩

/-- An interpretation that sends one step to one step satisfies every reading. -/
theorem ofInterprets (h : Interprets f) (R : Reading B) : PathImages f R :=
  iff_reads.mpr ⟨h.typed,fun _ proof => .proved fun D _ close permit =>
    h.consequence proof D (fun _ ⟨_,empty,_⟩ => absurd empty List.not_mem_nil) close permit⟩

theorem identity (R : Reading A) : PathImages (Templates.identity A.root.judgments) R :=
  ofInterprets (Interprets.identity A) R

/-- A true statement has a true image, when the map carries the steps which the
reading of the source admits. -/
theorem carry {R : Reading A} {S : Reading B} (h : PathImages f S)
    (through : ∀ {x y}, R.step x y → S.step (imageAt h.typed x) (imageAt h.typed y)) {q : A.Claim}
    (read : Reads R q) : Reads S (image h.typed q) := by
  cases read with
  | step seen go =>
    refine .step ?_ (through go)
    rw [f.observe_sequent,seen]
    rfl
  | path seen go =>
    refine .path ?_ (h.path go)
    rw [f.observe_sequent,seen]
    rfl
  | proved proof => exact h.reads proof

/-- Images of statements compose when the second map carries the steps that
the first reading admits. -/
theorem compose {C : Program} {g : Templates B.root.judgments C.root.judgments} {S : Reading C}
    (h : PathImages f R) (k : PathImages g S)
    (through : ∀ {x y}, R.step x y → S.step (imageAt k.typed x) (imageAt k.typed y)) :
    PathImages (f.thenMap g) S := by
  refine iff_reads.mpr ⟨h.typed.compose k.typed,fun q proof => ?_⟩
  rw [show image (h.typed.compose k.typed) q = image k.typed (image h.typed q) from
    Subtype.ext (f.composite_sequent g q.val)]
  exact k.carry through (h.reads proof)

theorem compose_run {C : Program} {g : Templates B.root.judgments C.root.judgments}
    (h : PathImages f (.run B)) (k : PathImages g (.run C)) : PathImages (f.thenMap g) (.run C) :=
  h.compose k (k.runMap id).mapPath

theorem compose_any {C : Program} {g : Templates B.root.judgments C.root.judgments} {S : Reading C}
    (h : PathImages f R) (k : PathImages g S) : PathImages (f.thenMap g) (.any C) :=
  h.compose (k.weaken S.path) fun go => k.path (R.path go)

end PathImages

end IndCompiler.Contextual.Program

namespace IndCompiler.Contextual

open DependentJudgments
open Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation
open Motion (Query Theory observe Endpoint Point)
open Mettapedia.GSLT.LanguageDef.ModuleSource.MovementTelescopes (Site)

/-- The endpoints of a step determine the question. -/
theorem step_question_unique {ds : Signature} {q r : Motion.Sequent ds} {x y : Point ds}
    (one : observe q = .step x y) (two : observe r = .step x y) : q = r := by
  obtain ⟨n,Γ,hs,g⟩ := q
  obtain ⟨m,Δ,ks,g'⟩ := r
  cases g with
  | step a b =>
    cases g' with
    | step c d =>
      obtain ⟨rfl,rfl⟩ := Shape.step.inj one
      cases two
      rfl
    | _ => cases two
  | _ => cases one

/-! ### The parts at a position -/

/-- The type of a field mentions only the fields before it. -/
theorem lookup_agrees {n m : Nat} (Γ : Context n) {σ τ : Assignment n m} (j : Fin n)
    (earlier : ∀ k, j < k → σ k = τ k) : subst σ (Γ.lookup j) = subst τ (Γ.lookup j) := by
  induction Γ with
  | nil => exact j.elim0
  | snoc Γ A ih =>
    refine Fin.cases (fun earlier => ?_) (fun j earlier => ?_) j earlier
    · change subst σ (rename wk A) = subst τ (rename wk A)
      rw [subst_rename,subst_rename]
      exact subst_ext (fun k => earlier k.succ (Fin.succ_pos k)) A
    · change subst σ (rename wk (Γ.lookup j)) = subst τ (rename wk (Γ.lookup j))
      rw [subst_rename,subst_rename]
      exact ih j fun k less => earlier k.succ (Fin.succ_lt_succ_iff.mpr less)

theorem agree_off {n m : Nat} {σ τ : Assignment n m} {j : Fin n}
    (same : (forward σ).eraseIdx j.rev.val = (forward τ).eraseIdx j.rev.val) :
    ∀ k, k ≠ j → σ k = τ k := by
  intro k other
  have off : k.rev.val ≠ j.rev.val := fun same => other (Fin.rev_injective (Fin.ext same))
  have at_k (ρ : Assignment n m) : (forward ρ)[k.rev.val]? = some (ρ k) := by
    have less : n - (k.val + 1) < n := by omega
    simp [forward,less,Fin.rev]
    congr 1
    ext
    simp
    omega
  have same := congrArg
    (fun xs => xs[if k.rev.val < j.rev.val then k.rev.val else k.rev.val - 1]?) same
  simp only [List.getElem?_eraseIdx] at same
  split at same
  · rename_i less
    rw [at_k,at_k] at same
    exact Option.some.inj same
  · rename_i more
    have more : j.rev.val < k.rev.val := by omega
    have back : k.rev.val - 1 + 1 = k.rev.val := by omega
    have side : ¬ k.rev.val - 1 < j.rev.val := by omega
    simp only [side,ite_false,back] at same
    rw [at_k,at_k] at same
    exact Option.some.inj same

section Under

variable {ds : Signature} {n : Nat}

/-- Entering one binder of a field. Both ends have to bind the same type. -/
theorem under_succ {k : Nat} {Γ : Context n} {hs : List (Call ds n)} {a b : Endpoint n}
    {q : Motion.Sequent ds} : under (k+1) Γ hs a b = some q ↔ ∃ A B C x y,
      a = ⟨.pi A B,.lam x⟩ ∧ b = ⟨.pi A C,.lam y⟩ ∧
        under k (Γ.snoc A) (hs.map (Call.atSub fun i => .var (wk i))) ⟨B,x⟩ ⟨C,y⟩ = some q := by
  obtain ⟨S,x⟩ := a
  obtain ⟨T,y⟩ := b
  constructor
  · intro inside
    rw [under] at inside
    split at inside
    · split at inside
      · rename_i A x B A' y B' h₁ h₂ h₃ h₄ same
        dsimp only at h₁ h₂ h₃ h₄
        subst h₁ h₂ h₃ h₄ same
        exact ⟨_,_,_,_,_,rfl,rfl,inside⟩
      · contradiction
    · contradiction
  · rintro ⟨A,B,C,x,y,h,k,inside⟩
    cases h
    cases k
    simpa [under] using inside

variable {m : Nat} {Δ : Context m} {ks : List (Call ds m)} {u v w : Endpoint m}

theorem under_between (k : Nat) {Γ : Context n} {hs : List (Call ds n)} {a b c : Endpoint n}
    (first : under k Γ hs a b = some ⟨m,Δ,ks,.step u v⟩)
    (second : under k Γ hs a c = some ⟨m,Δ,ks,.step u w⟩) :
    under k Γ hs b c = some ⟨m,Δ,ks,.step v w⟩ := by
  induction k generalizing n with
  | zero =>
    cases first
    cases second
    rfl
  | succ k ih =>
    obtain ⟨A,B,C,x,y,rfl,rfl,left⟩ := under_succ.mp first
    obtain ⟨_,_,D,_,z,same,rfl,right⟩ := under_succ.mp second
    cases same
    exact under_succ.mpr ⟨_,_,_,_,_,rfl,rfl,ih left right⟩

theorem under_self (k : Nat) {Γ : Context n} {hs : List (Call ds n)} {a b : Endpoint n}
    (inside : under k Γ hs a b = some ⟨m,Δ,ks,.step u v⟩) :
    under k Γ hs a a = some ⟨m,Δ,ks,.step u u⟩ := by
  induction k generalizing n with
  | zero =>
    cases inside
    rfl
  | succ k ih =>
    obtain ⟨A,B,C,x,y,rfl,rfl,rest⟩ := under_succ.mp inside
    exact under_succ.mpr ⟨_,_,_,_,_,rfl,rfl,ih rest⟩

theorem under_step (k : Nat) {Γ : Context n} {hs : List (Call ds n)} {a b : Endpoint n}
    {q : Motion.Sequent ds} (inside : under k Γ hs a b = some q) : ∃ u v, q.goal = .step u v := by
  induction k generalizing n with
  | zero =>
    cases inside
    exact ⟨_,_,rfl⟩
  | succ k ih =>
    obtain ⟨_,_,_,_,_,_,_,rest⟩ := under_succ.mp inside
    exact ih rest

theorem under_sort (k : Nat) {Γ : Context n} {hs : List (Call ds n)} {a b : Endpoint n}
    (types : a.type = b.type) (inside : under k Γ hs a b = some ⟨m,Δ,ks,.step u v⟩) :
    u.type = v.type := by
  induction k generalizing n with
  | zero =>
    cases inside
    exact types
  | succ k ih =>
    obtain ⟨A,B,C,x,y,rfl,rfl,rest⟩ := under_succ.mp inside
    exact ih (Tm.pi.inj types).2 rest

end Under

namespace Port

variable {p : Port} {T : Theory} {site : Site} {n : Nat} {Γ : Context n}
  {hs : List (Call T.judgments n)}

theorem field_slot {e : Entry} {i : ConstructorNames.Interpretation} {j : Fin i.before.arity}
    (found : p.field e site = some ⟨i,j⟩) : j.rev.val = p.slot := by
  simp only [field,bind,pure,Option.bind_eq_some_iff] at found
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,last⟩ := found
  split at last
  · cases last
    simp
  · contradiction

/-- The two ends of a step at a position are the same constructor. They agree
outside the field, and the step inside it is the premise. -/
theorem child_step {a b : Endpoint n} {r : Query T} :
    p.child T site ⟨n,Γ,hs,.step a b⟩ = some r ↔ ∃ i j left right,
      p.field T.entry site = some ⟨i,j⟩ ∧ unpack i a.value = some left ∧
        unpack i b.value = some right ∧
        (forward left).eraseIdx p.slot = (forward right).eraseIdx p.slot ∧
        under p.width Γ hs ⟨subst left (i.before.arguments.lookup j),left j⟩
          ⟨subst right (i.before.arguments.lookup j),right j⟩ = some r := by
  constructor
  · intro inside
    simp only [child,bind,pure,Option.bind_eq_some_iff] at inside
    obtain ⟨_,seen,⟨i,j⟩,found,left,one,right,two,_,off,sub,inner,last⟩ := inside
    cases seen
    refine ⟨i,j,left,right,found,one,two,?_,?_⟩
    · by_contra differ
      simp [guard,differ] at off
    · simpa using inner.trans last
  · rintro ⟨i,j,left,right,found,one,two,off,inner⟩
    simp [child,found,one,two,off,inner,guard]

theorem child_equation {t u v : Term n} {r : Query T} :
    p.child T site ⟨n,Γ,hs,.equation t u v⟩ = some r ↔ ∃ m Δ ks a b,
      p.child T site ⟨n,Γ,hs,.step ⟨t,u⟩ ⟨t,v⟩⟩ = some ⟨m,Δ,ks,.step a b⟩ ∧ a.type = b.type ∧
        r = ⟨m,Δ,ks,.equation a.type a.value b.value⟩ := by
  constructor
  · intro inside
    simp only [child,bind,pure,Option.bind_eq_some_iff] at inside
    obtain ⟨_,seen,⟨i,j⟩,found,left,one,right,two,_,off,⟨m,Δ,ks,g⟩,inner,last⟩ := inside
    cases seen
    have off : (forward left).eraseIdx p.slot = (forward right).eraseIdx p.slot := by
      by_contra differ
      simp [guard,differ] at off
    cases g with
    | step a b =>
      by_cases types : a.type = b.type
      · refine ⟨m,Δ,ks,a,b,child_step.mpr ⟨i,j,left,right,found,one,two,off,inner⟩,types,?_⟩
        simpa [guard,types,eq_comm] using last
      · simp [guard,types] at last
    | _ => simp at last
  · rintro ⟨m,Δ,ks,a,b,inside,types,rfl⟩
    obtain ⟨i,j,left,right,found,one,two,off,inner⟩ := child_step.mp inside
    simp [child,found,one,two,off,inner,guard,types]

end Port

namespace Program

variable {P : Program}

/-- Two states in one context, at one sort. -/
def Level (x y : P.State) : Prop :=
  ∃ v, y.val = ⟨x.val.depth,x.val.context,x.val.assumptions,⟨x.val.endpoint.type,v⟩⟩

theorem level_iff {x y : P.State} {n : Nat} {Γ : Context n} {hs : List (Call P.root.judgments n)}
    {a b : Endpoint n} (left : x.val = ⟨n,Γ,hs,a⟩) (right : y.val = ⟨n,Γ,hs,b⟩) :
    Level x y ↔ a.type = b.type := by
  obtain ⟨x,_⟩ := x
  obtain rfl : x = _ := left
  constructor
  · rintro ⟨v,seen⟩
    cases right.symm.trans seen
    rfl
  · intro types
    exact ⟨b.value,right.trans (by dsimp only; rw [types])⟩

theorem Level.refl (x : P.State) : Level x x := ⟨x.val.endpoint.value,rfl⟩

theorem Level.symm {x y : P.State} (h : Level x y) : Level y x := by
  obtain ⟨⟨n,Γ,hs,a,u⟩,_⟩ := x
  obtain ⟨y,_⟩ := y
  obtain ⟨v,rfl⟩ := h
  exact ⟨u,rfl⟩

theorem Level.trans {x y z : P.State} (h : Level x y) (k : Level y z) : Level x z := by
  obtain ⟨y,_⟩ := y
  obtain ⟨v,rfl⟩ := h
  exact k

theorem Level.of_conversion {x y : P.State} (same : P.sourceGraph.Equiv x y) : Level x y := by
  obtain ⟨d,c,h,t⟩ := P.same_sort same
  obtain ⟨⟨n,Γ,hs,a,u⟩,_⟩ := x
  obtain ⟨⟨m,Δ,ks,b,v⟩,_⟩ := y
  dsimp only at d
  subst d
  obtain rfl := eq_of_heq c
  obtain rfl := eq_of_heq h
  obtain rfl := eq_of_heq t
  exact ⟨v,rfl⟩

/-- Two states at one sort have an equation question between them. -/
theorem equation_question {x y : P.State} {n : Nat} {Γ : Context n}
    {hs : List (Call P.root.judgments n)} {a b : Endpoint n} (left : x.val = ⟨n,Γ,hs,a⟩)
    (right : y.val = ⟨n,Γ,hs,b⟩) (types : a.type = b.type) :
    Motion.Typed P.root ⟨n,Γ,hs,.equation a.type a.value b.value⟩ ∧
      observe (⟨n,Γ,hs,.equation a.type a.value b.value⟩ : Query P.root) =
        .equation x.val y.val := by
  obtain ⟨x,first⟩ := x
  obtain ⟨y,second⟩ := y
  obtain rfl : x = _ := left
  obtain rfl : y = _ := right
  obtain ⟨s,u⟩ := a
  obtain ⟨_,v⟩ := b
  obtain rfl := types
  refine ⟨?_,rfl⟩
  simp only [Motion.AtPoint,Motion.Typed,Motion.Sequent.requirements,Motion.Goal.requirements,
    Motion.Endpoint.requirements,Valid,List.mem_append,List.mem_cons,or_imp,forall_and]
    at first second ⊢
  tauto

/-- The wholes `X` and `Y` agree everywhere but at position `j`. Their parts
there are `x` and `y`. -/
def Parts (j : Nat) (X x Y y : P.State) : Prop :=
  ∃ q r : Query P.root, observe q = .step X.val Y.val ∧ observe r = .step x.val y.val ∧
    P.child (.inl j) q = some r

namespace Parts

variable {j : Nat} {X x Y y Z z : P.State}

theorem written (h : Parts j X x Y y) :
    ∃ (site : Site) (p : Port) (n : Nat) (Γ : Context n) (hs : List (Call P.root.judgments n))
      (a b : Endpoint n) (m : Nat) (Δ : Context m) (ks : List (Call P.root.judgments m))
      (u v : Endpoint m), P.source.sites[j]? = some site ∧ position site = some p ∧
        X.val = ⟨n,Γ,hs,a⟩ ∧ Y.val = ⟨n,Γ,hs,b⟩ ∧ x.val = ⟨m,Δ,ks,u⟩ ∧ y.val = ⟨m,Δ,ks,v⟩ ∧
        p.child P.root site ⟨n,Γ,hs,.step a b⟩ = some ⟨m,Δ,ks,.step u v⟩ := by
  obtain ⟨⟨n,Γ,hs,g⟩,⟨m,Δ,ks,g'⟩,whole,part,inside⟩ := h
  obtain ⟨site,here,rest⟩ := Option.bind_eq_some_iff.mp inside
  obtain ⟨p,port,child⟩ := Option.bind_eq_some_iff.mp rest
  cases g with
  | step a b =>
    cases g' with
    | step u v =>
      obtain ⟨one,two⟩ := Shape.step.inj whole
      obtain ⟨three,four⟩ := Shape.step.inj part
      exact ⟨site,p,n,Γ,hs,a,b,m,Δ,ks,u,v,here,port,one.symm,two.symm,three.symm,four.symm,child⟩
    | _ => cases part
  | _ => cases whole

/-- Two parts at one position have the same sort. -/
theorem level (h : Parts j X x Y y) : Level x y := by
  obtain ⟨site,p,n,Γ,hs,a,b,m,Δ,ks,u,v,_,_,_,_,xs,ys,child⟩ := h.written
  obtain ⟨i,k,left,right,found,_,_,off,inner⟩ := Port.child_step.mp child
  exact (level_iff xs ys).mpr (under_sort _ (lookup_agrees _ k fun l less =>
    agree_off (j := k) (by rw [Port.field_slot found]; exact off) l (ne_of_gt less)) inner)

/-- Wholes that agree with a third one outside the position agree there with each other. -/
theorem between (first : Parts j X x Y y) (second : Parts j X x Z z) : Parts j Y y Z z := by
  obtain ⟨site,p,n,Γ,hs,a,b,m,Δ,ks,u,v,here,port,xw,yw,xp,yp,child⟩ := first.written
  obtain ⟨site',p',n',Γ',hs',a',c,m',Δ',ks',u',w,here',port',xw',zw,xp',zp,child'⟩ := second.written
  cases here.symm.trans here'
  cases port.symm.trans port'
  cases xw.symm.trans xw'
  cases xp.symm.trans xp'
  obtain ⟨i,k,left,right,found,one,two,off,inner⟩ := Port.child_step.mp child
  obtain ⟨i',k',left',right',found',one',two',off',inner'⟩ := Port.child_step.mp child'
  cases found.symm.trans found'
  cases one.symm.trans one'
  refine ⟨⟨n,Γ,hs,.step b c⟩,⟨m,Δ,ks,.step v w⟩,by rw [yw,zw]; rfl,by rw [yp,zp]; rfl,?_⟩
  refine Option.bind_eq_some_iff.mpr ⟨site,here,Option.bind_eq_some_iff.mpr ⟨p,port,?_⟩⟩
  exact Port.child_step.mpr ⟨i,k,right,right',found,two,two',off.symm.trans off',
    under_between _ inner inner'⟩

theorem start (h : Parts j X x Y y) : Parts j X x X x := by
  obtain ⟨site,p,n,Γ,hs,a,b,m,Δ,ks,u,v,here,port,xw,_,xp,_,child⟩ := h.written
  obtain ⟨i,k,left,right,found,one,_,_,inner⟩ := Port.child_step.mp child
  refine ⟨⟨n,Γ,hs,.step a a⟩,⟨m,Δ,ks,.step u u⟩,by rw [xw]; rfl,by rw [xp]; rfl,?_⟩
  refine Option.bind_eq_some_iff.mpr ⟨site,here,Option.bind_eq_some_iff.mpr ⟨p,port,?_⟩⟩
  exact Port.child_step.mpr ⟨i,k,left,left,found,one,one,rfl,under_self _ inner⟩

theorem symm (h : Parts j X x Y y) : Parts j Y y X x := h.between h.start

theorem trans (h : Parts j X x Y y) (k : Parts j Y y Z z) : Parts j X x Z z := h.symm.between k

/-- A step of the part is a step of the whole. The sorts of the two wholes are free. -/
theorem step (h : Parts j X x Y y) (go : Edge P.view P.closed x y) : Edge P.view P.closed X Y := by
  obtain ⟨q,r,whole,part,inside⟩ := h
  obtain ⟨r',seen,proof⟩ := go
  have same : r'.val = r := step_question_unique ((P.view_step ..).mp seen) part
  let claim : P.Claim := ⟨q,(Motion.step_points P.root whole).mpr ⟨X.property,Y.property⟩⟩
  refine ⟨claim,(P.view_step ..).mpr whole,
    closed_by_use (use := .inl (.inl j,claim,[],r',[])) ?_ ?_⟩
  · simp [grants,allows,permits,claim,inside,same]
  · intro z mem
    obtain rfl : z = r' := by simpa [premises] using mem
    exact proof

/-- A conversion of the part is a conversion of the whole, when the two wholes
are at one sort. -/
theorem convert (h : Parts j X x Y y) (level : Level X Y) (same : P.sourceGraph.Equiv x y) :
    P.sourceGraph.Equiv X Y := by
  have inner := h.level
  obtain ⟨site,p,n,Γ,hs,a,b,m,Δ,ks,u,v,here,port,xw,yw,xp,yp,child⟩ := h.written
  have types := (level_iff xp yp).mp inner
  have outer := (level_iff xw yw).mp level
  obtain ⟨law_ok,law_seen⟩ := equation_question xp yp types
  obtain ⟨goal_ok,goal_seen⟩ := equation_question xw yw outer
  let law : P.Claim := ⟨_,law_ok⟩
  let goal : P.Claim := ⟨_,goal_ok⟩
  refine (P.law_iff goal goal_seen).mpr (closed_by_use (use := .inl (.inl j,goal,[],law,[])) ?_ ?_)
  · have inside : P.child (.inl j) goal.val = some law.val := by
      refine Option.bind_eq_some_iff.mpr ⟨site,here,Option.bind_eq_some_iff.mpr ⟨p,port,?_⟩⟩
      refine Port.child_equation.mpr ⟨m,Δ,ks,u,v,?_,types,rfl⟩
      obtain ⟨s,x⟩ := a
      obtain ⟨_,y⟩ := b
      obtain rfl := outer
      exact child
    simp [grants,allows,permits,inside]
  · intro z mem
    obtain rfl : z = law := by simpa [premises] using mem
    exact (P.law_iff law law_seen).mp same

end Parts

/-! ### Runs through one sort -/

/-- One link of a run: a provable step, or a provable conversion. -/
def Link (P : Program) (x y : P.State) : Prop :=
  P.sourceGraph.Equiv x y ∨ Edge P.view P.closed x y

/-- A run whose points all have the sort of its start. -/
def Within (P : Program) : P.State → P.State → Prop :=
  ReflTransGen fun x y => P.Link x y ∧ Level x y

theorem Within.of_conversion {x y : P.State} (same : P.sourceGraph.Equiv x y) : P.Within x y :=
  .single ⟨.inl same,.of_conversion same⟩

theorem Within.level {x y : P.State} (run : P.Within x y) : Level x y := by
  induction run with
  | refl => exact .refl _
  | tail _ last ih => exact ih.trans last.2

theorem Link.closure {x y : P.State} (link : P.Link x y) : P.sourceGraph.closure.Step x y := by
  rcases link with same | edge
  · exact ⟨_,.refl _,same⟩
  · exact GSLT.closure_step_of_step ⟨_,_,.refl _,edge,.refl _⟩

/-- Runs modulo equations are the chains of links. -/
theorem links_iff {x y : P.State} :
    ReflTransGen P.Link x y ↔ P.sourceGraph.closure.Step x y := by
  constructor
  · intro run
    induction run with
    | refl => exact ⟨_,.refl _,.refl _⟩
    | tail _ last ih => exact GSLT.closure_step_trans ih last.closure
  · rintro ⟨z,steps,same⟩
    refine ReflTransGen.tail (ReflTransGen.lift' id (fun a b edge => ?_) _ _
      ((Meredith.multiStep_iff_reflTransGen _ _ _).mp steps)) (.inl same)
    obtain ⟨a',b',left,step,right⟩ := edge
    exact ((ReflTransGen.single (.inl left)).tail (.inr step)).tail (.inl right)

/-- At position `j` the whole `X` with part `x` can take the part `z` and keep its sort. -/
def Room (j : Nat) (X x z : P.State) : Prop := ∃ Z, Level X Z ∧ Parts j X x Z z

/-- A point of another sort is the part of no formed whole. -/
theorem no_room {j : Nat} {X x z : P.State} (other : ¬ Level x z) : ¬ Room j X x z :=
  fun ⟨_,_,parts⟩ => other parts.level

/-- A run of the part is a run of the whole, when the whole is formed at each
point which the run visits. -/
theorem lift_run {j : Nat} {X x y : P.State} (whole : Parts j X x X x)
    (run : ReflTransGen (fun a b => P.Link a b ∧ Room j X x b) x y) :
    ∃ Y, Level X Y ∧ Parts j X x Y y ∧ P.Within X Y := by
  induction run with
  | refl => exact ⟨X,.refl _,whole,.refl⟩
  | tail _ last ih =>
    obtain ⟨A,level,parts,through⟩ := ih
    obtain ⟨link,B,level',parts'⟩ := last
    have between := parts.between parts'
    have same := level.symm.trans level'
    exact ⟨B,level',parts',through.tail ⟨link.imp (between.convert same) between.step,same⟩⟩

/-- At position `j` a part can be exchanged for any other term of its sort. -/
def Replaces (P : Program) (j : Nat) : Prop :=
  ∀ X x : P.State, Parts j X x X x → ∀ z, Level x z → Room j X x z

theorem lift_within {j : Nat} {X x y : P.State} (free : P.Replaces j) (whole : Parts j X x X x)
    (run : P.Within x y) : ∃ Y, Level X Y ∧ Parts j X x Y y ∧ P.Within X Y := by
  refine lift_run whole ?_
  induction run with
  | refl => exact .refl
  | @tail b c before last ih =>
    exact ih.tail ⟨last.1,free X x whole c (Level.trans (Within.level before) last.2)⟩

/-- A run that keeps the sort of its start up to one turn, and has the sort of
its end from there on. -/
def Reading.turning (turn : P.State → P.State → Prop)
    (edge : ∀ {x y}, Edge P.view P.closed x y → turn x y)
    (path : ∀ {x y}, turn x y → P.Reaches x y) : Reading P where
  step x y := ∃ a b, P.Within x a ∧ turn a b ∧ P.Within b y
  single go := by
    obtain ⟨a,b,left,move,right⟩ := go
    exact ⟨a,b,.of_conversion left,edge move,.of_conversion right⟩
  path go := by
    obtain ⟨a,b,left,move,right⟩ := go
    have reaches {u v : P.State} (run : P.Within u v) : P.Reaches u v :=
      .of_closure (links_iff.mp (ReflTransGen.mono (fun _ _ h => h.1) _ _ run))
    exact ((reaches left).trans (path move)).trans (reaches right)
  around before go after := by
    obtain ⟨a,b,left,move,right⟩ := go
    exact ⟨a,b,(Within.of_conversion before).trans left,move,
      right.trans (Within.of_conversion after)⟩

/-- A step is sent to at least one step. The sort changes at most once, at a step. -/
def Reading.steady (P : Program) : Reading P :=
  .turning (Edge P.view P.closed) id fun go => .of_edge ⟨_,_,.refl _,go,.refl _⟩

theorem Reading.steady_run {x y : P.State} (go : (Reading.steady P).step x y) :
    P.sourceGraph.closure.Step x y := by
  obtain ⟨a,b,left,move,right⟩ := go
  have forget {u v : P.State} (run : P.Within u v) : ReflTransGen P.Link u v :=
    ReflTransGen.mono (fun _ _ h => h.1) _ _ run
  exact links_iff.mp (((forget left).tail (.inr move)).trans (forget right))

/-- A position carries the image of a step. A part can be exchanged for any
term of its sort, and the turn has to pass the position too. -/
theorem lift_turning {turn : P.State → P.State → Prop} {edge path} {j : Nat} {X x Y y : P.State}
    (free : P.Replaces j) (parts : Parts j X x Y y)
    (turns : ∀ {A a B b}, Parts j A a B b → Level X A → Level Y B → turn a b → turn A B)
    (go : (Reading.turning turn edge path).step x y) :
    (Reading.turning turn edge path).step X Y := by
  obtain ⟨a,b,left,move,right⟩ := go
  obtain ⟨A,one,first,before⟩ := lift_within free parts.start left
  obtain ⟨B,two,second⟩ := free Y y parts.symm.start b right.level.symm
  obtain ⟨Y',three,third,after⟩ := lift_within free second.symm.start right
  refine ⟨A,B,before,turns ((first.symm.trans parts).trans second) one two move,
    after.trans (Within.of_conversion ?_)⟩
  exact (third.symm.trans second.symm).convert (three.symm.trans two.symm) (.refl _)

/-- Let a question ask for the part of another at position `j`. When the part
has a true image, so has the whole. -/
theorem Reads.at_position {turn : P.State → P.State → Prop} {edge path} {x y : P.Claim} {j : Nat}
    (free : P.Replaces j) (inside : P.child (.inl j) x.val = some y.val)
    (turns : ∀ {A a B b : P.State}, Parts j A a B b → turn a b → turn A B)
    (read : Reads (.turning turn edge path) y) : Reads (.turning turn edge path) x := by
  have inside' := inside
  obtain ⟨site,_,rest⟩ := Option.bind_eq_some_iff.mp inside'
  obtain ⟨p,_,child⟩ := Option.bind_eq_some_iff.mp rest
  obtain ⟨⟨n,Γ,hs,g⟩,ok⟩ := x
  obtain ⟨⟨m,Δ,ks,g'⟩,formed⟩ := y
  cases g with
  | step a b =>
    obtain ⟨_,_,_,_,_,_,_,_,inner⟩ := Port.child_step.mp child
    obtain ⟨_,_,goal⟩ := under_step _ inner
    cases g' with
    | step u v =>
      obtain ⟨hx,hy⟩ := (Motion.step_points P.root (x := ⟨n,Γ,hs,a⟩) (y := ⟨n,Γ,hs,b⟩) rfl).mp ok
      obtain ⟨hu,hv⟩ :=
        (Motion.step_points P.root (x := ⟨m,Δ,ks,u⟩) (y := ⟨m,Δ,ks,v⟩) rfl).mp formed
      exact .step (x := ⟨_,hx⟩) (y := ⟨_,hy⟩) rfl <|
        lift_turning (x := ⟨_,hu⟩) (y := ⟨_,hv⟩) free ⟨_,_,rfl,rfl,inside⟩
          (fun parts _ _ => turns parts) ((Reads.step_iff rfl).mp read)
    | _ => cases goal
  | equation t u v =>
    obtain ⟨_,_,_,a,b,_,_,goal⟩ := Port.child_equation.mp child
    cases goal
    have proof := (Reads.other_iff (by simp [Motion.observe]) (by simp [Motion.observe])).mp read
    refine .proved (closed_by_use (use := .inl (.inl j,⟨_,ok⟩,[],⟨_,formed⟩,[])) ?_ ?_)
    · simp [grants,allows,permits,inside]
    · intro z mem
      obtain rfl := List.mem_singleton.mp mem
      exact proof
  | _ => simp [Port.child] at child

end Program

end IndCompiler.Contextual

namespace IndCompiler.Contextual.Program

open DependentJudgments
open Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation
open Motion (Query Endpoint fields)
open Motion.Display (compared agrees_iff compared_same)

variable {P : Program}

/-! ### Other displays of a run -/

section Displays

variable {n : Nat} {Γ : Context n} {hs ks : List (Call P.root.judgments n)}
  {a b c d : Endpoint n} {fuel : Nat}

/-- Another display of an endpoint: its sort and its term are each compared. -/
def Displayed (P : Program) (fuel : Nat) (a b : Endpoint n) : Prop :=
  (compared P.root fuel a.type b.type).isSome ∧ (compared P.root fuel a.value b.value).isSome

theorem Displayed.self (h : P.Displayed fuel a b) (c : Endpoint n) : P.Displayed fuel c c := by
  cases fuel with
  | zero => cases h.1
  | succ k => exact ⟨compared_same k _,compared_same k _⟩

private theorem Displayed.fields (left : P.Displayed fuel a c) (right : P.Displayed fuel b d) :
    ∀ p ∈ [(a.type,c.type),(a.value,c.value),(b.type,d.type),(b.value,d.value)],
      (compared P.root fuel p.1 p.2).isSome := by
  simp only [List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,implies_true,and_true]
  exact ⟨left.1,left.2,right⟩

/-- A formed endpoint stays formed when the same assumptions are listed differently. -/
theorem relist (one : Motion.AtPoint P.root ⟨n,Γ,hs,a⟩) (two : Motion.AtPoint P.root ⟨n,Γ,ks,b⟩) :
    Motion.AtPoint P.root ⟨n,Γ,ks,a⟩ :=
  List.forall_mem_append.mpr
    ⟨(List.forall_mem_append.mp two).1,(List.forall_mem_append.mp one).2⟩

private theorem closed_display {g h : Motion.Goal P.root.judgments n}
    {one : Motion.Typed P.root ⟨n,Γ,hs,g⟩} {two : Motion.Typed P.root ⟨n,Γ,ks,h⟩}
    (facts : ∀ q, q ∈ hs ↔ q ∈ ks) {ps} (seen : fields g h = some ps)
    (all : ∀ p ∈ ps, (compared P.root fuel p.1 p.2).isSome) (proof : P.closed ⟨_,one⟩) :
    P.closed ⟨_,two⟩ :=
  closed_of_shows ⟨fuel,agrees_iff.mpr ⟨rfl,facts,ps,seen,all⟩⟩ proof

variable {ha : Motion.AtPoint P.root ⟨n,Γ,hs,a⟩} {hb : Motion.AtPoint P.root ⟨n,Γ,hs,b⟩}
  {hc : Motion.AtPoint P.root ⟨n,Γ,ks,c⟩} {hd : Motion.AtPoint P.root ⟨n,Γ,ks,d⟩}

theorem edge_display (facts : ∀ q, q ∈ hs ↔ q ∈ ks) (left : P.Displayed fuel a c)
    (right : P.Displayed fuel b d) (go : Edge P.view P.closed ⟨_,ha⟩ ⟨_,hb⟩) :
    Edge P.view P.closed ⟨_,hc⟩ ⟨_,hd⟩ := by
  obtain ⟨⟨q,ok⟩,seen,proof⟩ := go
  obtain rfl : q = ⟨n,Γ,hs,.step a b⟩ := step_question_unique ((P.view_step ..).mp seen) rfl
  let goal : P.Claim := ⟨⟨n,Γ,ks,.step c d⟩,(Motion.step_points P.root rfl).mpr ⟨hc,hd⟩⟩
  exact ⟨goal,(P.view_step ..).mpr rfl,
    closed_display facts rfl (left.fields right) proof⟩

theorem conversion_display (facts : ∀ q, q ∈ hs ↔ q ∈ ks) (left : P.Displayed fuel a c)
    (right : P.Displayed fuel b d) (types : a.type = b.type) (others : c.type = d.type)
    (same : P.sourceGraph.Equiv ⟨_,ha⟩ ⟨_,hb⟩) : P.sourceGraph.Equiv ⟨_,hc⟩ ⟨_,hd⟩ := by
  obtain ⟨one,seen⟩ := equation_question (x := ⟨_,ha⟩) (y := ⟨_,hb⟩) rfl rfl types
  obtain ⟨two,goal⟩ := equation_question (x := ⟨_,hc⟩) (y := ⟨_,hd⟩) rfl rfl others
  refine (P.law_iff ⟨_,two⟩ goal).mpr (closed_display (fuel := fuel) facts rfl (fun p mem => ?_)
    ((P.law_iff ⟨_,one⟩ seen).mp same))
  exact left.fields right p (by simp only [List.mem_cons] at mem ⊢; tauto)

theorem Displayed.conversion (h : P.Displayed fuel a b) (types : a.type = b.type)
    {ha : Motion.AtPoint P.root ⟨n,Γ,hs,a⟩} {hb : Motion.AtPoint P.root ⟨n,Γ,hs,b⟩} :
    P.sourceGraph.Equiv ⟨_,hb⟩ ⟨_,ha⟩ :=
  conversion_display (ha := ha) (fun _ => Iff.rfl) h (h.self a) rfl types.symm (.refl _)

private theorem path_display (facts : ∀ q, q ∈ hs ↔ q ∈ ks) (left : P.Displayed fuel a c)
    (right : P.Displayed fuel b d) {q : P.Claim}
    (seen : Motion.observe q.val = .path ⟨n,Γ,hs,a⟩ ⟨n,Γ,hs,b⟩) (proof : P.closed q) :
    P.Reaches ⟨_,hc⟩ ⟨_,hd⟩ := by
  obtain ⟨⟨m,Δ,ls,g⟩,ok⟩ := q
  cases g with
  | path u v =>
    cases seen
    let goal : P.Claim := ⟨⟨n,Γ,ks,.path c d⟩,(Motion.path_points rfl).mpr ⟨hc,hd⟩⟩
    exact .of_path (q := goal) rfl (closed_display facts rfl (left.fields right) proof)
  | _ => cases seen

/-- A chain of paths can start and end at other displays of its endpoints. -/
theorem reaches_display {left right : Nat} (facts : ∀ q, q ∈ hs ↔ q ∈ ks)
    (first : P.Displayed left a c) (last : P.Displayed right b d)
    (go : P.Reaches ⟨_,ha⟩ ⟨_,hb⟩) : P.Reaches ⟨_,hc⟩ ⟨_,hd⟩ := by
  have loop {e : Endpoint n} (he : Motion.AtPoint P.root ⟨n,Γ,ks,e⟩) :
      P.closed ⟨⟨n,Γ,ks,.path e e⟩,(Motion.path_points rfl).mpr ⟨he,he⟩⟩ :=
    (P.found_iff _).mp (P.path_of_steps (x := ⟨_,he⟩) (y := ⟨_,he⟩) _ rfl .refl)
  have along (z : P.State) (run : P.Reaches ⟨_,ha⟩ z) : ∃ e, z.val = ⟨n,Γ,hs,e⟩ ∧
      ∀ he, P.Reaches ⟨_,relist ha hc⟩ ⟨⟨n,Γ,ks,e⟩,he⟩ := by
    induction run with
    | refl => exact ⟨a,rfl,fun _ => .refl⟩
    | @tail y z _ edge ih =>
      obtain ⟨e,here,run⟩ := ih
      obtain ⟨⟨⟨m,Δ,ls,g⟩,ok⟩,seen,proof⟩ := edge
      cases g with
      | path u v =>
        obtain ⟨l,r⟩ := Shape.path.inj seen
        cases l.trans here
        refine ⟨v,r.symm,fun he => ?_⟩
        have mid := ((Motion.path_points (x := ⟨n,Γ,hs,_⟩) (y := ⟨n,Γ,hs,v⟩) rfl).mp ok).1
        exact ReflTransGen.trans (run (relist mid hc)) (path_display (fuel := 1) facts
          ⟨compared_same 0 _,compared_same 0 _⟩ ⟨compared_same 0 _,compared_same 0 _⟩ rfl proof)
      | _ => cases seen
  obtain ⟨_,same,run⟩ := along _ go
  cases same
  exact ((path_display (hc := hc) (hd := relist ha hc) (fun _ => Iff.rfl) first (first.self a) rfl
    (loop (relist ha hc))).trans (run (relist hb hd))).trans
      (path_display (fun _ => Iff.rfl) (last.self b) last rfl (loop (relist hb hd)))

/-- A term of a sort is also a term of each other display of that sort. -/
def Retypes (P : Program) : Prop :=
  ∀ {n : Nat} {Γ : Context n} {hs ks : List (Call P.root.judgments n)} {a b : Endpoint n}
    {fuel : Nat}, Motion.AtPoint P.root ⟨n,Γ,hs,a⟩ → Motion.AtPoint P.root ⟨n,Γ,ks,b⟩ →
      (compared P.root fuel a.type b.type).isSome →
        Motion.AtPoint P.root ⟨n,Γ,ks,⟨b.type,a.value⟩⟩

private theorem retyped {T U : Term n} (types : (compared P.root fuel T U).isSome) (v : Term n) :
    P.Displayed fuel ⟨T,v⟩ ⟨U,v⟩ := by
  cases fuel with
  | zero => cases types
  | succ k => exact ⟨types,compared_same k _⟩

private theorem within_display (retypes : P.Retypes) (facts : ∀ q, q ∈ hs ↔ q ∈ ks)
    (types : (compared P.root fuel a.type c.type).isSome)
    (hc : Motion.AtPoint P.root ⟨n,Γ,ks,c⟩) {z : P.State} (run : P.Within ⟨_,ha⟩ z) :
    ∃ v, z.val = ⟨n,Γ,hs,⟨a.type,v⟩⟩ ∧
      ∀ one two, P.Within ⟨⟨n,Γ,ks,⟨c.type,a.value⟩⟩,one⟩ ⟨⟨n,Γ,ks,⟨c.type,v⟩⟩,two⟩ := by
  induction run with
  | refl => exact ⟨a.value,rfl,fun _ _ => .refl⟩
  | @tail y z _ last ih =>
    obtain ⟨v,here,run⟩ := ih
    obtain ⟨link,w,there⟩ := last
    obtain ⟨y,hy⟩ := y
    obtain ⟨z,hz⟩ := z
    obtain rfl : y = _ := here
    obtain rfl : z = _ := there
    refine ⟨w,rfl,fun one two => (run one (retypes hy hc types)).tail ⟨?_,w,rfl⟩⟩
    exact link.imp (conversion_display facts (retyped types v) (retyped types w) rfl rfl)
      (edge_display facts (retyped types v) (retyped types w))

/-- A steady run can start and end at other displays of its endpoints, when a
term of a sort is a term of each display of the sort. -/
theorem steady_display (retypes : P.Retypes) {left right : Nat} (facts : ∀ q, q ∈ hs ↔ q ∈ ks)
    (first : P.Displayed left a c) (last : P.Displayed right b d)
    (go : (Reading.steady P).step ⟨_,ha⟩ ⟨_,hb⟩) : (Reading.steady P).step ⟨_,hc⟩ ⟨_,hd⟩ := by
  obtain ⟨⟨x,hx⟩,⟨y,hy⟩,before,move,after⟩ := go
  obtain ⟨u,here,opening⟩ := within_display retypes facts first.1 hc before
  obtain rfl : x = _ := here
  obtain ⟨v,there⟩ := (Within.level after).symm
  obtain rfl : y = ⟨n,Γ,hs,⟨b.type,v⟩⟩ := there
  obtain ⟨w,same,closing⟩ := within_display (a := ⟨b.type,v⟩) retypes facts last.1 hd after
  obtain rfl : b.value = w := congrArg Endpoint.value (show b = ⟨b.type,w⟩ by simpa using same)
  have start : Motion.AtPoint P.root ⟨n,Γ,ks,⟨c.type,a.value⟩⟩ := retypes ha hc first.1
  have finish : Motion.AtPoint P.root ⟨n,Γ,ks,⟨d.type,b.value⟩⟩ := retypes hb hd last.1
  have turn : Motion.AtPoint P.root ⟨n,Γ,ks,⟨c.type,u⟩⟩ := retypes hx hc first.1
  have next : Motion.AtPoint P.root ⟨n,Γ,ks,⟨d.type,v⟩⟩ := retypes hy hd last.1
  have mid : Motion.AtPoint P.root ⟨n,Γ,ks,⟨b.type,v⟩⟩ := relist hy hd
  have one : P.Displayed left ⟨c.type,a.value⟩ c := ⟨(first.self c).1,first.2⟩
  have two : P.Displayed right ⟨d.type,b.value⟩ d := ⟨(last.self d).1,last.2⟩
  refine ⟨⟨_,turn⟩,⟨_,next⟩,(Within.of_conversion (one.conversion (ha := start) rfl)).trans
    (opening start turn),?_,(closing next finish).trans
      (Within.of_conversion (.symm _ _ (two.conversion (ha := finish) rfl)))⟩
  exact edge_display (ha := turn) (hb := mid) (fun _ => Iff.rfl)
    ((retyped last.1 v).self _) (retyped last.1 v)
      (edge_display facts (retyped first.1 u) ((retyped first.1 u).self _) move)

end Displays

/-- A statement displayed by a true one is true, if a run can be displayed again. -/
theorem Reads.displayed {R : Reading P}
    (ends : ∀ {n : Nat} {Γ : Context n} {hs ks : List (Call P.root.judgments n)}
      {a b c d : Endpoint n} {fuel : Nat} {ha hb hc hd}, (∀ q, q ∈ hs ↔ q ∈ ks) →
        P.Displayed fuel a c → P.Displayed fuel b d →
          R.step ⟨⟨n,Γ,hs,a⟩,ha⟩ ⟨⟨n,Γ,hs,b⟩,hb⟩ → R.step ⟨⟨n,Γ,ks,c⟩,hc⟩ ⟨⟨n,Γ,ks,d⟩,hd⟩)
    {r q : P.Claim} (shown : Shows r q) (read : Reads R r) : Reads R q := by
  have keep := closed_of_shows shown
  obtain ⟨fuel,ok⟩ := shown
  obtain ⟨⟨n,Γ,hs,g⟩,one⟩ := r
  obtain ⟨q,two⟩ := q
  obtain ⟨h,ks,_,rfl,_⟩ := Motion.Display.agrees_sound P.root ok
  obtain ⟨_,facts,ps,seen,all⟩ := agrees_iff.mp ok
  cases g with
  | step a b =>
    cases h with
    | step c d =>
      cases seen
      simp only [List.forall_mem_cons] at all
      obtain ⟨ha,hb⟩ :=
        (Motion.step_points P.root (x := ⟨n,Γ,hs,a⟩) (y := ⟨n,Γ,hs,b⟩) rfl).mp one
      obtain ⟨hc,hd⟩ :=
        (Motion.step_points P.root (x := ⟨n,Γ,ks,c⟩) (y := ⟨n,Γ,ks,d⟩) rfl).mp two
      exact .step (x := ⟨_,hc⟩) (y := ⟨_,hd⟩) rfl (ends facts
        ⟨all.1,all.2.1⟩ ⟨all.2.2.1,all.2.2.2.1⟩
        ((Reads.step_iff (x := ⟨_,ha⟩) (y := ⟨_,hb⟩) rfl).mp read))
    | _ => cases seen
  | path a b =>
    cases h with
    | path c d =>
      cases seen
      simp only [List.forall_mem_cons] at all
      obtain ⟨ha,hb⟩ := (Motion.path_points (x := ⟨n,Γ,hs,a⟩) (y := ⟨n,Γ,hs,b⟩) rfl).mp one
      obtain ⟨hc,hd⟩ := (Motion.path_points (x := ⟨n,Γ,ks,c⟩) (y := ⟨n,Γ,ks,d⟩) rfl).mp two
      exact .path (x := ⟨_,hc⟩) (y := ⟨_,hd⟩) rfl (reaches_display facts ⟨all.1,all.2.1⟩
        ⟨all.2.2.1,all.2.2.2.1⟩ ((Reads.path_iff (x := ⟨_,ha⟩) (y := ⟨_,hb⟩) rfl).mp read))
    | _ => cases seen
  | _ => exact .proved (keep ((Reads.other_iff (by simp [Motion.observe])
      (by simp [Motion.observe])).mp read))

/-- Paths can be displayed again without a condition. -/
theorem Reads.displayed_any {r q : P.Claim} (shown : Shows r q) (read : Reads (.any P) r) :
    Reads (.any P) q :=
  read.displayed (fun facts first last go => reaches_display facts first last go) shown

/-- Steady runs can be displayed again when terms can be retyped. -/
theorem Reads.displayed_steady (retypes : P.Retypes) {r q : P.Claim} (shown : Shows r q)
    (read : Reads (.steady P) r) : Reads (.steady P) q :=
  read.displayed (fun facts first last go => steady_display retypes facts first last go) shown

/-- Convertible sorts have the same terms. -/
theorem retypes_of_conversion (computed : ∀ {n : Nat} {Γ : Context n}
    {hs ks : List (Call P.root.judgments n)} {a b : Endpoint n} {fuel : Nat},
      Motion.AtPoint P.root ⟨n,Γ,hs,a⟩ → Motion.AtPoint P.root ⟨n,Γ,ks,b⟩ →
        (compared P.root fuel a.type b.type).isSome →
          Conv (rules P.root.entry).headEq a.type b.type (rules P.root.entry).computation) :
    P.Retypes := by
  intro n Γ hs ks a b fuel one two same
  obtain ⟨facts,ends⟩ := List.forall_mem_append.mp two
  have typed (x : Endpoint n) (ok : Valid P.root.entry (x.requirements Γ)) :
      FormationSensitive.Judgment (rules P.root.entry) Γ x.value x.type :=
    (DependentFormation.answers_iff (P := program P.root.entry) (.check _)).mp
      (ok (.field Γ x.value x.type) (by simp [Endpoint.requirements]))
  have term := typed a (List.forall_mem_append.mp one).2
  obtain ⟨u,level,sort⟩ :=
    (typed b ends).regularity (DependentFormation.regular P.root.entry.registration)
  refine List.forall_mem_append.mpr ⟨facts,fun q mem => ?_⟩
  simp only [Endpoint.requirements,List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl | rfl
  · exact ends (.scope (.snoc Γ b.type)) (by simp [Endpoint.requirements])
  · exact (DependentFormation.answers_iff (P := program P.root.entry) (.check _)).mpr
      ⟨term.context,.conv term.typing sort.typing level (computed one two same)⟩

end IndCompiler.Contextual.Program

namespace IndCompiler.Contextual

open DependentJudgments
open Mettapedia.GSLT.LanguageDef
open Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation
open Motion (Query Endpoint)
open ModuleSource.MovementTelescopes (Site)

/-! ### Fields that no other type mentions -/

theorem arguments_applied {k n : Nat} (σ : Assignment k n) (t : Term n) (rest : List (Term n)) :
    arguments (DependentSignatures.ConstructorImage.applyAll σ t) rest =
      arguments t (forward σ ++ rest) := by
  induction k generalizing rest with
  | zero => simp [DependentSignatures.ConstructorImage.applyAll,forward]
  | succ k ih =>
    have split : forward σ = forward (fun i => σ i.succ) ++ [σ 0] := by
      rw [forward,List.ofFn_succ',List.concat_eq_append,Fin.rev_last]
      simp only [Fin.rev_castSucc]
      rfl
    rw [DependentSignatures.ConstructorImage.applyAll,arguments,ih,split,List.append_assoc]
    rfl

theorem unpack_apply {n : Nat} (i : ConstructorNames.Interpretation)
    (σ : Assignment i.before.arity n) : unpack i (ConstructorNames.apply i σ) = some σ := by
  have fields : arguments (ConstructorNames.apply i σ) [] = forward (i.change.move σ) := by
    unfold ConstructorNames.apply DependentSignatures.ConstructorImage.invoke
    rw [arguments_applied]
    simp [arguments]
    rfl
  unfold unpack
  rw [fields,(vector_iff _ _).mpr rfl]
  simp [DependentSignatures.TelescopePermutation.move,guard]

/-- The arguments of a typed application have the types of their fields. The
application of other arguments with the same result type has the same type. -/
theorem constructor_fields {e visible : Entry} {position : Option Nat}
    {i : ConstructorNames.Interpretation} (seen : e.atPosition position = some visible)
    (member : i ∈ visible.view) {n : Nat} {Γ : Context n} {σ : Assignment i.before.arity n}
    {T : Term n}
    (typed : FormationSensitive.Judgment (rules e) Γ (ConstructorNames.apply i σ) T) :
    FormationSensitive.CtxMor (rules e) i.before.arguments Γ σ ∧
      ∀ τ : Assignment i.before.arity n,
        FormationSensitive.CtxMor (rules e) i.before.arguments Γ τ →
          subst τ i.before.result = subst σ i.before.result →
            FormationSensitive.Typing (rules e) Γ (ConstructorNames.apply i τ) T := by
  have known : (rules e).constantType i.name = some i.after.type := by
    obtain ⟨j,rfl⟩ := List.mem_iff_get.mp member
    have installed := visible.registered j
    rw [Entry.same_program seen] at installed
    obtain ⟨idx,actual⟩ := List.mem_iff_get.mp installed
    have source := (program e).registered idx
    rwa [actual] at source
  have shape := DependentSignatures.ConstructorImage.interpreted i.name i.change σ
  have applied := typed.typing
  change FormationSensitive.Typing (rules e) Γ
    (DependentSignatures.ConstructorImage.invoke i.name i.change.slots σ) T at applied
  rw [shape] at applied
  have root := FormationSensitive.DeclarationSpine.ofObservedTelescope i.after.arguments
    i.after.result (i.change.move σ) known applied
  obtain ⟨fields,_,_,replay⟩ := FormationSensitive.DeclarationSpine.recoverTelescope
    (DependentFormation.regular e.registration)
    (EmptyRootConversion.piConversionBoundary (rules e) rfl LevelTower.headEq_symmetric)
    typed.context i.after.arguments i.after.result (i.change.move σ) root applied
  refine ⟨(i.change.typed_iff _ _ _).mp fields,fun τ ok same => replay ?_⟩
  have result := (ConstructorNames.typed i root ok).typing
  rwa [same,← i.change.conclusion σ] at result

theorem Port.field_visible {p : Port} {e : Entry} {site : Site}
    {i : ConstructorNames.Interpretation} {k : Fin i.before.arity}
    (found : p.field e site = some ⟨i,k⟩) : ∃ visible,
      e.atPosition (some site.afterObjects) = some visible ∧ i ∈ visible.view := by
  simp only [field,bind,pure,Option.bind_eq_some_iff] at found
  obtain ⟨visible,seen,i',here,_,_,_,_,_,_,_,_,_,_,last⟩ := found
  split at last
  · cases last
    exact ⟨visible,seen,List.mem_of_find?_eq_some here⟩
  · contradiction

/-- A formed point: its assumptions are formed, and its term has its sort. -/
theorem formed_iff {T : Motion.Theory} {n : Nat} {Γ : Context n}
    {hs : List (Call T.judgments n)} {a : Endpoint n} :
    Motion.AtPoint T ⟨n,Γ,hs,a⟩ ↔ Valid T.entry (hs.flatMap (Call.requirements Γ)) ∧
      FormationSensitive.ContextFormation (rules T.entry) (.snoc Γ a.type) ∧
        FormationSensitive.Judgment (rules T.entry) Γ a.value a.type := by
  refine List.forall_mem_append.trans (and_congr_right fun _ =>
    ((replay_iff _ _).symm.trans (Endpoint.checked T.entry Γ a)).trans
      (and_congr_right fun _ => ?_))
  exact ⟨fun h => ⟨h.1,h.2⟩,fun h => ⟨h.context,h.typing⟩⟩

/-- A field under binders can be filled with any other term of the sort inside. -/
theorem under_fill {e : Entry} {ds : Signature} (k : Nat) {n m : Nat} {Γ : Context n}
    {hs : List (Call ds n)} {a : Endpoint n} {Δ : Context m} {ks : List (Call ds m)}
    {u : Endpoint m} (inside : under k Γ hs a a = some ⟨m,Δ,ks,.step u u⟩)
    (sort : ∃ l, (rules e).isUniverse l ∧ FormationSensitive.Typing (rules e) Γ a.type (.head l))
    {v : Term m} (filled : FormationSensitive.Typing (rules e) Δ v u.type) :
    ∃ b, FormationSensitive.Typing (rules e) Γ b a.type ∧
      under k Γ hs a ⟨a.type,b⟩ = some ⟨m,Δ,ks,.step u ⟨u.type,v⟩⟩ := by
  induction k generalizing n with
  | zero =>
    cases inside
    exact ⟨v,filled,rfl⟩
  | succ k ih =>
    obtain ⟨A,B,C,x,y,rfl,same,rest⟩ := under_succ.mp inside
    cases same
    obtain ⟨l,level,formed⟩ := sort
    obtain ⟨_,s,_,_,_,body,high,_⟩ := formed.piFormation
    obtain ⟨b,typed,opened⟩ := ih rest ⟨s,high,body⟩
    exact ⟨.lam b,.lamIntro formed level typed,under_succ.mpr ⟨_,_,_,_,_,rfl,rfl,opened⟩⟩

theorem erase_agrees {n m : Nat} {σ τ : Assignment n m} {j : Fin n}
    (same : ∀ k, k ≠ j → σ k = τ k) :
    (forward σ).eraseIdx j.rev.val = (forward τ).eraseIdx j.rev.val := by
  have at_index (i : Nat) (off : i ≠ j.rev.val) : (forward σ)[i]? = (forward τ)[i]? := by
    simp only [forward,List.getElem?_ofFn]
    split
    · rw [same _ fun eq => off (by rw [← eq,Fin.rev_rev])]
    · rfl
  apply List.ext_getElem?
  intro i
  simp only [List.getElem?_eraseIdx]
  split
  · exact at_index i (by omega)
  · exact at_index (i+1) (by omega)

/-- No other field and not the result has a type that mentions the field. -/
def Independent (i : ConstructorNames.Interpretation) (k : Fin i.before.arity) : Prop :=
  k ∉ i.before.result.freeVariables ∧ ∀ l, k ∉ (i.before.arguments.lookup l).freeVariables

namespace Program

variable {P : Program}

/-- When no other type mentions the field at a position, its part can be
exchanged for any other term of the same sort. -/
theorem replaces_of_independent {j : Nat} (alone : ∀ site p i k,
    P.source.sites[j]? = some site → position site = some p →
      p.field P.root.entry site = some ⟨i,k⟩ → Independent i k) : P.Replaces j := by
  intro X x whole z level
  obtain ⟨site,p,n,Γ,hs,a,b,m,Δ,ks,u,v,here,port,xw,yw,xp,yp,child⟩ := whole.written
  cases xw.symm.trans yw
  cases xp.symm.trans yp
  obtain ⟨i,k,left,right,found,one,two,_,inner⟩ := Port.child_step.mp child
  cases one.symm.trans two
  obtain ⟨X,hX⟩ := X
  obtain ⟨x,hx⟩ := x
  obtain ⟨z,hz⟩ := z
  obtain rfl : X = _ := xw
  obtain rfl : x = _ := xp
  obtain ⟨w,same⟩ := level
  obtain rfl : z = ⟨m,Δ,ks,⟨u.type,w⟩⟩ := same
  obtain ⟨facts,scope,typed⟩ := formed_iff.mp hX
  have filled := (formed_iff.mp hz).2.2
  have shape := unpack_head _ _ _ one
  rw [← shape] at typed
  obtain ⟨visible,seen,member⟩ := Port.field_visible found
  obtain ⟨fields,replay⟩ := constructor_fields seen member typed
  obtain ⟨t,other,opened⟩ := under_fill (e := P.root.entry) p.width inner
    ((fields k).regularity (DependentFormation.regular P.root.entry.registration) typed.context)
      filled.typing
  obtain ⟨result,types⟩ := alone site p i k here port found
  let τ : Assignment i.before.arity n := Function.update left k t
  have off (l) (differ : l ≠ k) : τ l = left l := Function.update_of_ne differ _ _
  have keep (s : Term i.before.arity) (free : k ∉ s.freeVariables) : subst τ s = subst left s :=
    (subst_eq_iff_agree_freeVariables s τ left).mpr
      fun l mem => off l (by rintro rfl; exact free mem)
  have result := replay τ (fun l => by
    rw [keep _ (types l)]
    by_cases same : l = k
    · subst same
      simpa [τ] using other
    · rw [off l same]
      exact fields l) (keep _ result)
  have formed : Motion.AtPoint P.root ⟨n,Γ,hs,⟨a.type,ConstructorNames.apply i τ⟩⟩ :=
    formed_iff.mpr ⟨facts,scope,typed.context,result⟩
  refine ⟨⟨_,formed⟩,⟨_,rfl⟩,⟨n,Γ,hs,.step a ⟨a.type,ConstructorNames.apply i τ⟩⟩,
    ⟨m,Δ,ks,.step u ⟨u.type,w⟩⟩,rfl,rfl,?_⟩
  refine Option.bind_eq_some_iff.mpr ⟨site,here,Option.bind_eq_some_iff.mpr ⟨p,port,?_⟩⟩
  refine Port.child_step.mpr ⟨i,k,left,τ,found,one,unpack_apply i τ,?_,?_⟩
  · rw [← Port.field_slot found]
    exact erase_agrees fun l differ => (off l differ).symm
  · rw [keep _ (types k)]
    simpa [τ] using opened

end Program
end IndCompiler.Contextual

/-! ### Terms without collections -/

namespace DependentJudgments.Motion.Display

open Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation
open Mettapedia.OSLF.MeTTaIL.Syntax (CollType)
open ConstructorNames (collLit collNilName collConsName collOf?)

/-- Give the constants bodies, and those of collections bodies that forget
the members. -/
def forget (bodies : ConstantExpansion.Bodies Tower.Head) : ConstantExpansion.Bodies Tower.Head :=
  fun c =>
    if (collOf? collNilName c).isSome then .lam (.head (.sort Tower.zero))
    else if (collOf? collConsName c).isSome then .lam (.lam (.lam (.head (.sort Tower.zero))))
    else bodies c

/-- A term with those bodies in place of its constants. -/
abbrev outline {n : Nat} (bodies : ConstantExpansion.Bodies Tower.Head) (x : Term n) : Term n :=
  ConstantExpansion.expand (forget bodies) x

variable {T : Theory} {n : Nat} (bodies : ConstantExpansion.Bodies Tower.Head)

theorem literal_forgets (k : CollType) (a : Term n) (xs : List (Term n)) :
    Conv Tower.rules.headEq (outline bodies (collLit k a xs)) (.head (.sort Tower.zero))
      Tower.rules.computation := by
  cases xs with
  | nil =>
    have body : forget bodies (collNilName k) = .lam (.head (.sort Tower.zero)) := by simp [forget]
    change Conv _ (.app (liftClosed (forget bodies (collNilName k))) (outline bodies a)) _ _
    rw [body]
    exact .rel _ _ (.betaPi _ _)
  | cons x xs =>
    have other : collOf? collNilName (collConsName k) = none := by
      cases k <;> simp [collOf?,collNilName,collConsName]
    have body : forget bodies (collConsName k) = .lam (.lam (.lam (.head (.sort Tower.zero)))) := by
      simp [forget,other]
    change Conv _ (.app (.app (.app (liftClosed (forget bodies (collConsName k)))
      (outline bodies a)) (outline bodies x)) (outline bodies (collLit k a xs))) _ _
    rw [body]
    refine .trans _ _ _
      (Conv.congApp (Conv.congApp (.rel _ _ (.betaPi _ _)) (.refl _)) (.refl _)) ?_
    refine .trans _ _ _ (Conv.congApp (.rel _ _ (.betaPi _ _)) (.refl _)) ?_
    exact .rel _ _ (.betaPi _ _)

/-- Ordinary constructors do not change the structural computation.
Only a declared carrier algebra can collapse applications. -/
def plainTerms (T : Theory) := (declared T).all (·.algebra?.isNone)

theorem no_reduction (plain : plainTerms T) {r} (mem : r ∈ declared T) (x : Term n) :
    reduceCarrier T r x = none := by
  have absent := Option.isNone_iff_eq_none.mp (List.all_eq_true.mp plain r mem)
  simp [reduceCarrier,absent]

theorem Related.retarget {U : Theory} (plain : plainTerms T) {x y : Term n}
    (h : Related T x y) : Related U x y := by
  induction h with
  | computation h => exact .computation h
  | same => exact .same _
  | trans _ _ left right => exact .trans left right
  | symm _ ih => exact .symm ih
  | app _ _ f x => exact .app f x
  | lam _ body => exact .lam body
  | bag _ perm => exact .bag _ perm
  | set _ mem => exact .set _ mem
  | collapse source one => simp [no_reduction plain source] at one

/-- Without carriers that flatten, two displays are convertible once the
members of collections are forgotten. -/
theorem related_forgets (plain : plainTerms T) {x y : Term n} (h : Related T x y) :
    Conv Tower.rules.headEq (outline bodies x) (outline bodies y) Tower.rules.computation := by
  induction h with
  | computation h =>
    exact ConstantExpansion.conv_expand (source := Tower.rules.computation) _
      (fun bad => bad.elim) h
  | same => exact .refl _
  | trans _ _ first second => exact .trans _ _ _ first second
  | symm _ ih => exact .symm _ _ ih
  | app _ _ hf hx => exact Conv.congApp hf hx
  | lam _ ih => exact Conv.congLam ih
  | bag a _ => exact .trans _ _ _ (literal_forgets ..) (.symm _ _ (literal_forgets ..))
  | set a _ => exact .trans _ _ _ (literal_forgets ..) (.symm _ _ (literal_forgets ..))
  | collapse source one => simp [no_reduction plain source] at one

section Comparison

variable {U : Theory}

theorem shrink_plain (plain : plainTerms T) {n : Nat} (x y : Term n) (next) :
    shrink T x y next = none := by
  apply List.findSome?_eq_none_iff.mpr
  intro r _
  split
  · rfl
  · rename_i z eq
    rw [no_reduction plain r.property] at eq
    contradiction

theorem carrier_plain (plain : plainTerms T) (fuel : Nat) {n : Nat} (x y : Term n) (next) :
    computedCarrier T fuel x y next = none := by
  unfold computedCarrier
  simp only [shrink_plain plain]
  split
  · cases ConstructorNames.unfoldCollLit _ <;> simp
  · rfl

theorem members_plain {n : Nat} (x y : Term n) :
    (members? T x y).isSome = (members? U x y).isSome := by
  unfold members?
  split <;> first | rfl | (split <;> simp_all)

theorem converted_plain (fuel : Nat) {n : Nat} (x y : Term n) :
    (convertedMembers T fuel x y).isSome = (convertedMembers U fuel x y).isSome := by
  unfold convertedMembers
  cases ConstructorNames.unfoldCollLit x with
  | none => rfl
  | some =>
    cases ConstructorNames.unfoldCollLit y with
    | none => rfl
    | some =>
      have keep {α β : Type} (o : Option α) (g : α → β) :
          (o.bind fun a => some (g a)).isSome = o.isSome := by cases o <;> rfl
      have drop {α β : Type} (o : Option α) :
          (o.bind fun _ => (none : Option β)).isSome = false := by cases o <;> rfl
      simp only [bind,pure]
      split
      · rw [keep,keep]
        exact members_plain _ _
      · rw [drop,drop]

/-- Without carrier algebras both theories use the same display computation. -/
theorem compare_plain (one : plainTerms T) (two : plainTerms U) (fuel : Nat) :
    ∀ {n : Nat} (x y : Term n), (compare T fuel x y).isSome → (compare U fuel x y).isSome := by
  induction fuel with
  | zero => intro n x y h; cases h
  | succ k ih =>
    intro n x y h
    have either {α : Type} (a b : Option α) : (a <|> b).isSome = (a.isSome || b.isSome) := by
      cases a <;> rfl
    rw [compare] at h ⊢
    by_cases same : x = y
    · simp [same]
    by_cases computed : agreesAt (k+1) x y
    · simp [same,computed]
    rw [dite_eq_right same,dite_eq_right computed] at h ⊢
    simp only [shrink_plain one,carrier_plain one,shrink_plain two,carrier_plain two,
      Option.map_none,either,Bool.or_eq_true,members_plain (T := T) (U := U),
      converted_plain (T := T) (U := U)] at h ⊢
    refine h.imp id (Or.imp id ?_)
    simp only [Option.isSome_none,Bool.false_eq_true,false_or]
    split
    · intro h
      simp only [bind,pure,Option.isSome_bind,Option.any_eq_true] at h
      obtain ⟨_,first,_,second,_⟩ := h
      obtain ⟨_,left⟩ := Option.isSome_iff_exists.mp (ih _ _ (by rw [first]; rfl))
      obtain ⟨_,right⟩ := Option.isSome_iff_exists.mp (ih _ _ (by rw [second]; rfl))
      simp [left,right]
    · intro h
      simp only [bind,pure,Option.isSome_bind,Option.any_eq_true] at h
      obtain ⟨_,first,_⟩ := h
      obtain ⟨_,left⟩ := Option.isSome_iff_exists.mp (ih _ _ (by rw [first]; rfl))
      simp [left]
    · exact id

end Comparison

end DependentJudgments.Motion.Display

namespace IndCompiler.Contextual.Program

open DependentJudgments
open Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation
open Motion (Query observe InstanceAt Endpoint)
open Motion.Display (forget outline related_forgets)
open ConstructorNames (collNilName collConsName collOf?)

/-- Comparison at two formed sorts gives a conversion when the language
has neither carrier equations nor collection heads. -/
theorem converted_sorts {P : Program} (plain : Motion.Display.plainTerms P.root)
    (empty : ∀ k, (rules P.root.entry).constantType (collNilName k) = none ∧
      (rules P.root.entry).constantType (collConsName k) = none)
    {n : Nat} {Γ : Context n} {hs ks : List (Call P.root.judgments n)} {a b : Endpoint n}
    {fuel : Nat} (one : Motion.AtPoint P.root ⟨n,Γ,hs,a⟩) (two : Motion.AtPoint P.root ⟨n,Γ,ks,b⟩)
    (same : (Motion.Display.compared P.root fuel a.type b.type).isSome) :
    Conv Tower.rules.headEq a.type b.type Tower.rules.computation := by
  have fixed {Δ : Context n} {t u : Term n}
      (typed : FormationSensitive.Typing (rules P.root.entry) Δ t u) :
      outline (fun c => .const c) t = t := by
    refine typed.expand_eq_of_declared_constants _ fun c known => ?_
    have away {role} (undeclared : ∀ k, (rules P.root.entry).constantType (role k) = none) :
        collOf? role c = none := by
      cases seen : collOf? role c with
      | none => rfl
      | some k => exact absurd (ConstructorNames.collOf?_eq_some seen ▸ undeclared k) known
    simp [forget,away fun k => (empty k).1,away fun k => (empty k).2]
  obtain ⟨⟨related⟩,_⟩ := Option.isSome_iff_exists.mp same
  have converted := related_forgets (fun c => .const c) plain related
  obtain ⟨_,_,left⟩ := ((formed_iff.mp one).2.2).regularity
    (DependentFormation.regular P.root.entry.registration)
  obtain ⟨_,_,right⟩ := ((formed_iff.mp two).2.2).regularity
    (DependentFormation.regular P.root.entry.registration)
  rwa [fixed left.typing,fixed right.typing] at converted

theorem retypes_of_plain {P : Program} (plain : Motion.Display.plainTerms P.root)
    (empty : ∀ k, (rules P.root.entry).constantType (collNilName k) = none ∧
      (rules P.root.entry).constantType (collConsName k) = none) : P.Retypes :=
  retypes_of_conversion (converted_sorts plain empty)

end IndCompiler.Contextual.Program

namespace IndCompiler.Contextual

open DependentJudgments

/-- Only equations are asked inside the field of a constructor. -/
theorem equationContext_equation {T : Motion.Theory} {i w : Nat} {q r : Motion.Query T}
    (inside : equationContext T i q = some (w,r)) : ∃ x y, Motion.observe r = .equation x y := by
  have part {j : Nat} {z : Nat × Motion.Query T} (hit : collectionArgument T j q = some z) :
      ∃ x y, Motion.observe z.2 = .equation x y := by
    unfold collectionArgument at hit
    split at hit
    · simp only [bind,pure,Option.bind_eq_some_iff] at hit
      obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,last⟩ := hit
      cases last
      exact ⟨_,_,rfl⟩
    · cases hit
  rcases equationContext_iff.mp ⟨i,inside⟩ with ⟨k,inside⟩ | ⟨_,_,hit,_⟩
  case inr => exact part hit
  unfold equationColumn at inside
  split at inside
  · dsimp only at inside
    split at inside
    on_goal 1 => split at inside
    on_goal 1 => split at inside
    on_goal 1 =>
      simp only [bind,pure,Option.bind_eq_some_iff] at inside
      obtain ⟨_,_,last⟩ := inside
      cases last
      exact ⟨_,_,rfl⟩
    all_goals
      obtain ⟨_,_,hit⟩ := List.exists_of_findSome?_eq_some inside
      simp only [bind,pure,Option.bind_eq_some_iff] at hit
      obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,last⟩ := hit
      split at last
      · obtain ⟨_,_,same⟩ := Option.bind_eq_some_iff.mp last
        cases same
        exact ⟨_,_,rfl⟩
      · cases last
  · cases inside

end IndCompiler.Contextual

namespace IndCompiler.Contextual.Program

open DependentJudgments
open Motion (Query observe InstanceAt)

section Images

variable {P : Program} {x y m : P.State} {q : P.Claim}

/-! ### Images of declared rules -/

theorem Link.of_step (seen : observe q.val = .step x.val y.val) (proof : P.closed q) : P.Link x y :=
  .inr ⟨q,(P.view_step ..).mpr seen,proof⟩

/-- An equation is a link in either direction. -/
theorem Link.of_equation (seen : observe q.val = .equation x.val y.val) (proof : P.closed q) :
    P.Link x y ∧ P.Link y x := by
  have same := (P.law_iff q seen).mpr proof
  exact ⟨.inl same,.inl (.symm _ _ same)⟩

/-- The image of a step can be any chain of provable steps and equations. The
empty chain makes the step disappear. -/
theorem Reads.of_links (seen : observe q.val = .step x.val y.val)
    (chain : ReflTransGen P.Link x y) : Reads (.run P) q := .step seen (links_iff.mp chain)

/-- A chain with a step in it, whose points before that step have the first
sort and whose points after it have the last one, can also pass a position. -/
theorem Reads.of_turn (seen : observe q.val = .step x.val y.val) {a b : P.State}
    (before : P.Within x a) (turn : Edge P.view P.closed a b) (after : P.Within b y) :
    Reads (.steady P) q := .step seen ⟨a,b,before,turn,after⟩

/-- One step may go to two instances of rules in a row, such as a call to an
admission and a release. One of the two keeps the sort. -/
theorem Reads.of_two {r s : P.Claim} (seen : observe q.val = .step x.val y.val)
    (first : observe r.val = .step x.val m.val) (second : observe s.val = .step m.val y.val)
    (one : InstanceAt P.root (fun r => ∃ ok, P.closed ⟨r,ok⟩) r.val)
    (two : InstanceAt P.root (fun r => ∃ ok, P.closed ⟨r,ok⟩) s.val)
    (level : Level x m ∨ Level m y) : Reads (.steady P) q := by
  have left : Edge P.view P.closed x m := ⟨r,(P.view_step ..).mpr first,closed_by_instance one⟩
  have right : Edge P.view P.closed m y := ⟨s,(P.view_step ..).mpr second,closed_by_instance two⟩
  rcases level with same | same
  · exact .of_turn seen (.single ⟨.inr left,same⟩) right .refl
  · exact .of_turn seen .refl left (.single ⟨.inr right,same⟩)

/-- Without rules and providers no step has an image that contains a step. -/
theorem Reads.missing (plain : P.source.sites = []) (alone : P.services = [])
    (seen : observe q.val = .step x.val y.val) : ¬ Reads (.steady P) q := by
  intro read
  obtain ⟨_,_,_,edge,_⟩ := (Reads.step_iff seen).mp read
  exact no_step plain alone _ _ ⟨_,_,.refl _,edge,.refl _⟩

end Images

namespace PathImages

variable {A B : Program} {f : Templates A.root.judgments B.root.judgments}

/-! ### Conditions read off the declarations -/

/-- The conditions at positions, displays and fields can be read off the
declarations. A position goes to a position whose part can be exchanged for
any other term of its sort, a display to a display, and a field to a field. -/
theorem ofDeclarations (typed : Typed (L := A.root.signature) (K := B.root.signature) f)
    (structural : ∀ q : A.Claim, Motion.separated q.val → B.closed (image typed q))
    (declared : ∀ q : A.Claim, InstanceAt A.root
      (fun r => ∃ ok, A.closed ⟨r,ok⟩ ∧ Reads (.steady B) (image typed ⟨r,ok⟩)) q.val →
        Reads (.steady B) (image typed q))
    (position : ∀ j (x y : A.Claim), A.child (.inl j) x.val = some y.val →
      ∃ k, B.Replaces k ∧ B.child (.inl k) (f.sequent x.val) = some (f.sequent y.val))
    (evidence : ∀ j (x y : A.Claim), A.child (.inr j) x.val = some y.val → A.closed y →
      Reads (.steady B) (image typed y) → Reads (.steady B) (image typed x))
    (provider : ∀ (x : A.Claim) i j ps, A.grants x (.inr (.inl (.inr (i,j,ps)))) →
      (∀ y ∈ ps, A.closed y ∧ Reads (.steady B) (image typed y)) →
        Reads (.steady B) (image typed x))
    (retypes : B.Retypes)
    (display : ∀ x y : A.Claim, Shows y x → Shows (image typed y) (image typed x))
    (field : ∀ (x y : A.Claim) i, A.grants x (.inr (.inr (.inr i,y))) →
      ∃ k, B.grants (image typed x) (.inr (.inr (.inr k,image typed y)))) :
    PathImages f (.steady B) where
  typed := typed
  structural := structural
  declared := declared
  position k x y inside proof read := by
    rcases k with j | j
    · obtain ⟨k,free,image⟩ := position j x y inside
      exact read.at_position free image fun parts edge => parts.step edge
    · exact evidence j x y inside proof read
  provider := provider
  display x y shown _ read := read.displayed_steady retypes (display x y shown)
  field x y i granted _ read := by
    obtain ⟨k,inside⟩ := field x y i granted
    obtain ⟨_,_,child⟩ := (B.congruence_iff .modulo _ _ k).mp inside
    obtain ⟨_,_,seen⟩ := equationContext_equation child
    refine .proved (closed_by_use inside fun z mem => ?_)
    obtain rfl := List.mem_singleton.mp mem
    exact (Reads.other_iff (by simp [seen]) (by simp [seen])).mp read

/-- When each step has to be sent to at least one step, a map into a program
without rules and providers fails for every source that has a provable step. -/
theorem missing_link (plain : B.source.sites = []) (alone : B.services = []) {q : A.Claim}
    {x y : A.State} (seen : observe q.val = .step x.val y.val) (proof : A.closed q) :
    ¬ PathImages f (.steady B) := fun h => by
  refine Reads.missing (x := imageAt h.typed x) (y := imageAt h.typed y) plain alone ?_
    (h.reads proof)
  rw [f.observe_sequent,seen]
  rfl

end PathImages
end IndCompiler.Contextual.Program

namespace IndCompiler.Contextual.Program

open DependentJudgments
open Motion (Query observe InstanceAt)

namespace PathImages

variable {A B : Program} {f : Templates A.root.judgments B.root.judgments}

/-- Steady images compose. A run that keeps a sort is sent to a run that keeps
the image of the sort. -/
theorem compose_steady {C : Program} {g : Templates B.root.judgments C.root.judgments}
    (h : PathImages f (.steady B)) (k : PathImages g (.steady C)) :
    PathImages (f.thenMap g) (.steady C) := by
  have level {x y : B.State} (same : Level x y) :
      Level (imageAt k.typed x) (imageAt k.typed y) := by
    obtain ⟨v,seen⟩ := same
    refine ⟨v.mapConst g.names,?_⟩
    change g.point y.val = _
    rw [seen]
    rfl
  have within {x y : B.State} (run : B.Within x y) :
      C.Within (imageAt k.typed x) (imageAt k.typed y) := by
    refine ReflTransGen.lift' (imageAt k.typed) (fun a b ⟨link,same⟩ => ?_) _ _ run
    rcases link with equal | edge
    · exact Within.of_conversion (k.conversion equal)
    · obtain ⟨c,d,before,turn,after⟩ := k.step ⟨_,_,.refl _,edge,.refl _⟩
      exact (before.tail ⟨.inr turn,(Within.level before).symm.trans
        ((level same).trans (Within.level after).symm)⟩).trans after
  refine h.compose k fun ⟨a,b,before,turn,after⟩ => ?_
  obtain ⟨c,d,one,move,two⟩ := k.step ⟨_,_,.refl _,turn,.refl _⟩
  exact ⟨c,d,(within before).trans one,move,two.trans (within after)⟩

end PathImages

end IndCompiler.Contextual.Program

/-! ### Families of stages -/

namespace IndCompiler.Contextual

open DependentJudgments Program
open _root_.CategoryTheory
open InferenceTheory (ambient inject)
open IndexedOperational (OperationalTheory OperationalTranslation)

/-- The true statements of a program, each a rule without premises. A path is
true when provable steps, paths and equations join its ends. -/
def Program.statements (P : Program) : InferenceTheory.{0} where
  Judgment := P.Claim
  rule q ps := ps = [] ∧ Reads (.any P) q

theorem Program.statements_iff (P : Program) (q : P.statements.Judgment) :
    P.statements.Holds q ↔ Reads (.any P) q := by
  constructor
  · intro proof
    cases proof with
    | hyp none => exact none.elim
    | infer rule _ => exact rule.2
  · exact fun read => .infer (ps := []) ⟨rfl,read⟩ (by simp)

/-- Stages whose arrows may send a step to a path. Identities and composites
act on questions as they should. -/
structure PathStages (J : Type) [SmallCategory J] where
  stage : J → Program
  map : ∀ {i j : J}, (i ⟶ j) → Templates (stage i).root.judgments (stage j).root.judgments
  images : ∀ {i j : J} (u : i ⟶ j), PathImages (map u) (.any (stage j))
  unit : ∀ i q, (map (𝟙 i)).sequent q = q
  join : ∀ {i j k : J} (u : i ⟶ j) (v : j ⟶ k) q,
    (map (u ≫ v)).sequent q = (map v).sequent ((map u).sequent q)

namespace PathStages

variable {J : Type} [SmallCategory J] (d : PathStages J)

/-- The image of a question along an arrow. -/
abbrev act {i j : J} (u : i ⟶ j) (q : (d.stage i).Claim) : (d.stage j).Claim :=
  image (d.images u).typed q

/-- The true statements of the stages. An arrow sends them to true ones. -/
def statements : J ⥤ InferenceTheory.{0} where
  obj i := (d.stage i).statements
  map u :=
    { map := d.act u
      realize := fun rule _ _ => .infer (ps := [])
        ⟨rfl,(d.images u).carry (d.images u).path rule.2⟩ (by simp) }
  map_id i := InferenceTheory.Translation.ext (funext fun q => Subtype.ext (d.unit i q.val))
  map_comp u v := InferenceTheory.Translation.ext (funext fun q => Subtype.ext (d.join u v q.val))

variable [IsFiltered J]

/-- Finitely many statements, asked at any stages, are true in the family
exactly when one stage settles all of them. They can be steps, paths,
equations and judgments, and one arrow serves all that start at one stage. -/
theorem settled {V : Type*} [Finite V] (site : V → J) (q : ∀ v, (d.stage (site v)).Claim) :
    (∀ v, (ambient d.statements).Holds (inject d.statements (site v) (q v))) ↔
      ∃ (j : J) (leg : ∀ i, i ∈ Set.range site → (i ⟶ j)),
        ∀ v, Reads (.any (d.stage j)) (d.act (leg _ (Set.mem_range_self v)) (q v)) := by
  classical
  constructor
  · intro all
    obtain ⟨m,reach⟩ := IsFiltered.sup_objs_exists (Set.finite_range site).toFinset
    let enter (i : J) (h : i ∈ Set.range site) : i ⟶ m := (reach (X := i) (by simpa using h)).some
    obtain ⟨j,u,ready⟩ := IndexedOperational.OperationalColimits.common_route m
      (fun v j (u : m ⟶ j) => Reads (.any (d.stage j))
        (d.act u (d.act (enter _ (Set.mem_range_self v)) (q v))))
      (fun v j k u w read => by
        have moved := (d.images w).carry (d.images w).path read
        rwa [show image (d.images w).typed (d.act u _) = d.act (u ≫ w) _ from
          Subtype.ext (d.join u w _).symm] at moved)
      (fun v => by
        have here := all v
        rw [← InferenceTheory.along d.statements (enter _ (Set.mem_range_self v)) (q v)] at here
        obtain ⟨j,u,proof⟩ := (InferenceTheory.holds_iff d.statements _).mp here
        exact ⟨j,u,((d.stage _).statements_iff _).mp proof⟩)
    refine ⟨j,fun i h => enter i h ≫ u,fun v => ?_⟩
    have := ready v
    rwa [show d.act u (d.act _ (q v)) = d.act (enter _ (Set.mem_range_self v) ≫ u) (q v) from
      Subtype.ext (d.join _ u _).symm] at this
  · rintro ⟨j,leg,all⟩ v
    exact (InferenceTheory.holds_iff d.statements (q v)).mpr
      ⟨j,leg _ (Set.mem_range_self v),((d.stage _).statements_iff _).mpr (all v)⟩

end PathStages
end IndCompiler.Contextual

/-! ### A call, an admission and a release -/

namespace IndCompiler.Contextual.Program.Visits

open DependentJudgments
open Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation
open Mettapedia.OSLF.MeTTaIL.Syntax (Pattern)
open Mettapedia.GSLT.LanguageDef.ModuleSource
open JudgmentTelescopes (Section)

/-- One type with three terms. -/
def objects : Section := .objects (.inductives [⟨"Visit",[],[],.name "Type",
  [⟨"Ready",[],.name "Visit"⟩,⟨"Held",[],.name "Visit"⟩,⟨"Done",[],.name "Visit"⟩]⟩])

/-- A call is one step, or an admission followed by a release. A program can
also have all three rules. -/
inductive Moves where
  | call | split | both

def selection (moves : Moves) : MovementTelescopes.Selection where
  target := ["Visits"]
  parts := [objects]
  sites :=
    let step (position : Nat) (name before after : String) : MovementTelescopes.Site :=
      ⟨⟨[],0,"Visits",position,0,0⟩,
        .movement ⟨name,[],[],false,.apply before [],.apply after [],[]⟩,1⟩
    match moves with
    | .call => [step 0 "Call" "Ready" "Done"]
    | .split => [step 0 "Admit" "Ready" "Held",step 1 "Release" "Held" "Done"]
    | .both => [step 0 "Call" "Ready" "Done",step 1 "Admit" "Ready" "Held",
        step 2 "Release" "Held" "Done"]
  distinct := by cases moves <;> simp

set_option maxRecDepth 70000 in
theorem decoded : (assemble [objects]).toOption.isSome := by kernel_reflexivity

def entry : Entry := (assemble [objects]).toOption.get decoded

def visit {n : Nat} : Term n := .const `Visit
def ready {n : Nat} : Term n := .const `Ready
def held {n : Nat} : Term n := .const `Held
def done {n : Nat} : Term n := .const `Done

def move (x y : Term 0) : Motion.Scheme [] :=
  ⟨0,.nil,Motion.together [],.step ⟨visit,x⟩ ⟨visit,y⟩⟩

def schemes : Moves → List (Motion.Scheme [])
  | .call => [move ready done]
  | .split => [move ready held,move held done]
  | .both => [move ready done,move ready held,move held done]

set_option maxRecDepth 70000 in
def theory (moves : Moves) : Motion.Theory where
  source := selection moves
  entry := entry
  judgments := []
  sites := schemes moves
  advice := Motion.infer
  objects := by cases moves <;> kernel_reflexivity
  headers := by cases moves <;> kernel_reflexivity
  installed := by cases moves <;> kernel_reflexivity

def program (moves : Moves) : Program where
  source := selection moves
  root := theory moves
  selected := by cases moves <;> kernel_reflexivity
  services := []

/-- All three programs have the same types and terms. -/
def same (moves target : Moves) :
    Templates (program moves).root.judgments (program target).root.judgments := Templates.identity []

theorem same_typed (moves target : Moves) : Typed (L := (program moves).root.signature)
    (K := (program target).root.signature) (same moves target) :=
  Typed.identity (program moves).root.signature

variable {moves target : Moves}

theorem plain (moves : Moves) : Motion.Display.plainTerms (program moves).root := by
  cases moves <;> rfl

theorem no_collections (moves : Moves) (k : Mettapedia.OSLF.MeTTaIL.Syntax.CollType) :
    (rules (program moves).root.entry).constantType (ConstructorNames.collNilName k) = none ∧
      (rules (program moves).root.entry).constantType (ConstructorNames.collConsName k) = none := by
  change (rules entry).constantType _ = none ∧ (rules entry).constantType _ = none
  cases k <;> constructor <;> kernel_reflexivity

theorem retypes : (program moves).Retypes := retypes_of_plain (plain moves) (no_collections moves)

open Motion (Query observe InstanceAt Endpoint)

theorem known (moves : Moves) : ∀ c ∈ [`Ready,`Held,`Done],
    (rules (program moves).root.entry).constantType c = some visit := by
  change ∀ c ∈ _, (rules entry).constantType c = some visit
  simp only [List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,implies_true,and_true]
  refine ⟨?_,?_,?_⟩ <;> kernel_reflexivity

/-- The only rule of the first program, at any context. -/
theorem call_only {D : Query (program .call).root → Prop} {q : Query (program .call).root}
    (inst : InstanceAt (program .call).root D q) : ∃ (n : Nat) (Γ : Context n)
      (hs : List (Call (program .call).root.judgments n)),
        q = ⟨n,Γ,hs,.step ⟨visit,ready⟩ ⟨visit,done⟩⟩ := by
  obtain ⟨i,n,Γ,hs,σ,seen,_⟩ := inst
  have first : i = ⟨0,by decide⟩ := Fin.ext (by
    have := i.isLt
    simp [program,theory,selection] at this ⊢
    omega)
  subst first
  exact ⟨n,Γ,hs,seen⟩

theorem admission_instance {D : Query (program .split).root → Prop} {n : Nat} {Γ : Context n}
    {hs : List (Call (program .split).root.judgments n)}
    (scope : FormationSensitive.ContextFormation (rules (program .split).root.entry) Γ)
    (ok : Motion.Typed (program .split).root ⟨n,Γ,hs,.step ⟨visit,ready⟩ ⟨visit,held⟩⟩) :
    InstanceAt (program .split).root D ⟨n,Γ,hs,.step ⟨visit,ready⟩ ⟨visit,held⟩⟩ := by
  refine ⟨⟨0,by decide⟩,n,Γ,hs,Fin.elim0,rfl,rfl,?_,nofun⟩
  refine List.forall_mem_append.mpr ⟨List.forall_mem_append.mpr ⟨?_,ok⟩,nofun⟩
  exact (slots_iff ..).mpr ⟨scope,nofun⟩

theorem release_instance {D : Query (program .split).root → Prop} {n : Nat} {Γ : Context n}
    {hs : List (Call (program .split).root.judgments n)}
    (scope : FormationSensitive.ContextFormation (rules (program .split).root.entry) Γ)
    (ok : Motion.Typed (program .split).root ⟨n,Γ,hs,.step ⟨visit,held⟩ ⟨visit,done⟩⟩) :
    InstanceAt (program .split).root D ⟨n,Γ,hs,.step ⟨visit,held⟩ ⟨visit,done⟩⟩ := by
  refine ⟨⟨1,by decide⟩,n,Γ,hs,Fin.elim0,rfl,rfl,?_,nofun⟩
  refine List.forall_mem_append.mpr ⟨List.forall_mem_append.mpr ⟨?_,ok⟩,nofun⟩
  exact (slots_iff ..).mpr ⟨scope,nofun⟩

/-- Each of the three terms is a state in every formed context. -/
theorem state_formed {c : DeclName} (mem : c ∈ [`Ready,`Held,`Done]) {n : Nat}
    {Γ : Context n} {hs : List (Call (program moves).root.judgments n)}
    (facts : Valid (program moves).root.entry (hs.flatMap (Call.requirements Γ)))
    (context : FormationSensitive.ContextFormation (rules (program moves).root.entry) Γ) :
    Motion.AtPoint (program moves).root ⟨n,Γ,hs,⟨visit,.const c⟩⟩ := by
  have level (l) : (rules (program moves).root.entry).isUniverse (.sort l) := .sort l
  have base : FormationSensitive.Typing (rules (program moves).root.entry) .nil
      (.head (.sort Tower.zero)) (.head (.sort (.succ Tower.zero))) := .headType (.sort _)
  have found : (rules (program moves).root.entry).constantType `Visit =
      some (.head (.sort Tower.zero)) := by
    change (rules entry).constantType `Visit = _
    kernel_reflexivity
  have sort {m : Nat} (Δ : Context m) :
      FormationSensitive.Typing (rules (program moves).root.entry) Δ visit
        (.head (.sort Tower.zero)) := .const found base (level _)
  exact formed_iff.mpr ⟨facts,.snoc context (sort Γ) (level _),context,
    .const (known moves c mem) (sort .nil) (level _)⟩

/-- The image of a call is an admission followed by a release. -/
theorem call_image (q : (program .call).Claim) {D : Query (program .call).root → Prop}
    (inst : InstanceAt (program .call).root D q.val) :
    Reads (.steady (program .split)) (image (same_typed .call .split) q) := by
  obtain ⟨q,ok⟩ := q
  obtain ⟨n,Γ,hs,rfl⟩ := call_only inst
  have shape : image (same_typed .call .split) ⟨_,ok⟩ = ⟨⟨n,Γ,hs,.step ⟨visit,ready⟩ ⟨visit,done⟩⟩,ok⟩ :=
    Subtype.ext (Templates.identity_sequent _)
  rw [shape]
  obtain ⟨first,last⟩ := (Motion.step_points (program .split).root
    (x := ⟨n,Γ,hs,⟨visit,ready⟩⟩) (y := ⟨n,Γ,hs,⟨visit,done⟩⟩) rfl).mp ok
  have scope := (formed_iff.mp first).2.2.context
  have middle : Motion.AtPoint (program .split).root ⟨n,Γ,hs,⟨visit,held⟩⟩ :=
    state_formed (by simp) (formed_iff.mp first).1 scope
  have one : Motion.Typed (program .split).root ⟨n,Γ,hs,.step ⟨visit,ready⟩ ⟨visit,held⟩⟩ :=
    (Motion.step_points (program .split).root rfl).mpr ⟨first,middle⟩
  have two : Motion.Typed (program .split).root ⟨n,Γ,hs,.step ⟨visit,held⟩ ⟨visit,done⟩⟩ :=
    (Motion.step_points (program .split).root rfl).mpr ⟨middle,last⟩
  exact Reads.of_two (x := ⟨_,first⟩) (m := ⟨_,middle⟩) (y := ⟨_,last⟩) (r := ⟨_,one⟩)
    (s := ⟨_,two⟩) rfl rfl rfl (admission_instance scope one)
    (release_instance scope two) (.inl ⟨held,rfl⟩)

theorem image_eq (q : (program moves).Claim) : (image (same_typed moves target) q).val = q.val :=
  Templates.identity_sequent q.val

theorem no_position {k : Key} {x y : Query (program moves).root} :
    (program moves).child k x ≠ some y := by
  rcases k with j | j
  · intro inside
    obtain ⟨_,p,_,_,used,_⟩ := (program moves).at_position inside
    cases moves <;> cases used
  · simp [child,program]

theorem display_image {x y : (program moves).Claim} (shown : Shows y x) :
    Shows (image (same_typed moves target) y) (image (same_typed moves target) x) := by
  obtain ⟨fuel,ok⟩ := shown
  obtain ⟨⟨n,Γ,hs,g⟩,_⟩ := y
  obtain ⟨x,_⟩ := x
  obtain ⟨h,ks,_,rfl,facts,seen,all⟩ := Motion.Display.agrees_sound (program moves).root ok
  unfold Shows
  rw [image_eq,image_eq]
  exact Motion.Display.agrees_complete _ facts seen fun p mem =>
    Motion.Display.Related.retarget (plain moves) (all p mem)

/-- The fields of a constructor do not depend on the rules. -/
theorem fields_agree (moves : Moves) :
    equationContext (program moves).root = equationContext (program .call).root := by
  cases moves <;> kernel_reflexivity

theorem field_image (x y : (program moves).Claim) (i : Nat)
    (granted : (program moves).grants x (.inr (.inr (.inr i,y)))) :
    (program target).grants (image (same_typed moves target) x)
      (.inr (.inr (.inr i,image (same_typed moves target) y))) := by
  obtain ⟨_,w,inside⟩ := ((program moves).congruence_iff .modulo _ _ i).mp granted
  refine ((program target).congruence_iff .modulo _ _ i).mpr ⟨rfl,w,?_⟩
  rw [image_eq,image_eq]
  exact (congrFun (congrFun ((fields_agree target).trans (fields_agree moves).symm) i) x.val).trans
    inside

/-- A call sent to an admission followed by a release satisfies the conditions. -/
theorem images : PathImages (same .call .split) (.steady (program .split)) := by
  refine .ofDeclarations (same_typed .call .split) (fun q apart => ?_) (fun q inst => call_image q inst)
    (fun _ _ _ inside => absurd inside no_position) (fun _ _ _ inside => absurd inside no_position)
    (fun x i j ps granted => ?_) retypes (fun _ _ => display_image)
    fun x y i granted => ⟨i,field_image x y i granted⟩
  · exact closed_of_separated (by rw [image_eq]; exact apart)
  · obtain ⟨_,found,_⟩ := ((program .call).provider_iff .modulo x i j ps).mp granted
    simp [program] at found

theorem call_instance {D : Query (program .both).root → Prop} {n : Nat} {Γ : Context n}
    {hs : List (Call (program .both).root.judgments n)}
    (scope : FormationSensitive.ContextFormation (rules (program .both).root.entry) Γ)
    (ok : Motion.Typed (program .both).root ⟨n,Γ,hs,.step ⟨visit,ready⟩ ⟨visit,done⟩⟩) :
    InstanceAt (program .both).root D ⟨n,Γ,hs,.step ⟨visit,ready⟩ ⟨visit,done⟩⟩ := by
  refine ⟨⟨0,by decide⟩,n,Γ,hs,Fin.elim0,rfl,rfl,?_,nofun⟩
  refine List.forall_mem_append.mpr ⟨List.forall_mem_append.mpr ⟨?_,ok⟩,nofun⟩
  exact (slots_iff ..).mpr ⟨scope,nofun⟩

/-- Added rules keep every step. The call stays one step beside its split
form, so this map satisfies the conditions for steps. -/
theorem added_rules : Interprets (same .call .both) where
  typed := same_typed .call .both
  apart q _ ok := by rwa [show (same .call .both).sequent q = q from Templates.identity_sequent q]
  declared D _ q ok inst := by
    obtain ⟨n,Γ,hs,rfl⟩ := call_only inst
    have scope := (formed_iff.mp ((Motion.step_points (program .call).root
      (x := ⟨n,Γ,hs,⟨visit,ready⟩⟩) (y := ⟨n,Γ,hs,⟨visit,done⟩⟩) rfl).mp ok).1).2.2.context
    refine instance_image ?_ (fun x y seen => by cases seen)
    rw [show (same .call .both).sequent _ = _ from Templates.identity_sequent _]
    exact call_instance scope ok
  contextual D closed x use granted other available := by
    have carried (y : (program .call).Claim) :
        (image (same_typed .call .both) y).val = (same .call .both).sequent y.val := rfl
    rcases use with ⟨k,center,before,inner,after⟩ | (law | ⟨i,j,ps⟩) | ⟨fuel | i,y⟩
    · obtain ⟨inside,_⟩ := Bool.and_eq_true_iff.mp granted
      exact absurd (of_decide_eq_true inside) no_position
    · exact absurd rfl (other law)
    · obtain ⟨_,found,_⟩ := ((program .call).provider_iff .modulo x i j ps).mp granted
      simp [program] at found
    · obtain ⟨fuel,shown⟩ := display_image (target := .both) ⟨fuel,display_iff.mp granted⟩
      exact closed.2 (image (same_typed .call .both) x) _ (display_iff.mpr shown)
        fun z mem => List.mem_singleton.mp mem ▸ available y List.mem_cons_self
    · exact closed.2 (image (same_typed .call .both) x) _ (field_image x y i granted)
        fun z mem => List.mem_singleton.mp mem ▸ available y List.mem_cons_self

/-- A call is a step of the first program, and a run of the second one. -/
theorem call_runs : ∃ x y : (program .call).State, (program .call).sourceGraph.Step x y ∧
    (program .split).sourceGraph.closure.Step 
      (imageAt (same_typed .call .split) x) (imageAt (same_typed .call .split) y) := by
  have at_start {c : DeclName} (mem : c ∈ [`Ready,`Held,`Done]) :
      Motion.AtPoint (program .call).root ⟨0,.nil,[],⟨visit,.const c⟩⟩ :=
    state_formed mem (by simp [Valid]) .nil
  let x : (program .call).State := ⟨_,at_start (c := `Ready) (by simp)⟩
  let y : (program .call).State := ⟨_,at_start (c := `Done) (by simp)⟩
  let q : (program .call).Claim := ⟨⟨0,.nil,[],.step ⟨visit,ready⟩ ⟨visit,done⟩⟩,
    (Motion.step_points (program .call).root rfl).mpr ⟨x.property,y.property⟩⟩
  have proof : (program .call).closed q := by
    refine closed_by_instance ⟨⟨0,by decide⟩,0,.nil,[],Fin.elim0,rfl,rfl,?_,nofun⟩
    refine List.forall_mem_append.mpr ⟨List.forall_mem_append.mpr ⟨?_,q.property⟩,nofun⟩
    exact (slots_iff ..).mpr ⟨.nil,nofun⟩
  have step : (program .call).sourceGraph.Step x y :=
    ⟨x,y,.refl _,⟨q,((program .call).view_step ..).mpr rfl,proof⟩,.refl _⟩
  exact ⟨x,y,step,Reading.steady_run (images.step step)⟩

end IndCompiler.Contextual.Program.Visits

end Mettapedia.GSLT.Compilation.Correctness
