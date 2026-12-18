module

public import Mettapedia.GSLT.Compilation.Correctness.PathConversion
public import Mettapedia.GSLT.Compilation.Correctness.GuardedReplay

/-!
# Typed paths of a guarded presentation

The two endpoint types of a step may differ. The common point between
two steps includes the complete local judgment context. A certificate
for one use of a path cannot splice an answer from a different scope.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.FamilyFormation.Paths

open Mettapedia.GSLT.LanguageDef.Parametric
open Mettapedia.GSLT.LanguageDef.ModuleSource
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.Interface.Frames (Frame)
open ParametricDecode (Declarations)
open ParametricSource (objects relations before after)
open PremiseValues (Any)
open PathPremises (Shape)
open Hosting.Premises.ReturnReplay (Complete)

variable {H : Sorts} {V : Type}
variable (d : Declarations H) (B : Frame (objects d V))

structure Point where
  scope : List (Ty H V)
  assumptions : Context d B scope
  endpoint : Any B scope

/-- A typed relation request with the indicated endpoints. -/
def claim {Γ : List (Ty H V)} (hs : Context d B Γ) (c : Judgments.Claim)
    (x y : Any B Γ) : Request d B :=
  ⟨Γ,hs,⟨⟨.inr c,fun p => if p.val = "A" then x.1 else y.1⟩,
    .cons x.2 (.cons y.2 .nil)⟩⟩

def observe : Request d B → Shape (Point d B)
  | ⟨Γ,hs,⟨⟨.inr c,sorts⟩,.cons x (.cons y .nil)⟩⟩ =>
    let a : Point d B := ⟨Γ,hs,⟨sorts before,x⟩⟩
    let b : Point d B := ⟨Γ,hs,⟨sorts after,y⟩⟩
    match c with
    | .holds .step => .step a b
    | .holds .equation => .equation a b
    | .path => .path a b
    | _ => .ordinary
  | _ => .ordinary

theorem observes {Γ : List (Ty H V)} (hs : Context d B Γ) (c : Judgments.Claim)
    (x y : Any B Γ) :
    observe d B (claim d B hs c x y) =
      let a := Point.mk Γ hs x
      let b := Point.mk Γ hs y
      match c with
      | .holds .step => .step a b
      | .holds .equation => .equation a b
      | .path => .path a b
      | _ => .ordinary := by
  obtain ⟨_,_⟩ := x
  obtain ⟨_,_⟩ := y
  cases c with
  | holds r => cases r <;> rfl
  | _ => rfl

/-- The identity path retains the entire point, so the existing
structural equality of requests also decides equality of points. -/
def identity (x : Point d B) := claim d B x.assumptions .path x.endpoint x.endpoint

theorem faithful : Function.Injective (identity d B) := by
  intro x y same
  have views := congrArg (observe d B) same
  simp only [identity,observes] at views
  exact (Shape.path.inj views).1

variable [DecidableEq V] [DecidableEq B.Names] (C : GuardedPremises.Interpretation B)

local instance requestEq : DecidableEq (Request d B) := PremiseValues.sourceRequestEq d B
local instance pointEq : DecidableEq (Point d B) := (faithful d B).decidableEq

theorem checked (allow : Site d → List (Ty H V) → Prop) [∀ s Ω, Decidable (allow s Ω)] :
    Complete (Replay.reader d B C allow) where
  localScopes := rfl
  names := by
    intro q id b found
    have read := (Replay.body_iff d B C allow).mpr found
    exact ⟨Replay.offer d B id,by simp [Replay.reader,Replay.receive_offer,read]⟩
  tests x := (GuardedPremises.Test.decide_iff x).mpr
  reflexive x := by simp [Replay.reader]

abbrev Record := PathPremises.Record (Request d B)
  (PathConversion.Ticket (Request d B) (Replay.Ticket d B))

def source := PathConversion.reader (observe d B) (Replay.reader d B C (fun _ _ => True))

theorem source_complete : Complete (source d B C) :=
  PathConversion.complete (observe d B) _ (checked d B C (fun _ _ => True))

def replay (q : Request d B) (log : Record d B) :=
  PathPremises.replay (observe d B) (source d B C) q log

def Proved (q : Request d B) : Prop := ∃ log, replay d B C q log

theorem executable (q : Request d B) :
    Proved d B C q ↔ PathConversion.AnswersTo (observe d B) (program d B C) q :=
  PathPremises.replay_iff (observe d B) _ (source_complete d B C) q

theorem path_iff {Γ : List (Ty H V)} (hs : Context d B Γ) (x y : Any B Γ) :
    Proved d B C (claim d B hs .path x y) ↔
      _root_.Relation.ReflTransGen (PathPremises.Edge (observe d B) (Proved d B C))
        ⟨Γ,hs,x⟩ ⟨Γ,hs,y⟩ :=
  PathPremises.checked_path (observe d B) _ (source_complete d B C)
    (observes d B hs .path x y)

/-- The selected ordinal is that of an actual site whose source
arguments are reconstructed before the rule is used. -/
def Used (q : Request d B) (s : Site d) (Ω : List (Ty H V))
    (σ : ArgumentsAt d (V := V) s.position)
    (values : SourceBindings.Candidate s σ B Ω) : Prop :=
  ∃ θ b, SourceBindings.read s σ B Ω values = some θ ∧
    Entry d B C (fun _ _ => True) q (.rule s Ω σ θ) b

theorem used_iff {q : Request d B} {s : Site d} {Ω : List (Ty H V)}
    {σ : ArgumentsAt d (V := V) s.position} {values : SourceBindings.Candidate s σ B Ω} :
    (∃ id body, (Replay.reader d B C (fun _ _ => True)).clause q
      (.rule s Ω σ values) = some (id,body)) ↔ Used d B C q s Ω σ values := by
  simp only [Replay.reader,Replay.receive,Option.bind_eq_some_iff,Option.map_eq_some_iff,
    Prod.mk.injEq,Used]
  constructor
  · rintro ⟨id,b,j,⟨θ,read,rfl⟩,body,ok,rfl,rfl⟩
    exact ⟨θ,body,read,(Replay.body_iff ..).mp ok⟩
  · rintro ⟨θ,body,read,valid⟩
    exact ⟨_,body,_,⟨θ,read,rfl⟩,body,(Replay.body_iff ..).mpr valid,rfl,rfl⟩

theorem direct {q : Request d B} {s : Site d} {Ω : List (Ty H V)}
    {σ : ArgumentsAt d (V := V) s.position} {values : SourceBindings.Candidate s σ B Ω}
    {rest : Record d B}
    (ok : replay d B C q (.enter (.inl (.inl (.rule s Ω σ values))) :: rest)) :
    Used d B C q s Ω σ values := by
  obtain ⟨r,b,offered⟩ := PathPremises.source_clause (observe d B) (source d B C) ok
  apply (used_iff d B C).mp
  obtain ⟨p,h,_⟩ := Option.map_eq_some_iff.mp offered
  exact ⟨p.1,p.2,h⟩

theorem transported {q : Request d B} {s : Site d} {Ω : List (Ty H V)}
    {σ : ArgumentsAt d (V := V) s.position} {values : SourceBindings.Candidate s σ B Ω}
    {u : PathConversion.Use (Request d B)} {rest : Record d B}
    (ok : replay d B C q (.enter (.inl (.inr (u,.rule s Ω σ values))) :: rest)) :
    PathConversion.aligned (observe d B) q u ∧ Used d B C u.center s Ω σ values := by
  obtain ⟨r,b,offered⟩ := PathPremises.source_clause (observe d B) (source d B C) ok
  simp only [source,PathConversion.reader] at offered
  split at offered
  · rename_i yes
    obtain ⟨p,h,_⟩ := Option.map_eq_some_iff.mp offered
    exact ⟨yes,(used_iff d B C).mp ⟨p.1,p.2,h⟩⟩
  · contradiction

end Mettapedia.GSLT.Compilation.Correctness.FamilyFormation.Paths

#print axioms Mettapedia.GSLT.Compilation.Correctness.FamilyFormation.Paths.path_iff
#print axioms Mettapedia.GSLT.Compilation.Correctness.FamilyFormation.Paths.executable
