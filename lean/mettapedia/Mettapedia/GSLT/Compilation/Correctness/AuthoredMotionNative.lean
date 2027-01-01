module

public import Mettapedia.GSLT.Compilation.Correctness.AuthoredMotionExecution
public import Mettapedia.GSLT.Compilation.Correctness.DependentMovementTheory
public import Mettapedia.GSLT.Compilation.Correctness.DependentMovementEnumeration

/-!
# Native paths as joint premises

A movement can itself ask for a path. Its endpoints then include types,
a telescope and hypotheses. Keep those full sequents as the judgments
of the joint machine. The native reader already checks the declaration,
the orientation of every conversion, and the endpoints of every link.
It also gives the ordered list of actual calls of each selected clause.

The displayed operations of a host may request such a judgment. A native
movement stays a typed sequent throughout. Projecting it to a pair of
patterns would forget the type at each intermediate point.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.AuthoredMotion

open Mettapedia.OSLF.MeTTaIL Syntax
open Mettapedia.GSLT.LanguageDef
open Mettapedia.Languages.MeTTa.OSLFCore (Atom)
open ModuleSource
open JudgmentTelescopes (Rule inferences headers)
open ModuleGrammar (Files Reader)
open DependentJudgments
open Guards (known known_at selected selected_at)
open LbnfDecode (Decode)
open SortReadback (bind_ok)

variable {files : Files Atom}

namespace Native

open Motion (Theory Query observe)
open JointDerivation (System Reply)
open MovementTelescopes (Site)
open Hosting.Premises

variable (T : Motion.Theory)

def located (s : Site) : Option Rule :=
  match s.statement with
  | .inference r => some {r with afterObjects := some s.afterObjects}
  | .movement _ => none

/-- The declarations available to the ordinary request reader are
projected from this very theory in their original lexical scopes. -/
def ordinary : Language :=
  ⟨T.source.target,T.entry,T.judgments,(T.source.sites.filterMap located).filterMap
    (inference T.entry T.judgments)⟩

abbrev Caller := Guards.Caller (ordinary T)
abbrev Address := PathConversion.Ticket (Query T) (Motion.Citation T) ⊕ List (Query T)
abbrev Ticket := PathConversion.Ticket (Query T) (Motion.Ticket T) ⊕ List (Query T)

def reader := PathPremises.reader observe (Motion.source T)

theorem complete : ReturnReplay.Complete (reader T) :=
  PathPremises.complete observe _ (PathConversion.complete observe _ (Motion.complete T))

def children (q : Query T) (t : Ticket T) : Option (Address T × List (Query T)) := do
  let (i,b) ← (reader T).clause q t
  return (i,← Motion.Consequences.calls T b)

structure Application where
  head : Query T
  ticket : Ticket T
  address : Address T
  inputs : List (Query T)
  checked : children T head ticket = some (address,inputs)

def issue (p : Query T × Ticket T) : Option (Application T) :=
  match h : children T p.1 p.2 with
  | none => none
  | some (a,ps) => some ⟨p.1,p.2,a,ps,h⟩

theorem issued (s : Application T) : issue T (s.head,s.ticket) = some s := by
  obtain ⟨q,t,i,ps,checked⟩ := s
  unfold issue
  split
  · rename_i h; rw [checked] at h; contradiction
  · rename_i _ _ h
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj (checked.symm.trans h))
    rfl

theorem available (q : Query T) (ps : List (Query T)) :
    Motion.Consequences.Use T q ps ↔
      ∃ s : Application T, s.head = q ∧ s.inputs = ps := by
  constructor
  · rintro ⟨i,b,declared,seen⟩
    obtain ⟨t,ticket⟩ := (complete T).names q i b declared
    exact ⟨⟨q,t,i,ps,by simp [children,ticket,seen]⟩,rfl,rfl⟩
  · rintro ⟨s,rfl,rfl⟩
    have read := s.checked
    simp only [children,bind,pure,Option.bind_eq_some_iff,Option.some.injEq,Prod.mk.injEq] at read
    obtain ⟨⟨i,b⟩,offered,ps,seen,_,rfl⟩ := read
    exact ⟨i,b,(reader T).entered offered,seen⟩

variable (host : LanguageDef.Source) (env : Engine.RelationEnv)

def joint : System (Caller T) (Query T) (Application T) (Address T) where
  language _ := host
  ambient _ := env
  requests γ u j := (Guards.request γ u).map Motion.ask = some j
  origin s := s.address
  conclusion s := s.head
  premises s := s.inputs.map .claim

theorem model_iff (D : Query T → Prop) :
    (joint T host env).Model D ↔ ∀ q, Motion.Advance T D q → D q := by
  constructor
  · intro model q enabled
    obtain ⟨ps,used,done⟩ := (Motion.Consequences.used_iff T D q).mp enabled
    obtain ⟨s,rfl,rfl⟩ := (available T q ps).mp used
    apply model s
    intro g m
    obtain ⟨child,inside,rfl⟩ := List.mem_map.mp m
    exact done child inside
  · intro closed s given
    apply closed s.head
    exact (Motion.Consequences.used_iff T D _).mpr ⟨s.inputs,(available T ..).mpr ⟨s,rfl,rfl⟩,
      fun _ h => given _ (List.mem_map_of_mem h)⟩

theorem claim_iff (q : Query T) :
    (joint T host env).established q ↔ Motion.Derives T q :=
  forall_congr' fun D => imp_congr_left (model_iff T host env D)

theorem checked_iff (q : Query T) :
    (∃ h log, Motion.accept T q h log) ↔ T.Formed ∧ Motion.Typed T q ∧
      ∃ tree, JudgmentCalls.returns (joint T host env).layout (.claim q) tree := by
  rw [Motion.accept_iff,(joint T host env).answers_iff]
  exact and_congr_right fun _ => and_congr_right fun _ => (claim_iff T host env q).symm

theorem path {q : Query T} {x y : Motion.Point T.judgments}
    (seen : observe q = .path x y) :
    (joint T host env).established q ↔
      Relation.ReflTransGen (PathPremises.Edge observe (joint T host env).established) x y := by
  have same := funext fun a => propext (claim_iff T host env a)
  rw [same]
  exact Motion.path T seen

theorem step {q : Query T} {x y : Motion.Point T.judgments}
    (seen : observe q = .step x y) :
    (joint T host env).established q ↔ Motion.Changes T (joint T host env).established x y := by
  have same := funext fun a => propext (claim_iff T host env a)
  rw [same]
  exact Motion.progress T seen

theorem actual (γ : Caller T) (r : Reply (joint T host env) γ) :
    (∀ a ∈ r.use.result, a.isGroundAt γ.depth) ∧
    (∃ j : Call T.judgments γ.depth,
      readCall T.entry T.judgments (fun _ => none) ⟨r.use.relation,r.use.result⟩ = some j ∧
        Motion.Sequent.mk γ.depth γ.context γ.assumptions (.judgment j) = r.goal) ∧
    Motion.TypedDerives T r.goal ∧
    ∃! d : TypeTheory.JudgmentDerivation.Derivation (joint T host env).signature (.claim r.goal),
      JudgmentCalls.emit (joint T host env).layout d = r.tree := by
  obtain ⟨q,req,eq⟩ := Option.map_eq_some_iff.mp r.issued
  obtain ⟨ground,call,read,rfl⟩ := (Guards.request_iff γ r.use q).mp req
  have yes := (claim_iff T host env r.goal).mp
    (((joint T host env).answers_iff _).mp ⟨_,r.returned⟩)
  refine ⟨ground,⟨call,read,eq⟩,(Motion.typed_iff ..).mpr ⟨?_,yes⟩,r.unique⟩
  have advanced := (Motion.unfold_at T r.goal).mp yes
  rw [← eq] at advanced ⊢
  exact Motion.direct_typed T (D := Motion.Derives T) advanced

#print axioms issued
#print axioms available
#print axioms model_iff
#print axioms checked_iff
#print axioms path
#print axioms step
#print axioms actual

end Native
end Mettapedia.GSLT.Compilation.Correctness.AuthoredMotion
