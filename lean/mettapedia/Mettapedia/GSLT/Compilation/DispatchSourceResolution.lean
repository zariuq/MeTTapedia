module

public import Mettapedia.GSLT.Compilation.AuthoredDispatchMachine
public import Mettapedia.GSLT.Compilation.DeterministicSegments

/-! # The source reading of dispatch with authored operations

The guest presentation interprets an arm's guard and trial. Evaluation of a
service stops at the first recognizable reply. The ordered dispatch judgment
uses those operations and the declared commit mode, allowing their underlying
reductions to take arbitrarily many steps. The finite checker records only
reply searches for operations that were actually called.
-/

@[expose] public section

set_option autoImplicit false
namespace Mettapedia.GSLT.Compilation.DispatchSourceResolution
open Mettapedia.OSLF.MeTTaIL.Syntax (LanguageDef.Source Pattern)
open Mettapedia.OSLF.MeTTaIL.Engine (RelationEnv)
open Mettapedia.OSLF.MeTTaIL.ReferenceStep (Step)
open GuardedResolution (Outcome Isolation)
open GuardedResolution.DispatchMachine (Mode)
open PrefixVerdicts (Verdict)
open AuthoredDispatchMachine (Interface)
open DeterministicSegments (firstReply successors successors_exact answer answer_exact)

structure Source where
  language : LanguageDef.Source
  env : RelationEnv
  interface : Interface
  mode : Mode

def Source.guardTerm (s : Source) (arm : String) (w : Pattern) : Pattern :=
  .apply s.interface.guardOp [.apply arm [],w]

def Source.trialTerm (s : Source) (arm : String) (w : Pattern) : Pattern :=
  let op := if s.mode == .immediate then s.interface.liveOp else s.interface.privateOp
  .apply op [.apply arm [],w]

def Source.guardReply (s : Source) : Pattern → Option Verdict
  | .apply op [] =>
    if op = s.interface.yes then some .yes else if op = s.interface.no then some .no
    else if op = s.interface.pending then some .pending else none
  | _ => none

def Source.trialReply (s : Source) : Pattern → Option (Option Pattern × Pattern)
  | .apply op [v] => if op = s.interface.miss then some (none,v) else none
  | .apply op [a,v] => if op = s.interface.hit then some (some a,v) else none
  | _ => none

abbrev Result := Outcome String Pattern × Pattern

/-- A source observation consists of both the published decision and the
store it leaves. An unanswered guard has its own observable arm name. -/
def Resolves (s : Source) : List String → Pattern → Result → Prop
  | [],w,out => out = (.exhausted,w)
  | arm::rest,w,out =>
    ∃ verdict, firstReply (Step s.env s.language) s.guardReply (s.guardTerm arm w) verdict ∧
      match verdict with
      | .pending => out = (.pending arm,w)
      | .no => Resolves s rest w out
      | .yes =>
        ∃ reply, firstReply (Step s.env s.language) s.trialReply (s.trialTerm arm w) reply ∧
        match reply with
        | (none,v) => Resolves s rest (s.mode.isolation.afterFailure w v) out
        | (some a,v) => out = (.commit arm a,s.mode.afterSuccess w v)

inductive Point where
  | scan (index : Nat) (world : Pattern)
  | trial (index : Nat) (arm : String) (world : Pattern)
  deriving Repr, DecidableEq

structure Plan where
  visits : List Point
  result : Result
  deriving Repr, DecidableEq

def Plan.prepend (p : Plan) (visits : List Point) : Plan :=
  {p with visits := visits ++ p.visits}

def Source.guard (s : Source) (proofDepth budget : Nat) (arm : String) (w : Pattern) :=
  answer (successors s.env s.language proofDepth) s.guardReply budget (s.guardTerm arm w)

def Source.trial (s : Source) (proofDepth budget : Nat) (arm : String) (w : Pattern) :=
  answer (successors s.env s.language proofDepth) s.trialReply budget (s.trialTerm arm w)

def plan (s : Source) (proofDepth budget : Nat) : List String → Nat → Pattern → Option Plan
  | [],_,w => some ⟨[],.exhausted,w⟩
  | arm::rest,i,w =>
    match s.guard proofDepth budget arm w with
    | none => none
    | some .pending => some ⟨[],.pending arm,w⟩
    | some .no => (plan s proofDepth budget rest (i+1) w).map (fun p => p.prepend [.scan (i+1) w])
    | some .yes =>
      match s.trial proofDepth budget arm w with
      | none => none
      | some (none,v) =>
        let next := s.mode.isolation.afterFailure w v
        (plan s proofDepth budget rest (i+1) next).map (fun p => p.prepend [.trial i arm w,.scan (i+1) next])
      | some (some a,v) => some ⟨[.trial i arm w],.commit arm a,s.mode.afterSuccess w v⟩

private theorem guard_exact (s : Source) {proofDepth budget : Nat} {arm : String} {w : Pattern} {v : Verdict}
    (computed : s.guard proofDepth budget arm w = some v) (u : Verdict) :
    firstReply (Step s.env s.language) s.guardReply (s.guardTerm arm w) u ↔ u = v :=
  answer_exact (fun _ _ h => successors_exact h) s.guardReply computed u

private theorem trial_exact (s : Source) {proofDepth budget : Nat} {arm : String} {w : Pattern} {v : Option Pattern × Pattern}
    (computed : s.trial proofDepth budget arm w = some v) (u : Option Pattern × Pattern) :
    firstReply (Step s.env s.language) s.trialReply (s.trialTerm arm w) u ↔ u = v :=
  answer_exact (fun _ _ h => successors_exact h) s.trialReply computed u

theorem plan_exact (s : Source) (proofDepth budget : Nat) (arms : List String) (i : Nat)
    (w : Pattern) (p : Plan) (ok : plan s proofDepth budget arms i w = some p) :
    p.visits.length ≤ 2 * arms.length ∧ ∀ out, Resolves s arms w out ↔ out = p.result := by
  induction arms generalizing i w p with
  | nil =>
    obtain rfl := Option.some.inj ok
    exact ⟨le_rfl,fun _ => Iff.rfl⟩
  | cons arm rest ih =>
    rw [plan] at ok
    cases g : s.guard proofDepth budget arm w with
    | none => simp [g] at ok
    | some verdict =>
      cases verdict with
      | pending =>
        rw [g] at ok
        obtain rfl := Option.some.inj ok
        exact ⟨Nat.zero_le _,fun out => by simp [Resolves,guard_exact s g]⟩
      | no =>
        cases rec : plan s proofDepth budget rest (i+1) w with
        | none => simp [g,rec] at ok
        | some tail =>
          simp only [g,rec,Option.map_some] at ok
          obtain rfl := Option.some.inj ok
          obtain ⟨bounds,sem⟩ := ih _ _ _ rec
          refine ⟨?_,fun out => by simpa [Resolves,guard_exact s g,Plan.prepend] using sem out⟩
          simp [Plan.prepend]; omega
      | yes =>
        cases service : s.trial proofDepth budget arm w with
        | none => simp [g,service] at ok
        | some reply =>
          obtain ⟨a,v⟩ := reply
          cases a with
          | some a =>
            rw [g,service] at ok
            obtain rfl := Option.some.inj ok
            refine ⟨by simp; omega,fun out => ?_⟩
            simp [Resolves,guard_exact s g,trial_exact s service]
          | none =>
            cases rec : plan s proofDepth budget rest (i+1) (s.mode.isolation.afterFailure w v) with
            | none => simp [g,service,rec] at ok
            | some tail =>
              simp only [g,service,rec,Option.map_some] at ok
              obtain rfl := Option.some.inj ok
              obtain ⟨bounds,sem⟩ := ih _ _ _ rec
              refine ⟨?_,fun out => by simpa [Resolves,guard_exact s g,trial_exact s service,Plan.prepend] using sem out⟩
              simp [Plan.prepend]; omega

end Mettapedia.GSLT.Compilation.DispatchSourceResolution
