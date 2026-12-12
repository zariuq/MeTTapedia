module

public import Mettapedia.GSLT.Compilation.DispatchMustResolution
public import Mettapedia.GSLT.Compilation.ServiceContinuation

/-! # Dispatch with small-step guest services

An unfinished guard or trial stores its current guest term. The control
retains the store at arm entry for the commit policy. Each guest rewrite is
a machine step. No bound on service duration, the store type, or the number
of possible replies is needed for either direction of the observations.
-/

@[expose] public section

set_option autoImplicit false
namespace Mettapedia.GSLT.Compilation.DispatchStageMachine
open Mettapedia.OSLF.MeTTaIL.Syntax (Pattern)
open Mettapedia.OSLF.MeTTaIL.ReferenceStep (Step)
open DispatchSourceResolution (Source Result Resolves MustResolve)
open PrefixVerdicts (Verdict)
open FiniteServiceReplies (EveryReply)
open InevitableObservation (Inevitable)

inductive State where
  | scan (index : Nat) (saved : Pattern)
  | guard_ (index : Nat) (saved term : Pattern)
  | trial (index : Nat) (saved term : Pattern)
  | done_ (result : Result)
  deriving DecidableEq, Repr

def guardReturn (s : Source) (i : Nat) (arm : String) (w : Pattern) : Verdict → State
  | .pending => .done_ (.pending arm,w)
  | .no => .scan (i+1) w
  | .yes => .trial i w (s.trialTerm arm w)

def trialReturn (s : Source) (i : Nat) (arm : String) (w : Pattern) : Option Pattern × Pattern → State
  | (none,v) => .scan (i+1) (s.mode.isolation.afterFailure w v)
  | (some a,v) => .done_ (.commit arm a,s.mode.afterSuccess w v)

def Move (s : Source) (arms : List String) : State → State → Prop
  | .scan i w,u =>
    match arms[i]? with
    | none => i = arms.length ∧ u = .done_ (.exhausted,w)
    | some arm => u = .guard_ i w (s.guardTerm arm w)
  | .guard_ i w t,u => ∃ arm, arms[i]? = some arm ∧
      match s.guardReply t with
      | none => ∃ v, Step s.env s.language t v ∧ u = .guard_ i w v
      | some verdict => u = guardReturn s i arm w verdict
  | .trial i w t,u => ∃ arm, arms[i]? = some arm ∧
      match s.trialReply t with
      | none => ∃ v, Step s.env s.language t v ∧ u = .trial i w v
      | some reply => u = trialReturn s i arm w reply
  | .done_ _,_ => False

def publication (p : Result → Prop) : State → Prop
  | .done_ r => p r
  | _ => False

def guardCall (s : Source) (arms : List String) (i : Nat) (arm : String) (w : Pattern) (atArm : arms[i]? = some arm) :
    ServiceContinuation.Call (Move s arms) (Step s.env s.language) s.guardReply where
  inside := State.guard_ i w
  resume := guardReturn s i arm w
  waiting := by intro t h y; simp [Move,atArm,h]
  returning := by intro t a h y; simp [Move,atArm,h]

def trialCall (s : Source) (arms : List String) (i : Nat) (arm : String) (w : Pattern) (atArm : arms[i]? = some arm) :
    ServiceContinuation.Call (Move s arms) (Step s.env s.language) s.trialReply where
  inside := State.trial i w
  resume := trialReturn s i arm w
  waiting := by intro t h y; simp [Move,atArm,h]
  returning := by intro t a h y; simp [Move,atArm,h]

private theorem single_reach {X : Type} {step : X → X → Prop} {x y goal : X} (different : x ≠ goal)
    (only : ∀ z, step x z ↔ z = y) :
    Relation.ReflTransGen step x goal ↔ Relation.ReflTransGen step y goal := by
  constructor
  · intro p
    rcases p.cases_head with eq | ⟨z,one,rest⟩
    · exact (different eq).elim
    · exact (only z).mp one ▸ rest
  · exact .head ((only y).mpr rfl)

private theorem single_must {X : Type} {step : X → X → Prop} {x y : X} {p : X → Prop} (silent : ¬p x)
    (only : ∀ z, step x z ↔ z = y) : Inevitable step p x ↔ Inevitable step p y := by
  constructor
  · intro must
    exact InevitableObservation.next must ⟨silent,(only y).mpr rfl⟩
  · intro win
    exact .progress ⟨y,(only y).mpr rfl⟩ (fun z edge => (only z).mp edge ▸ win)

private theorem done_reach (s : Source) (arms : List String) (r out : Result) :
    Relation.ReflTransGen (Move s arms) (.done_ r) (.done_ out) ↔ out = r := by
  constructor
  · intro path
    rcases path.cases_head with eq | ⟨_,bad,_⟩
    · exact (State.done_.inj eq).symm
    · exact bad.elim
  · rintro rfl; exact .refl

private theorem done_must (s : Source) (arms : List String) (r : Result) (p : Result → Prop) :
    Inevitable (Move s arms) (publication p) (.done_ r) ↔ p r := by
  constructor
  · intro h
    cases h with
    | hit ok => exact ok
    | progress enabled _ => obtain ⟨_,bad⟩ := enabled; exact bad.elim
  · exact fun h => Inevitable.hit (goal := publication p) h

private theorem suffix {arms rest : List String} {i : Nat} {arm : String} (at_ : arms.drop i = arm::rest) :
    arms[i]? = some arm ∧ arms.drop (i+1) = rest ∧ i+1 ≤ arms.length := by
  have current : arms[i]? = some arm := by simpa using congrArg List.head? at_
  exact ⟨current,by simpa [List.drop_drop] using congrArg (List.drop 1) at_,
    (List.getElem?_eq_some_iff.mp current).choose⟩

private theorem at_end {arms : List String} {i : Nat} (empty : arms.drop i = []) (bound : i ≤ arms.length) :
    i = arms.length := by
  have length := congrArg List.length empty
  simp at length
  omega

theorem reach_iff (s : Source) (arms rest : List String) (i : Nat) (w : Pattern) (out : Result)
    (at_ : arms.drop i = rest) (bound : i ≤ arms.length) :
    Relation.ReflTransGen (Move s arms) (.scan i w) (.done_ out) ↔ Resolves s rest w out := by
  induction rest generalizing i w with
  | nil =>
    obtain rfl := at_end at_ bound
    exact (single_reach (by simp) (fun z => by simp [Move])).trans (done_reach ..)
  | cons arm rest ih =>
    obtain ⟨current,tail,valid⟩ := suffix at_
    have unique (z : State) : Move s arms (.scan i w) z ↔ z = .guard_ i w (s.guardTerm arm w) := by simp [Move,current]
    have first := single_reach (goal := State.done_ out) (by intro h; cases h) unique
    have block := first.trans ((guardCall s arms i arm w current).reaches_iff (.done_ out) (by intro t h; cases h) (s.guardTerm arm w))
    rw [block,Resolves]
    apply exists_congr
    intro verdict
    apply and_congr_right
    intro _
    cases verdict with
    | pending => exact done_reach .. 
    | no => exact ih _ _ tail valid
    | yes =>
      change Relation.ReflTransGen _ (State.trial i w (s.trialTerm arm w)) _ ↔ _
      refine ((trialCall s arms i arm w current).reaches_iff (.done_ out) (by intro t h; cases h) (s.trialTerm arm w)).trans ?_
      apply exists_congr
      rintro ⟨a,v⟩
      apply and_congr_right
      intro _
      cases a with
      | none => exact ih _ _ tail valid
      | some a => exact done_reach ..

theorem must_iff (s : Source) (arms rest : List String) (i : Nat) (w : Pattern) (p : Result → Prop)
    (at_ : arms.drop i = rest) (bound : i ≤ arms.length) :
    Inevitable (Move s arms) (publication p) (.scan i w) ↔ MustResolve s rest w p := by
  induction rest generalizing i w with
  | nil =>
    obtain rfl := at_end at_ bound
    exact (single_must (by intro h; exact h) (fun z => by simp [Move])).trans (done_must ..)
  | cons arm rest ih =>
    obtain ⟨current,tail,valid⟩ := suffix at_
    have unique (z : State) : Move s arms (.scan i w) z ↔ z = .guard_ i w (s.guardTerm arm w) := by simp [Move,current]
    have first := single_must (p := publication p) (by intro h; exact h) unique
    have block := first.trans ((guardCall s arms i arm w current).inevitable_iff (publication p) (fun _ h => h) (s.guardTerm arm w))
    rw [block,MustResolve]
    apply iff_of_eq
    congr 1
    funext verdict
    apply propext
    cases verdict with
    | pending => exact done_must ..
    | no => exact ih _ _ tail valid
    | yes =>
      change Inevitable _ _ (State.trial i w (s.trialTerm arm w)) ↔ _
      refine ((trialCall s arms i arm w current).inevitable_iff (publication p) (fun _ h => h) (s.trialTerm arm w)).trans ?_
      apply iff_of_eq
      congr 1
      funext value
      obtain ⟨a,v⟩ := value
      apply propext
      cases a with
      | none => exact ih _ _ tail valid
      | some a => exact done_must ..

end Mettapedia.GSLT.Compilation.DispatchStageMachine
