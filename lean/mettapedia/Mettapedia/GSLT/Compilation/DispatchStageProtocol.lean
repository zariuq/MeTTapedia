module

public import Mettapedia.GSLT.Compilation.DispatchStageWiring

/-! # Dispatch control, guest evaluation and their composition

Each semantic edge either consumes a recognized reply with one of the
generated instructions or advances the outstanding service by one guest
rewrite. A rejected or unfinished reply is never turned into a decline.
-/

@[expose] public section

set_option autoImplicit false
namespace Mettapedia.GSLT.Compilation.DispatchStageMachine
open Mettapedia.OSLF.MeTTaIL.Syntax (Pattern)
open Mettapedia.OSLF.MeTTaIL.ReferenceStep (Step)
open AuthoredDispatchMachine (Interface)
open DispatchSourceResolution (Result Source)
open PrefixVerdicts (Verdict)

def distinct (f : Interface) : Prop := [f.yes,f.no,f.pending].Nodup

def message (f : Interface) : Verdict → Pattern
  | .yes => .apply f.yes []
  | .no => .apply f.no []
  | .pending => .apply f.pending []

def trialMessage (f : Interface) : Option Pattern × Pattern → Pattern
  | (none,v) => .apply f.miss [v]
  | (some a,v) => .apply f.hit [a,v]

theorem read_guard (s : Source) (names : distinct s.interface) (term : Pattern) (v : Verdict) :
    s.guardReply term = some v ↔ term = message s.interface v := by
  have ds := names
  simp [distinct] at ds
  cases term with
  | apply op xs =>
    cases xs with
    | nil =>
      cases v <;> simp [Source.guardReply,message] <;> split_ifs <;> simp_all
    | cons h t => cases v <;> simp [Source.guardReply,message]
  | _ => cases v <;> simp [Source.guardReply,message]

theorem read_trial (s : Source) (term : Pattern) (v : Option Pattern × Pattern) :
    s.trialReply term = some v ↔ term = trialMessage s.interface v := by
  obtain ⟨a,w⟩ := v
  cases term with
  | apply op xs =>
    cases xs with
    | nil => cases a <;> simp [Source.trialReply,trialMessage]
    | cons x xs =>
      cases xs with
      | nil => cases a <;> simp [Source.trialReply,trialMessage]
      | cons y ys =>
        cases ys with
        | nil => cases a <;> simp [Source.trialReply,trialMessage]
        | cons z zs => cases a <;> simp [Source.trialReply,trialMessage]
  | _ => cases a <;> simp [Source.trialReply,trialMessage]

/-- The guest owns the current term until its first recognized reply. -/
def Service (s : Source) (arms : List String) : State → State → Prop
  | .guard_ i w t,u => arms[i]?.isSome = true ∧ s.guardReply t = none ∧
      ∃ v, Step s.env s.language t v ∧ u = .guard_ i w v
  | .trial i w t,u => arms[i]?.isSome = true ∧ s.trialReply t = none ∧
      ∃ v, Step s.env s.language t v ∧ u = .trial i w v
  | _,_ => False

private theorem single_instruction (s : Source) {arms : List String} {i : Nat} {arm : String}
    (atArm : arms[i]? = some arm) (op : AuthoredDispatchMachine.Instruction) (w v a : Pattern)
    {x y : State} (eq : (x,y) = armEndpoints s arm i w v a op) : Control s arms x y :=
  .inl ⟨i,arm,op,w,v,a,atArm,eq⟩

theorem control_move (s : Source) (names : distinct s.interface) (arms : List String) (x y : State)
    (event : Control s arms x y) : Move s arms x y := by
  rcases event with ⟨i,arm,op,w,v,a,atArm,h⟩ | ⟨w,rfl,rfl⟩
  · have g (v : Verdict) := (read_guard s names (message s.interface v) v).mpr rfl
    have t (r : Option Pattern × Pattern) := (read_trial s (trialMessage s.interface r) r).mpr rfl
    cases op with
    | enter => obtain ⟨rfl,rfl⟩ := Prod.mk.inj h; simp [Move,atArm]
    | skip => obtain ⟨rfl,rfl⟩ := Prod.mk.inj h; exact ⟨arm,atArm,by rw [show s.guardReply (.apply s.interface.no []) = some .no from g .no]; rfl⟩
    | wait => obtain ⟨rfl,rfl⟩ := Prod.mk.inj h; exact ⟨arm,atArm,by rw [show s.guardReply (.apply s.interface.pending []) = some .pending from g .pending]; rfl⟩
    | attempt => obtain ⟨rfl,rfl⟩ := Prod.mk.inj h; exact ⟨arm,atArm,by rw [show s.guardReply (.apply s.interface.yes []) = some .yes from g .yes]; rfl⟩
    | failed => obtain ⟨rfl,rfl⟩ := Prod.mk.inj h; exact ⟨arm,atArm,by rw [show s.trialReply (.apply s.interface.miss [v]) = some (none,v) from t (none,v)]; rfl⟩
    | won => obtain ⟨rfl,rfl⟩ := Prod.mk.inj h; exact ⟨arm,atArm,by rw [show s.trialReply (.apply s.interface.hit [a,v]) = some (some a,v) from t (some a,v)]; rfl⟩
  · simp [Move]

theorem step_cases (s : Source) (names : distinct s.interface) (arms : List String) (x y : State) :
    Move s arms x y ↔ Control s arms x y ∨ Service s arms x y := by
  constructor
  · cases x with
    | done_ r => exact False.elim
    | scan i w =>
      intro event
      unfold Move at event
      cases h : arms[i]? with
      | none =>
        obtain ⟨rfl,rfl⟩ := (by simpa [h] using event : i = arms.length ∧ y = .done_ (.exhausted,w))
        exact .inl (.inr ⟨w,rfl,rfl⟩)
      | some a =>
        obtain rfl : y = .guard_ i w (s.guardTerm a w) := by simpa [h] using event
        exact .inl (single_instruction s h .enter w w w rfl)
    | guard_ i w t =>
      rintro ⟨arm,h,event⟩
      cases r : s.guardReply t with
      | none => exact .inr ⟨by simp [h],r,by simpa [r] using event⟩
      | some v =>
        obtain rfl := (read_guard s names t v).mp r
        obtain rfl : y = guardReturn s i arm w v := by simpa [r] using event
        cases v with
        | no => exact .inl (single_instruction s h .skip w w w rfl)
        | yes => exact .inl (single_instruction s h .attempt w w w rfl)
        | pending => exact .inl (single_instruction s h .wait w w w rfl)
    | trial i w t =>
      rintro ⟨arm,h,event⟩
      cases r : s.trialReply t with
      | none => exact .inr ⟨by simp [h],r,by simpa [r] using event⟩
      | some value =>
        obtain rfl := (read_trial s t value).mp r
        obtain rfl : y = trialReturn s i arm w value := by simpa [r] using event
        obtain ⟨a,v⟩ := value
        cases a with
        | none => exact .inl (single_instruction s h .failed w v w rfl)
        | some a => exact .inl (single_instruction s h .won w v a rfl)
  · rintro (instruction | running)
    · exact control_move _ names _ _ _ instruction
    · cases x with
      | scan | done_ => exact running.elim
      | guard_ i w t =>
        obtain ⟨has,r,more⟩ := running
        obtain ⟨a,h⟩ := Option.isSome_iff_exists.mp has
        exact ⟨a,h,by simpa [r] using more⟩
      | trial i w t =>
        obtain ⟨has,r,more⟩ := running
        obtain ⟨a,h⟩ := Option.isSome_iff_exists.mp has
        exact ⟨a,h,by simpa [r] using more⟩
end Mettapedia.GSLT.Compilation.DispatchStageMachine
