module

public import Mettapedia.GSLT.Compilation.DispatchInstructionFiring
public import Mettapedia.GSLT.Compilation.DispatchStageMachine
import all Mettapedia.GSLT.Compilation.AuthoredDispatchMachine

/-! # Exact control wiring of the generated dispatch program

The encoding keeps the arm index separate from the caller's store. Its
distinct constructor heads allow reconstruction of every control state.
-/

@[expose] public section

set_option autoImplicit false
namespace Mettapedia.GSLT.Compilation.DispatchStageMachine
open Mettapedia.OSLF.MeTTaIL.Syntax (Pattern RewriteRule)
open DispatchSourceResolution (Result Source)
open AuthoredDispatchMachine (Interface Instruction Declaration endpoints exhaustionRule stageName controlInventory)
open EvaluationMachineLowering.Administration (Fires)
open GuardedResolution.DispatchMachine (Mode)
open Mettapedia.GSLT.Compilation.AuthoredDispatchMachine (atom)
open Mettapedia.GSLT.Compilation.AuthoredDispatchMachine (app)

inductive Head where
  | scan (i : Nat) | guard_ (i : Nat) | trial (i : Nat) | waiting | committed | exhausted
  deriving DecidableEq

def Head.suffix : Head → String
  | .scan i => "Scan_" ++ toString i
  | .guard_ i => "Guard_" ++ toString i
  | .trial i => "Trial_" ++ toString i
  | .waiting => "Waiting"
  | .committed => "Committed"
  | .exhausted => "Exhausted"

theorem Head.suffix_injective : Function.Injective Head.suffix := by
  intro a b eq
  have category := congrArg (fun s : String => s.toList.head?) eq
  cases a <;> cases b <;> simp [Head.suffix,String.toList_append] at category eq ⊢
  all_goals exact eq

def State.parts : State → Head × List Pattern
  | .scan i w => (.scan i,[w])
  | .guard_ i w t => (.guard_ i,[t,w])
  | .trial i w t => (.trial i,[t,w])
  | .done_ (.pending name,w) => (.waiting,[.apply name [],w])
  | .done_ (.commit name a,w) => (.committed,[.apply name [],a,w])
  | .done_ (.exhausted,w) => (.exhausted,[w])

private def unpack : Head × List Pattern → Option State
  | (.scan i,[w]) => some (.scan i w)
  | (.guard_ i,[t,w]) => some (.guard_ i w t)
  | (.trial i,[t,w]) => some (.trial i w t)
  | (.waiting,[.apply name [],w]) => some (.done_ (.pending name,w))
  | (.committed,[.apply name [],a,w]) => some (.done_ (.commit name a,w))
  | (.exhausted,[w]) => some (.done_ (.exhausted,w))
  | _ => none

private theorem unpack_parts (x : State) : unpack x.parts = some x := by
  cases x with
  | scan | guard_ | trial => rfl
  | done_ r => obtain ⟨o,w⟩ := r; cases o <;> rfl

def wire (p : String) (x : State) : Pattern := .apply (p ++ x.parts.1.suffix) x.parts.2

theorem wire_injective (p : String) : Function.Injective (wire p) := by
  intro x y h
  obtain ⟨tag,args⟩ := Pattern.apply.inj h
  have same := Head.suffix_injective ((String.append_right_inj p).mp tag)
  exact Option.some.inj (by simpa only [unpack_parts] using congrArg unpack (Prod.ext same args))

def armEndpoints (s : Source) (arm : String) (i : Nat) (w v a : Pattern) : Instruction → State × State
  | .enter => (.scan i w,.guard_ i w (s.guardTerm arm w))
  | .skip => (.guard_ i w (.apply s.interface.no []),.scan (i+1) w)
  | .wait => (.guard_ i w (.apply s.interface.pending []),.done_ (.pending arm,w))
  | .attempt => (.guard_ i w (.apply s.interface.yes []),.trial i w (s.trialTerm arm w))
  | .failed => (.trial i w (.apply s.interface.miss [v]),.scan (i+1) (s.mode.isolation.afterFailure w v))
  | .won => (.trial i w (.apply s.interface.hit [a,v]),.done_ (.commit arm a,s.mode.afterSuccess w v))

private theorem wires (s : Source) (p arm : String) (i : Nat) (w v a : Pattern) (op : Instruction) :
    Prod.map (wire p) (wire p) (armEndpoints s arm i w v a op) = endpoints p s.interface s.mode arm i w v a op := by
  cases op <;> simp [wire,State.parts,Head.suffix,armEndpoints,endpoints,stageName,Source.guardTerm,Source.trialTerm,
    app,atom,String.append_assoc]

/-- Inactive and exhausted are different states: the final Scan has an
    outgoing End instruction; the published exhaustion has no instruction. -/
def Control (s : Source) (arms : List String) (x y : State) : Prop :=
  (∃ i arm op w v a, arms[i]? = some arm ∧ (x,y) = armEndpoints s arm i w v a op) ∨
    ∃ w, x = .scan arms.length w ∧ y = .done_ (.exhausted,w)

/-- Every target of any emitted control rule has a machine readback, even
when the caller supplies an arbitrary candidate target pattern. -/
theorem control_exact (p : String) (s : Source) (arms : List String) (x : State) (target : Pattern) :
    (∃ r ∈ controlInventory (AuthoredDispatchMachine.RegisterNames.forLanguage s.language) p s.interface ⟨s.mode,arms⟩, Fires r (wire p x) target) ↔
      ∃ y, Control s arms x y ∧ target = wire p y := by
  rw [AuthoredDispatchMachine.inventory_fires_iff]
  constructor
  · rintro (⟨i,arm,op,w,v,a,mem,h⟩ | ⟨w,atEnd,final⟩)
    · let pair := armEndpoints s arm i w v a op
      have eq : (wire p x,target) = Prod.map (wire p) (wire p) pair := h.trans (wires ..).symm
      have back := wire_injective p (congrArg Prod.fst eq)
      exact ⟨pair.2,.inl ⟨i,arm,op,w,v,a,mem,Prod.ext back rfl⟩,congrArg Prod.snd eq⟩
    · have h : wire p x = wire p (.scan arms.length w) := by simpa [wire,State.parts,Head.suffix,stageName,String.append_assoc] using atEnd
      exact ⟨.done_ (.exhausted,w),.inr ⟨w,wire_injective p h,rfl⟩,final⟩
  · rintro ⟨y,(⟨i,arm,op,w,v,a,atArm,orig⟩ | ⟨w,rfl,rfl⟩),rfl⟩
    · exact Or.inl ⟨i,arm,op,w,v,a,atArm,(congrArg (Prod.map (wire p) (wire p)) orig).trans (wires ..)⟩
    · exact Or.inr ⟨w,by simp [wire,State.parts,Head.suffix,stageName,String.append_assoc],rfl⟩

end Mettapedia.GSLT.Compilation.DispatchStageMachine
