import Mettapedia.CognitiveArchitecture.ContinuingRevision
import Mathlib.Data.Nat.BitIndices

/-! # A changing electorate at the Transform step

A charter names its purpose and finite electorate. Party numbers are the
set bits of the membership mask. A joint amendment requires every old and
incoming member's endorsement. A member can resign on its own signature.
A vacant institution needs a separate founding rule. Signatures are ground
rows supplied by an authorized issuer and tied to the exact charter version.
-/
set_option autoImplicit false
namespace Mettapedia.CognitiveArchitecture.CharterRevision
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting
open NamesOnTheStep NamesOnTheStep.IssuingControls
open Mettapedia.Languages.ProcessCalculi.MeTTaCalculus.OccurrenceCommits (labels)
open PurposeRevisionOnTransform (purpose transitionLabel)
open ContinuingRevision (Current advance_key frame_of promise)
open DialectsAsStrategies.HEOnTheStep (read_firing)
open FragmentsOfTheStep.GroundFirings (ground_valid)

structure Charter where
  aim : Nat
  members : Nat
  deriving DecidableEq, Repr

def Charter.key (c : Charter) (epoch : Nat) := Nat.pair epoch (Nat.pair c.aim c.members)

inductive Motion where
  | amend (next : Charter)
  | resign (party : Nat)
  deriving DecidableEq, Repr

def Motion.admissible (c : Charter) : Motion → Bool
  | .amend _ => c.members != 0
  | .resign p => c.members.testBit p

def Motion.next (c : Charter) : Motion → Charter
  | .amend d => d
  | .resign p => {c with members := c.members ^^^ 2^p}

def Motion.signers (c : Charter) : Motion → List Nat
  | .amend d => (c.members ||| d.members).bitIndices
  | .resign p => [p]

def Motion.kind : Motion → Expr
  | .amend _ => .sym 0
  | .resign p => .app (.sym 1) (.sym p)

def ballot (m : Motion) (who : Nat) (source target : Nat) : Expr :=
  .app (.app (transitionLabel 16 source target) m.kind) (.sym who)

def receipt (m : Motion) (source target : Nat) : Expr :=
  .app (transitionLabel 17 source target) m.kind

def ballotRule (epoch : Nat) (c : Charter) (m : Motion) : RuleInstance Expr :=
  let source := c.key epoch
  let target := (m.next c).key (epoch+1)
  ⟨purpose source :: (m.signers c).map (fun p => ballot m p source target),[],[],[],
    [purpose target,receipt m source target]⟩

def fires {s t : Conf} (epoch : Nat) (c : Charter) (m : Motion) : Prop :=
  m.admissible c = true ∧ Step ground Prod.fst (ballotRule epoch c m) s t

/-- The compiler of one proposed motion emits a ground rule only for an
admissible charter change. The live store supplies the required ballots. -/
def install? (epoch : Nat) (c : Charter) (m : Motion) : Option (RuleInstance Expr) :=
  if m.admissible c then some (ballotRule epoch c m) else none

theorem fires_iff_installed (s t : Conf) (epoch : Nat) (c : Charter) (m : Motion) :
    fires (s := s) (t := t) epoch c m ↔
      ∃ r, install? epoch c m = some r ∧ Step ground Prod.fst r s t := by
  cases h : m.admissible c <;> simp [install?,fires,h]

theorem required {s t : Conf} {epoch c m} (step : fires (s := s) (t := t) epoch c m)
    {p : Nat} (signed : p ∈ m.signers c) :
    ballot m p (c.key epoch) ((m.next c).key (epoch+1)) ∈ labels Prod.fst s.present := by
  apply Multiset.mem_of_le (read_firing step.2).1
  apply List.mem_cons_of_mem
  exact List.mem_map_of_mem signed

theorem amendment_requires {s t : Conf} {epoch : Nat} {c d : Charter}
    (step : fires (s := s) (t := t) epoch c (.amend d)) {p : Nat}
    (member : c.members.testBit p ∨ d.members.testBit p) :
    ballot (.amend d) p (c.key epoch) (d.key (epoch+1)) ∈ labels Prod.fst s.present := by
  apply required step
  simpa [Motion.signers,Nat.testBit_or] using member

theorem resignation_changes_only_own_seat {s t : Conf} {epoch c p} (step : fires (s := s) (t := t) epoch c (.resign p))
    (q : Nat) : ((Motion.resign p).next c).members.testBit q = (if p = q then false else c.members.testBit q) := by
  have active : c.members.testBit p = true := step.1
  by_cases same : p = q
  · subst q; simp [Motion.next,active]
  · simp [Motion.next,same]

theorem motion_specific (p : Nat) (c : Charter) (who source target : Nat) :
    ballot (.resign p) who source target ≠ ballot (.amend c) who source target ∧
    receipt (.resign p) source target ≠ receipt (.amend c) source target := by
  simp [ballot,receipt,Motion.kind]

theorem version {s t : Conf} {epoch n : Nat} {c d : Charter} {m : Motion}
    (one : Current s (d.key n)) (step : fires (s := s) (t := t) epoch c m) :
    epoch = n ∧ c = d ∧ Current t ((m.next c).key (n+1)) := by
  have takes (k : Nat) : ((ballotRule epoch c m).take : Multiset Expr).count (purpose k) =
      if k = c.key epoch then 1 else 0 := by
    have absent : purpose k ∉ (m.signers c).map (fun p => ballot m p (c.key epoch) ((m.next c).key (epoch+1))) := by
      simp [ballot,purpose,transitionLabel]
    have zero := List.count_eq_zero.mpr absent
    rw [Multiset.coe_count]
    change List.count (purpose k) (purpose (c.key epoch) :: _) = _
    by_cases h : k = c.key epoch
    · subst k; rw [List.count_cons_self,zero]; simp
    · have diff : purpose (c.key epoch) ≠ purpose k := by simpa [purpose] using Ne.symm h
      rw [List.count_cons_of_ne diff,zero,ite_eq_right h]
  have makes (k : Nat) : ((ballotRule epoch c m).produce : Multiset Expr).count (purpose k) =
      if k = (m.next c).key (epoch+1) then 1 else 0 := by
    by_cases h : k = (m.next c).key (epoch+1) <;> simp [ballotRule,purpose,receipt,transitionLabel,h]
  obtain ⟨same,result⟩ := advance_key one step.2 takes makes
  obtain ⟨time,code⟩ := Nat.pair_eq_pair.mp same
  obtain ⟨a,b⟩ := Nat.pair_eq_pair.mp code
  have eq : c = d := by cases c; cases d; congr
  exact ⟨time,eq,time ▸ result⟩

inductive History : Conf → List (Nat × Charter × Motion) → Conf → Prop where
  | nil (s) : History s [] s
  | cons {s t u e c m rest} (step : fires (s := s) (t := t) e c m) (tail : History t rest u) :
    History s ((e,c,m)::rest) u

/-- Replay the public motion log. Authenticity of the ballots is supplied by
the actual firings and does not follow from a well-sequenced log alone. -/
def readback (epoch : Nat) (c : Charter) : List (Nat × Charter × Motion) → Option Charter
  | [] => some c
  | (n,from_,m) :: tail =>
    if n = epoch ∧ from_ = c ∧ m.admissible c then readback (epoch+1) (m.next c) tail else none

/-- Each version and its electorate are read from the actual firing chain.
Every outstanding protected promise retains its original occurrence. -/
theorem ledger {s t : Conf} {log} (run : History s log t) (e : Nat) (c : Charter) (one : Current s (c.key e)) :
    ∃ d : Charter, readback e c log = some d ∧ Current t (d.key (e+log.length)) ∧ ∀ owner job issue,
      (promise owner job,issue) ∈ t.present ↔ (promise owner job,issue) ∈ s.present := by
  induction run generalizing e c with
  | nil => exact ⟨c,rfl,one,fun _ _ _ => Iff.rfl⟩
  | @cons s mid t n from_ m rest first _ ih =>
    obtain ⟨rfl,rfl,next⟩ := version one first
    obtain ⟨last,logOk,final,framed⟩ := ih (n+1) (m.next from_) next
    refine ⟨last,by simpa [readback,first.1] using logOk,by simpa only [List.length_cons,Nat.add_right_comm n 1 rest.length,Nat.add_assoc] using final,?_⟩
    intro owner job issue
    apply (framed owner job issue).trans
    apply frame_of first.2
    · simp [ballotRule,promise,purpose,ballot,transitionLabel]
    · simp [ballotRule,promise,purpose,receipt,transitionLabel]

namespace Controls

private def both : Charter := ⟨0,3⟩
private def solo : Charter := ⟨0,1⟩
private def exitMotion := Motion.resign 1
private def rejoin := Motion.amend both
private def leaveVote : Occ := (ballot exitMotion 1 (both.key 0) (solo.key 1),0)
private def returnVote (p : Nat) : Occ := (ballot rejoin p (solo.key 1) (both.key 2),0)
private def debt : Occ := (promise 1 4,25)
private def before : Conf := ⟨[],{(purpose (both.key 0),0),leaveVote,returnVote 0,returnVote 1,debt}⟩
private def leaving : Selection Occ := ⟨[(purpose (both.key 0),0),leaveVote],[],
  [(purpose (solo.key 1),0),(receipt exitMotion (both.key 0) (solo.key 1),0)]⟩
private def left := leaving.result Prod.fst (ballotRule 0 both exitMotion) before
private def joining : Selection Occ := ⟨[(purpose (solo.key 1),0),returnVote 0,returnVote 1],[],
  [(purpose (both.key 2),0),(receipt rejoin (solo.key 1) (both.key 2),0)]⟩
private def restored := joining.result Prod.fst (ballotRule 1 solo rejoin) left

theorem exit_and_readmission :
    History before [(0,both,exitMotion),(1,solo,rejoin)] restored ∧
    Current restored (both.key 2) ∧ debt ∈ restored.present := by
  have leavingOK : leaving.Valid ground Prod.fst (ballotRule 0 both exitMotion) before := by
    apply ground_valid <;> first | decide | simp [ballotRule,before]
  have joiningOK : joining.Valid ground Prod.fst (ballotRule 1 solo rejoin) left := by
    apply ground_valid <;> first | decide | simp [ballotRule,left,before,Selection.result,Selection.problem,Selection.equations]
  have run : History before [(0,both,exitMotion),(1,solo,rejoin)] restored :=
    .cons ⟨by decide,_,leavingOK,rfl⟩ (.cons ⟨by decide,_,joiningOK,rfl⟩ (.nil _))
  have start : Current before (both.key 0) := ContinuingRevision.current_of_labels (by decide)
  obtain ⟨_,_,endVersion⟩ := version (c := solo) (n := 1)
    (version start (show fires (s := before) (t := left) 0 both exitMotion from ⟨by decide,_,leavingOK,rfl⟩)).2.2
    (show fires (s := left) (t := restored) 1 solo rejoin from ⟨by decide,_,joiningOK,rfl⟩)
  obtain ⟨_,_,_,keep⟩ := ledger run 0 both start
  exact ⟨run,endVersion,(keep 1 4 25).mpr (by decide)⟩

theorem empty_and_nonmember_refused (e : Nat) :
    install? e ⟨0,0⟩ (.amend both) = none ∧ install? e solo (.resign 1) = none := ⟨rfl,rfl⟩

/-- An amendment cannot remove a member using only that member's
resignation ballot, although the two proposed charters have identical endpoints. -/
theorem same_endpoints_different_authority :
    exitMotion.next both = (Motion.amend solo).next both ∧
    ¬ ∃ after, fires (s := before) (t := after) 0 both (.amend solo) := by
  refine ⟨by decide,?_⟩
  rintro ⟨_,step⟩
  have needed := amendment_requires (p := 1) step (Or.inl (by decide))
  exact (by decide : ballot (.amend solo) 1 (both.key 0) (solo.key 1) ∉ labels Prod.fst before.present) needed

end Controls
end Mettapedia.CognitiveArchitecture.CharterRevision
