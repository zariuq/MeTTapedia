module

public import Mettapedia.CognitiveArchitecture.PurposeRevisionOnTransform
public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.DialectsAsStrategies.HEOnTheStep.FramedMachines
public import Mathlib.Data.Nat.Pairing

/-! # Continuing standing and outstanding commitments across purpose changes

A ground revision names both versions, consumes both matching endorsements
and reads both standing rows. The revision number increases even if the
participants return to an earlier purpose. Standing and obligation rows are
framed at the level of occurrence identities. The frame theorem concerns
revision firings; discharging an obligation belongs to a separately
authorized rule.
-/

@[expose] public section

set_option autoImplicit false
namespace Mettapedia.CognitiveArchitecture.ContinuingRevision
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting
open NamesOnTheStep NamesOnTheStep.IssuingControls
open Mettapedia.Languages.ProcessCalculi.MeTTaCalculus.OccurrenceCommits (labels mem_fire)
open PurposeRevisionOnTransform (purpose endorsement transitionLabel revise)
open DialectsAsStrategies.HEOnTheStep (read_firing matched_map)
open FragmentsOfTheStep.GroundFirings (solved_of_valid ground_valid)

structure Edit where
  epoch : ℕ
  old : ℕ
  newPurpose : ℕ
  deriving DecidableEq, Repr

def Edit.source (e : Edit) := Nat.pair e.epoch e.old
def Edit.target (e : Edit) := Nat.pair (e.epoch+1) e.newPurpose
def seat (party : Bool) : Expr := .app (.sym 14) (.sym (if party then 1 else 0))
def promise (owner job : ℕ) := transitionLabel 15 owner job

def rule (e : Edit) : RuleInstance Expr := {revise e.source e.target with read := [seat false,seat true]}
abbrev Fires (s : Conf) (e : Edit) (t : Conf) := Step ground Prod.fst (rule e) s t

def Current (s : Conf) (version : ℕ) : Prop :=
  ∀ k, (labels Prod.fst s.present).count (purpose k) = if k = version then 1 else 0

def isPurpose : Expr → Bool
  | .app (.sym 10) (.sym _) => true
  | _ => false

theorem current_of_labels {c : Conf} {key : Nat}
    (snapshot : (labels Prod.fst c.present).filter (fun x => isPurpose x = true) = {purpose key}) : Current c key := by
  intro k
  rw [← Multiset.count_filter_of_pos (s := labels Prod.fst c.present) (p := fun x => isPurpose x = true)
    (a := purpose k) (by rfl),snapshot]
  by_cases same : k = key <;> simp [same,purpose]

private theorem taken_count (e : Edit) (k : ℕ) :
    ((rule e).take : Multiset Expr).count (purpose k) = if k = e.source then 1 else 0 := by
  by_cases same : k = e.source <;>
    simp [rule,revise,purpose,endorsement,transitionLabel,same]

private theorem made_count (e : Edit) (k : ℕ) :
    ((rule e).produce : Multiset Expr).count (purpose k) = if k = e.target then 1 else 0 := by
  by_cases same : k = e.target <;>
    simp [rule,revise,purpose,transitionLabel,same]

/-- A single current version determines which rule input was actually spent.
The other read and write rows can have arbitrary labels disjoint from purpose. -/
theorem advance_key {s t : Conf} {r : RuleInstance Expr} {current source target : ℕ}
    (one : Current s current) (fired : Step ground Prod.fst r s t)
    (takes : ∀ k, (r.take : Multiset Expr).count (purpose k) = if k = source then 1 else 0)
    (makes : ∀ k, (r.produce : Multiset Expr).count (purpose k) = if k = target then 1 else 0) :
    source = current ∧ Current t target := by
  obtain ⟨le,_,_,balance⟩ := read_firing fired
  have enough := Multiset.le_iff_count.mp le (purpose source)
  rw [takes,one] at enough
  have used : source = current := by by_contra h; simp [h] at enough
  refine ⟨used,fun k => ?_⟩
  rw [balance,Multiset.count_add,Multiset.count_sub,takes,makes,one,used,Nat.sub_self,Nat.zero_add]

theorem advances {s t : Conf} {e : Edit} {epoch old : ℕ}
    (one : Current s (Nat.pair epoch old)) (fired : Fires s e t) :
    e.epoch = epoch ∧ e.old = old ∧ Current t e.target := by
  obtain ⟨used,next⟩ := advance_key one fired (taken_count e) (made_count e)
  exact ⟨(Nat.pair_eq_pair.mp used).1,(Nat.pair_eq_pair.mp used).2,next⟩

def Protected (x : Expr) : Prop :=
  (∃ p, x = seat p) ∨ ∃ owner job, x = promise owner job

theorem frame_of {s t : Conf} {r : RuleInstance Expr} (fired : Step ground Prod.fst r s t) {o : Occ}
    (apartTake : o.1 ∉ r.take) (apartMake : o.1 ∉ r.produce) : o ∈ t.present ↔ o ∈ s.present := by
  obtain ⟨sel,legal,rfl⟩ := fired
  have mapped : sel.taken.map Prod.fst = r.take :=
    matched_map (Selection.models_problem ground legal (solved_of_valid legal)).2.1
  have noTake : o ∉ sel.taken := fun member => apartTake (mapped ▸ List.mem_map_of_mem member)
  have noMake : o ∉ sel.made := fun member => apartMake (legal.outputs ▸ List.mem_map_of_mem member)
  change o ∈ Mettapedia.Languages.ProcessCalculi.MeTTaCalculus.OccurrenceCommits.fire s.present sel.commit ↔ _
  rw [mem_fire]
  simp [Selection.commit,noTake,noMake]

theorem frame {s t : Conf} {e : Edit} (fired : Fires s e t) {o : Occ} (protect : Protected o.1) :
    o ∈ t.present ↔ o ∈ s.present := by
  have apartTake : o.1 ∉ (rule e).take := by
    rcases protect with ⟨p,h⟩ | ⟨owner,job,h⟩ <;> simp [h,rule,revise,seat,promise,purpose,endorsement,transitionLabel]
  have apartMake : o.1 ∉ (rule e).produce := by
    rcases protect with ⟨p,h⟩ | ⟨owner,job,h⟩ <;> simp [h,rule,revise,seat,promise,purpose,transitionLabel]
  exact frame_of fired apartTake apartMake

theorem authority {s t : Conf} {e : Edit} (fired : Fires s e t) (p : Bool) :
    seat p ∈ labels Prod.fst s.present ∧ endorsement p e.source e.target ∈ labels Prod.fst s.present := by
  obtain ⟨take,read,_,_⟩ := read_firing fired
  exact ⟨read _ (by cases p <;> simp [rule]),Multiset.mem_of_le take (by cases p <;> simp [rule,revise])⟩

inductive Run : Conf → List Edit → Conf → Prop where
  | nil (s) : Run s [] s
  | cons {s t u e log} (first : Fires s e t) (rest : Run t log u) : Run s (e::log) u

def readback (epoch old : ℕ) : List Edit → Option ℕ
  | [] => some old
  | e :: tail => if e.epoch = epoch ∧ e.old = old then readback (epoch+1) e.newPurpose tail else none

theorem certified_history {s t : Conf} {log : List Edit} (run : Run s log t) (epoch old : ℕ)
    (one : Current s (Nat.pair epoch old)) :
    ∃ last, readback epoch old log = some last ∧ Current t (Nat.pair (epoch + log.length) last) := by
  induction run generalizing epoch old with
  | nil => exact ⟨old,rfl,one⟩
  | @cons s mid t e tail first rest ih =>
    obtain ⟨time,goal,next⟩ := advances one first
    obtain ⟨last,read,final⟩ := ih (epoch+1) e.newPurpose (by simpa only [Edit.target,time] using next)
    exact ⟨last,by simpa [readback,time,goal] using read,
      by simpa only [List.length_cons, Nat.add_right_comm epoch 1 tail.length, Nat.add_assoc] using final⟩

theorem frame_history {s t : Conf} {log : List Edit} (run : Run s log t) {o : Occ} (protect : Protected o.1) :
    o ∈ t.present ↔ o ∈ s.present := by
  induction run with
  | nil => rfl
  | cons first _ ih => exact ih.trans (frame first protect)

end Mettapedia.CognitiveArchitecture.ContinuingRevision
