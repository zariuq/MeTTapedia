module

public import Mettapedia.OSLF.NativeTypes.GeneratedLogic.SerialChannels
public import Mettapedia.OSLF.Syntax.LambdaContextualRung

/-!
# Limits and controls for serial execution

A diverging local race has two terminal choices. Both survive a fixed
priority even though some intermediate states disappear. Reading the
other worker's status can instead remove a terminal result. A typed
channel control distinguishes a free variable moved under a binder
from a captured one.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.OSLF.NativeTypes.GeneratedLogic.Scheduling.SerialOrder.Controls

open _root_.Relation
open Mettapedia.Logic.Relation
open StrategyNeed (results)
open KeyedInterleaving (Step update Local)

abbrev State := Bool → Option Bool

def waiting : State := fun _ => none
def rightOnly : State := fun i => if i then some true else none

/-- At each waiting location choose either answer or loop in place. -/
def race (_ : Bool) (x _ : Option Bool) : Prop := x = none

abbrev unrestricted := Step (Cell := fun _ : Bool => Option Bool) race
abbrev ordered := serial (Cell := fun _ : Bool => Option Bool) race [false,true]

theorem covers (i : Bool) : i ∈ [false,true] := by cases i <;> simp

theorem same_finals :
    results ordered waiting = results unrestricted waiting :=
  serial_results covers

theorem any_winners (choices : Bool → Bool) :
    (fun i => some (choices i)) ∈ results ordered waiting := by
  apply (serial_factorization covers).mpr
  intro i
  exact ⟨.single rfl,fun _ h => (Option.some_ne_none _) (show some (choices i) = none from h)⟩

theorem both_can_loop :
    TransGen ordered waiting waiting ∧ TransGen unrestricted waiting waiting :=
  ⟨.single (.inl ⟨rfl,fun _ _ => rfl⟩),.single ⟨false,rfl,fun _ _ => rfl⟩⟩

/-- The state in which only the second worker has answered is lost. -/
theorem intermediate_lost :
    unrestricted waiting rightOnly ∧ ¬ ReflTransGen ordered waiting rightOnly := by
  have invariant : ∀ t, ReflTransGen ordered waiting t → t false = none → t true = none := by
    intro t path
    induction path with
    | refl => exact fun _ => rfl
    | tail _ edge ih =>
      intro still
      rcases edge with ⟨first,frame⟩ | ⟨idle,later⟩
      · exact (frame true (by decide)).trans (ih first)
      · have stayed := unchanged (.single later) (i := false) (by simp)
        exact False.elim (atKey_normal.mp idle none (stayed.symm.trans still))
  refine ⟨⟨true,rfl,?_⟩,fun path => ?_⟩
  · intro j ne
    cases j
    · rfl
    · contradiction
  · exact (Option.some_ne_none _) (show some true = none from invariant rightOnly path rfl)

/-- Even when recording only completed runs, asking whether a proof
passes through the right-hand answer first distinguishes the schedules. -/
theorem completed_history_lost :
    let done : State := fun _ => some true
    done ∈ results ordered waiting ∧ unrestricted waiting rightOnly ∧ unrestricted rightOnly done ∧
      ¬ (ordered waiting rightOnly ∧ ordered rightOnly done) := by
  intro done
  refine ⟨any_winners (fun _ => true),intermediate_lost.1,⟨false,rfl,?_⟩,
    fun history => intermediate_lost.2 (.single history.1)⟩
  intro j ne
  cases j
  · contradiction
  · rfl

/-- A write to either key now disables the other. The changed coordinate
alone does not determine enabledness. -/
def gate (_ : Bool) (s : State) (y : Option Bool) : Prop :=
  s false = none ∧ s true = none ∧ y = some true

abbrev gated := update (Cell := fun _ : Bool => Option Bool) gate
abbrev firstOnly := priority (propose (Cell := fun _ : Bool => Option Bool) gate) [false,true]

theorem hidden_read : ¬ Local (Cell := fun _ : Bool => Option Bool) gate := by
  intro locality
  have step : gate false rightOnly (some true) :=
    locality (i := false) (s := waiting) (t := rightOnly) rfl ⟨rfl,rfl,rfl⟩
  exact (Option.some_ne_none _) (show some true = none from step.2.1)

/-- Here priority drops a final state. The first enabled transition
wins the race for the shared guard. -/
theorem terminal_lost :
    rightOnly ∈ results gated waiting ∧ rightOnly ∉ results firstOnly waiting := by
  have first : propose (Cell := fun _ : Bool => Option Bool) gate false waiting
      (fun i => if i then none else some true) := by
    refine ⟨⟨rfl,rfl,rfl⟩,?_⟩
    intro j ne
    cases j
    · contradiction
    · rfl
  constructor
  · refine ⟨.single ⟨true,⟨rfl,rfl,rfl⟩,?_⟩,?_⟩
    · intro j ne
      cases j
      · rfl
      · contradiction
    · rintro t ⟨_,⟨_,bad,_⟩,_⟩
      exact (Option.some_ne_none _) (show some true = none from bad)
  · rintro ⟨path,_⟩
    rcases path.cases_head with eq | ⟨x,edge,tail⟩
    · exact (Option.some_ne_none _) (show some true = none from (congrFun eq true).symm)
    rcases edge with ⟨⟨_,_,win⟩,_⟩ | ⟨idle,_⟩
    · have stopped : IsNormal firstOnly x := by
        intro y h
        obtain ⟨_,_,⟨bad,_⟩,_⟩ := selected h
        exact (Option.some_ne_none _) (win.symm.trans bad)
      have same := stopped.reflTransGen_eq tail
      exact (Option.some_ne_none _) (show some true = none from win.symm.trans (congrFun same false).symm)
    · exact idle _ first

namespace Scoped

open Mettapedia.OSLF.Binding
open LambdaContextualRung
open Channels Channels.Row Multisets

abbrev Payload := Term sig [.term] .term

def ambient : Payload := .var .zero
def identity : Payload := lamT (.var .zero)
def body : Term sig [.term,.term] .term := lamT (.var (.succ .zero))
def preserved : Payload := lamT (.var (.succ .zero))

theorem lifted : inst body ambient = preserved ∧ inst body ambient ≠ identity := by
  have correct : inst body ambient = preserved := by
    simp only [inst,body,ambient,preserved,bind_lamT]
    rfl
  exact ⟨correct,by rw [correct]; intro h; cases h⟩

/-- Sending an open variable or an abstraction yields precisely the two
capture-avoiding replies. A captured reply cannot be a third outcome. -/
theorem replies (i : Bool) :
    let localRun := results (reacts exchange {permit} i) (pending ambient identity body)
    {delivered preserved} + {send identity} ∈ localRun ∧
    reply identity ambient body ∈ localRun ∧
    {delivered identity} + {send identity} ∉ localRun := by
  dsimp only
  constructor
  · apply (local_outcomes i ambient identity body).mpr
    left
    rw [← lifted.1]
    rfl
  constructor
  · exact (local_outcomes i ambient identity body).mpr (.inr rfl)
  · intro bad
    have mem : send identity ∈ ({delivered identity} + {send identity} : Multiset (Row (S := sig) [.term] .term .term)) :=
      by simp
    rcases (local_outcomes i ambient identity body).mp bad with left | right
    · have same := add_right_cancel left
      have impossible : inst body ambient = identity := Row.delivered.inj (by simpa using same.symm)
      exact lifted.2 impossible
    · rw [right] at mem
      simp [reply] at mem
      cases mem

end Scoped

end Mettapedia.OSLF.NativeTypes.GeneratedLogic.Scheduling.SerialOrder.Controls
