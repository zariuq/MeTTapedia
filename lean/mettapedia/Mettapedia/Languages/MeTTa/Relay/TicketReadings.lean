module

import all Init.Prelude
public import Mettapedia.Languages.MeTTa.Relay.CourseRevision
public import Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Instances.ExecutableNumbersWithIdentity

/-!
# A name needed only by the input type

The method ignores its proof argument and returns the first captured
value. Its second local slot and an unrelated named reading can vary.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.MeTTa.Relay.TicketReadings

open Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation
open ConstantSubstitution
open TypedEquality TypedEquality.Normalization QuestionTelescope
open TowerNumbersModel (num zero succ)
open NumbersWithIdentity
open FamilyQuestions (Target Holds Opens)
open CourseRevision
open InductionArticle (Term)

def method : Term 2 := .lam (.var 1)
def input : Term 2 := .refl (.const `zero)
def domain : Term 2 := .id (.const `Nat) (.const `mark) (.const `zero)
def single : Group.Grouped Nat 2 := .one ⟨method,[input],[domain],.const `Nat,rfl⟩

def names (mark extra : Target 0) : Values Tower.Head 0 := fun c =>
  if c = `Nat then .const num else if c = `zero then .const zero else
  if c = `mark then mark else extra

def localValues (answer other : Target 0) : Sub Tower.Head 2 0 :=
  fun i => if i = 0 then answer else other

theorem which (a b c d x y z u : Target 0) :
    Exact single ids (names a b) (localValues x y) (names c d) (localValues z u) ↔
      x = z ∧ a = c := by
  have capture : liftSub (localValues x y) 1 = liftSub (localValues z u) 1 ↔ x = z := by
    change rename wk x = rename wk z ↔ x = z
    exact ⟨fun h => by simpa only [inst0_rename_wk] using congrArg (inst0 x) h,congrArg (rename wk)⟩
  simp [Exact,ports,conclusions,single,Group.Grouped.entries,method,input,domain,appSpine,
    ProductRecursion.send,Tm.mapHead,interpret,names,capture,or_imp,forall_and]

def level : Levels := ⟨.const 1,.const 0,.const 0⟩
local notation "R" => rules level
local notation "S₀" => setting level

def free : Sub Tower.Head 2 0 := localValues (.const zero) (.const num)
def old := names (.const zero) (.const zero)
def rewritten := names (.app (.lam (.var 0)) (.const zero)) (.const zero)

private theorem checked {t T : Target 0} (h : ExecutableChecking.accepts (S₀).R
    (ExecutableNumbersWithIdentity.choices level)
    (ExecutableNumbersWithIdentity.reducer level) 64 .nil t T) :
    Typed R .nil t T :=
  ExecutableChecking.accepts_sound (S := S₀)
    (facts _) (roots _) (heads _) (algebra _) (formed _)
    (ExecutableNumbersWithIdentity.choices level)
    (ExecutableNumbersWithIdentity.reducer level) h

def Accepted (v : Values Tower.Head 0) :=
  Group.Observations (Holds R .nil v free) (fun T A B => Opens R .nil v free T (.pi A B))
    (Holds R .nil v free) single.source single.shape single.heads single.report

private theorem ready {v : Values Tower.Head 0}
    (worker : Holds R .nil v free method (.pi domain (.const `Nat)))
    (reply : Holds R .nil v free input domain) : Accepted v := by
  apply Group.submit
  intro c hc
  simp only [single,Group.Grouped.entries,List.mem_singleton] at hc
  subst c
  exact ⟨_,worker,.ask (.basic .refl) reply .done⟩

theorem original : Accepted old := by
  apply ready <;> apply checked <;> decide +kernel

theorem same_type_new_reading :
    Accepted rewritten ∧ ¬ Exact single ids old free rewritten free := by
  constructor
  · apply ready <;> apply checked <;> decide +kernel
  · rw [old,free,rewritten,which]
    simp

theorem irrelevant (extra localSpare : Target 0) :
    Supported R .nil (names (.const zero) extra) (localValues (.const zero) localSpare) single := by
  have lived := reviewed (S := S₀) (facts level) (roots level) (heads level) .nil original
  apply transfer lived (SubstMor.identity _)
  rw [old,free,which]
  exact ⟨rfl,rfl⟩


/-- The returned number is unchanged. The *input* judgment would
equate zero and a successor, which the number model excludes. -/
theorem wrong_mark (n : Target 0) :
    ¬ Accepted (names (.app (.const succ) n) (.const zero)) := by
  intro seen
  have required := reviewed (S := S₀) (facts level) (roots level) (heads level) .nil seen
  have proof : Typed R .nil (.refl (.const zero))
      (.id (.const num) (.app (.const succ) n) (.const zero)) :=
    required input domain (by simp [conclusions,single,Group.Grouped.entries])
  have formed := Typed.isType (S := S₀) proof .nil
  obtain ⟨A,_,below⟩ := Typed.generation proof
  have eq := TypeLe.id_eq (S := S₀) (facts level) below formed .nil
  have sides := TypeEq.id_injective (facts level) (A := .const num)
    (a := .app (.const succ) n) (b := .const zero) eq.symm .nil
  exact Equal.ctor_discrimination (S := S₀) (laws level) (constants level) .nil
    (T := num) (ctors := TowerNumbersModel.ctors) numbers_role
    TowerNumbersModel.mem_zero TowerNumbersModel.mem_succ
    TowerNumbersModel.zero_ne_succ (as := []) (bs := [n]) sides.2.1.symm

end Mettapedia.Languages.MeTTa.Relay.TicketReadings
