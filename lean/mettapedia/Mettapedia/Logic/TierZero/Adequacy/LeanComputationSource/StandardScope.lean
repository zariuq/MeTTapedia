module

public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.StandardRoles
public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.RenamedScope

/-!
# Names in the three standard statements

The source scope test observes precisely the earlier declarations
used by each statement. In particular the equality under the binders
of the quotient soundness statement is a genuine dependency.
-/

@[expose] public section

set_option autoImplicit false
set_option maxRecDepth 32768
set_option smartUnfolding false
set_option Elab.async false

namespace Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource

open Mettapedia.Languages.Lean.Spec
open ThreeFamilies (Symbol)
open NameTransport (move)
open QuotientAdmission (nameConst u0)
open Articles (Policy)
open UnseenValues (declared atLevel saying assumed)
open Mettapedia.GSLT.Compilation.Correctness.FamilyFormation.WrittenOut (noSorts)
open LibraryRenaming (Marked Scoped occurs)
open QuotientAgreement (answer)

namespace StandardDirectory

noncomputable section

theorem mark_quotient : Marked 0 (StandardQuestions.quotient .v438) := by
  intro g hit same
  change LevelTransport.publish (QuotientMembers.quotientScheme (declared (nameConst (g 0))) u0 .v438) =
    LevelTransport.publish (QuotientMembers.quotientScheme (declared (nameConst false)) u0 .v438) at same
  rw [hit] at same
  cases same

theorem mark_choice : Marked 2 StandardQuestions.choose := by
  intro g hit same
  change LevelTransport.publish (saying (ChoiceAdmission.choiceType (atLevel (declared (nameConst (g 2))) u0) u0) assumed) =
    LevelTransport.publish (saying (ChoiceAdmission.choiceType (atLevel (declared (nameConst false)) u0) u0) assumed) at same
  rw [hit] at same
  cases same

theorem mark_propositions {i : Symbol} (used : i = 0 ∨ i = 1) : Marked i StandardQuestions.propext := by
  intro g hit same
  change LevelTransport.publish (n := 0)
    (saying (PropextAdmission.propextType (declared (nameConst (g 1)))
      (atLevel (declared (nameConst (g 0))) (Elimination.oneAt noSorts))) assumed) =
    LevelTransport.publish (n := 0)
      (saying (PropextAdmission.propextType (declared (nameConst false))
        (atLevel (declared (nameConst false)) (Elimination.oneAt noSorts))) assumed) at same
  rcases used with rfl | rfl
  · rw [hit] at same
    cases other : g 1 <;> rw [other] at same <;> cases same
  · rw [hit] at same
    cases other : g 0 <;> rw [other] at same <;> cases same

theorem mark_sound {i : Symbol} (used : i = 0 ∨ i = 3) :
    Marked i (StandardQuestions.sound (answer .v438 u0)) := by
  intro g hit same
  change LevelTransport.publish (saying (QuotientMembers.soundType
      (atLevel (declared (nameConst (g 3))) u0) (declared (nameConst (g 0))) u0 (answer .v438 u0)) assumed) =
    LevelTransport.publish (saying (QuotientMembers.soundType
      (atLevel (declared (nameConst false)) u0) (declared (nameConst false)) u0 (answer .v438 u0)) assumed) at same
  rcases used with rfl | rfl
  · rw [hit] at same
    cases other : g 3 <;> rw [other] at same <;> cases same
  · rw [hit] at same
    cases other : g 0 <;> rw [other] at same <;> cases same

theorem local_quotient (p : Policy) : Scoped p [0] (StandardQuestions.quotient .v438) := by
  intro i unused
  fin_cases i <;> first | exact (unused (by decide +kernel)).elim | rfl

theorem local_choice (p : Policy) : Scoped p [2] StandardQuestions.choose := by
  intro i unused
  fin_cases i <;> first | exact (unused (by decide +kernel)).elim | rfl

theorem local_props (p : Policy) : Scoped p [0,1] StandardQuestions.propext := by
  intro i unused
  fin_cases i <;> first | exact (unused (by decide +kernel)).elim | rfl

theorem local_sound (p : Policy) : Scoped p [0,3] (StandardQuestions.sound (answer .v438 u0)) := by
  intro i unused
  fin_cases i <;> first | exact (unused (by decide +kernel)).elim | rfl

variable {N : Type}

inductive References (f : Symbol → N) (past : List N) : Policy → Prop
  | propositions : f 0 ∈ past → f 1 ∈ past → References f past .propext
  | choice : f 2 ∈ past → References f past .choose
  | classes : f 0 ∈ past → f 3 ∈ past → References f past .sound

variable [DecidableEq N] {f : Symbol → N} {past : List N}
    {p : Policy} {ci : ConstInfo} {S : Files.Says N}

theorem quotient_scope (policy : Policy) : Scoped policy past (quotient f).scheme ↔ f 0 ∈ past := by
  refine ⟨occurs mark_quotient,fun eq => LibraryRenaming.scope (local_quotient policy) ?_⟩
  intro i used
  obtain rfl := List.mem_singleton.mp used
  exact eq

theorem Statement.scope (request : Statement f p ci S) (policy : Policy) :
    Scoped policy past S ↔ References f past p := by
  cases request with
  | propositions =>
    refine ⟨fun h => .propositions (occurs (mark_propositions (.inl rfl)) h)
      (occurs (mark_propositions (.inr rfl)) h),?_⟩
    intro uses
    cases uses with
    | propositions eq iff =>
      apply LibraryRenaming.scope (local_props policy)
      exact List.forall_mem_cons.mpr ⟨eq,List.forall_mem_singleton.mpr iff⟩
  | choice =>
    refine ⟨fun h => .choice (occurs mark_choice h),?_⟩
    intro uses
    cases uses with
    | choice ne =>
      apply LibraryRenaming.scope (local_choice policy)
      exact List.forall_mem_singleton.mpr ne
  | classes =>
    refine ⟨fun h => .classes (occurs (mark_sound (.inl rfl)) h) (occurs (mark_sound (.inr rfl)) h),?_⟩
    intro uses
    cases uses with
    | classes eq quot =>
      apply LibraryRenaming.scope (local_sound policy)
      exact List.forall_mem_cons.mpr ⟨eq,List.forall_mem_singleton.mpr quot⟩

end
end StandardDirectory
end Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource
