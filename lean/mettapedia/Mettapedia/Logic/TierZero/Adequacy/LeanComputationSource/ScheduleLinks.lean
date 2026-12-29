module

public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.ScheduleBook

/-!
# The three ordinary assumptions in a scheduled library

The displayed types reference the issued equality, equivalence,
nonemptiness or quotient entries. The order criterion supplies those
prerequisites. The source of a signature is checked at its own arity
before specialization to the surrounding question.
-/

@[expose] public section

set_option autoImplicit false
set_option maxRecDepth 32768
set_option smartUnfolding false
set_option Elab.async false

namespace Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource

open Mettapedia.GSLT.Compilation.Correctness
open CodedDerivations (Places)
open Mettapedia.Languages.Lean.Spec
open Revision

namespace BranchSchedule

noncomputable section

open Mettapedia.GSLT.LanguageDef.Parametric
open Files (Names)
open Ordinary (params)
open FamilyFormation.WrittenOut (T noSorts)
open UnseenValues (head)
open CanonicalSchedule (Item)

variable {N : Type} {xs : List Command} {large : Bool} {f : Key → N} {M : Places N}
    {D : Index N} {i : Item} {ci : ConstInfo} {U : Nat} {Ω : List (Ty H Empty)}
    {h : T (Names N) Ω head}

open UnseenValues (saying assumed atLevel)
open NumeralHeader (named)
open StandardInstallation (propRecord soundRecord choiceRecord)
open QuotientAdmission (u0 level_read_param0_1)
open LevelTransport (publish)
open IssuedVocabulary (Line)
open QuotientMembers (QuotientScope)
open SelectedSpine (TermAt)
open ReadbackOrdinary (Link)
open CodedDerivations

variable [DecidableEq N]

variable (M : Places N) (D : Index N) (one : Distinct f xs) (good : ordered [] xs = true)
include one good

theorem assumed_link (large : Bool) (U : Nat) (used : Entry.standard i ∈ published xs)
    (role : i ∈ ([.propositions,.classes,.choice] : List Item))
    (member : ci ∈ LeanDeclarations.Revised.records .empty (event large (.standard i)))
    (ownerAt : ci.name = CanonicalSchedule.owner i)
    {w : TermAt N (params ci.uvars)}
    (printed : ((directory f large xs D).book.scope M ci.uvars).write ci.type = some w)
    (text : line f large (.standard i) = publish (saying w assumed)) :
    Line (account M D f large xs U) (f (.inl i)) (line f large (.standard i)) := by
  let d := (directory f large xs D).book
  have found := (listed large D [] one good used).found
  have hit := stored large good used member
  have safe := allowed large (.standard i) member
  have history := (library large good).2.1
  obtain ⟨active,bound⟩ := (NameCoverage.safe history rfl).constant hit safe
  have link : Link (account M D f large xs U) d.names (f (.inl i)) (line f large (.standard i))
      ci.name ci (d.scope M ci.uvars) := by
    refine ⟨?_,active,hit,safe,NameCoverage.signature history (.of_history rfl history) hit safe,bound,
      w,assumed,text,printed,.sealed (stationary large _ member).2 .assumed⟩
    rw [ownerAt]
    exact found.primary
  refine .direct link ?_ (fun _ size => CallerLevels.directory M U size d)
  intro ls h _ _ address
  cases address
  rw [ownerAt]
  exact found.ordinary role M U ls

theorem proposition_link (large : Bool) (U : Nat) (used : Entry.standard .propositions ∈ published xs) :
    Line (account M D f large xs U) (f (.inl .propositions)) (line f large (.standard .propositions)) := by
  have eq := (listed large D [] one good (required good used List.mem_cons_self)).found
  have iff := (listed large D [] one good (required good used (.tail _ List.mem_cons_self))).found
  have scope : PropextAdmission.PropextScope ((directory f large xs D).book.scope M 0)
      (named (f (.inl .equivalence))) (atLevel (named (f (.inl .equality))) (Elimination.oneAt noSorts)) := by
    refine ⟨LevelFacts.zero M 0,iff.equivalence M 0,?_⟩
    rw [← one_level M 0]
    exact eq.equality M 0 _
  exact assumed_link M D one good large U used (ci := propRecord) (by decide)
    List.mem_cons_self rfl (PropextAdmission.write_propextType scope) rfl

theorem choice_link (large : Bool) (U : Nat) (used : Entry.standard .choice ∈ published xs) :
    Line (account M D f large xs U) (f (.inl .choice)) (line f large (.standard .choice)) := by
  have nonempty := (listed large D [] one good (required good used List.mem_cons_self)).found
  have scope : ChoiceAdmission.ChoiceScope ((directory f large xs D).book.scope M 1)
      (atLevel (named (f (.inl .existence))) u0) u0 := by
    refine ⟨level_read_param0_1 M,?_⟩
    rw [← level_read_param0_1 M]
    exact nonempty.existence M 1 _
  exact assumed_link M D one good large U used (ci := choiceRecord) (by decide)
    List.mem_cons_self rfl (ChoiceAdmission.write_choiceType scope) rfl

theorem sound_link (large : Bool) (U : Nat) (used : Entry.standard .classes ∈ published xs) :
    Line (account M D f large xs U) (f (.inl .classes)) (line f large (.standard .classes)) := by
  have eq := (listed large D [] one good (required good used List.mem_cons_self)).found
  have quot := (listed large D [] one good (required good used (.tail _ List.mem_cons_self))).found
  have scope : QuotientScope ((directory f large xs D).book.scope M 1) .v438
      (atLevel (named (f (.inl .quotient))) u0) (named (f (.inl .equality))) u0
      (LevelFacts.read M 1 (.param 1)) := by
    rw [← level_read_param0_1 M]
    exact ⟨LevelFacts.zero M 1,rfl,rfl,computed_level M 1 (.param 0),quot.quot M 1 (.param 0),
      quot.classOf M 1 (.param 0),eq.equality M 1 (.param 1)⟩
  refine assumed_link M D one good large U used (ci := soundRecord) (by decide)
    List.mem_cons_self rfl (QuotientMembers.write_soundType scope ?_) rfl
  have read := eq.equality M 1 (Revision.quotSort .v438 (.param 0))
  rw [computed_level M 1 (.param 0),level_read_param0_1 M] at read
  exact read

end
end BranchSchedule
end Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource
