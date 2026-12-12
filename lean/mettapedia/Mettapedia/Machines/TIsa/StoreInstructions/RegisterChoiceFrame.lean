module

public import Mettapedia.Machines.TIsa.StoreInstructions.RegisterProgramTIsa
public import Mettapedia.Machines.TIsa.StoreInstructions.RegisterProgramX86
public import Mettapedia.Machines.TIsa.StoreInstructions.ConditionFrameX86

/-!
# A register choice leaves the original ask frame

The returned choice tag authorizes installing a frame for the original
untried list, not for a speculative first match. A non-choice tag does not
authorize writing the frame.
-/


@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Machines.TIsa.StoreInstructions.RegisterChoiceFrame

open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting
open RuleSyntax.ComputedConditions (Condition)
open Derivation (Matcher Store)
open Derivation.Conditions (RegisterCode RegisterOp PointedMatch Answers Success Failure)
open Derivation.Conditions (answer)
open RegisterPlan (Plan)
open RegisterDispatch (readStep readTag)
open RegisterInstruction (Operands Fields Tag)
open ConditionFrame (Closure Captured)
open PackedOccurrences (Codes)

variable {F T V B : Type} [DecidableEq V]
  {M : Matcher T V B} {A : Answers F T V B} {s : Store V}
  {codec : Codes (PointedMatch V B)} {replies : Codes (B × V)}
  {closures : Codes (Closure F T V B)}
  {code rest : RegisterCode F T} {seed original : PointedMatch V B} {query : Condition F T} {values : List V}

theorem query_values (chosen : RegisterCode.execute M A s code seed = .choice query rest values original) :
    A.list query original.base.bindings = values ∧ 2 ≤ values.length := by
  induction code generalizing seed with
  | nil => cases chosen
  | cons op tail ih =>
    cases op with
    | test check =>
      cases found : check.apply M s seed.base with
      | none => simp [RegisterCode.execute, found] at chosen
      | some result => exact ih (by simpa [RegisterCode.execute, found] using chosen)
    | ask request =>
      cases found : A.list request seed.base.bindings with
      | nil => simp [RegisterCode.execute, found] at chosen
      | cons first suffix =>
        cases suffix with
        | nil =>
          cases tried : answer M A request seed first with
          | none => simp [RegisterCode.execute, found, tried] at chosen
          | some result => exact ih (by simpa [RegisterCode.execute, found, tried] using chosen)
        | cons second remaining =>
          simp only [RegisterCode.execute, found] at chosen
          cases chosen
          exact ⟨found, by simp⟩

def choiceClosure (query : Condition F T) (rest : RegisterCode F T) (original : PointedMatch V B)
    (sk : Success F T) (fk : Failure F T V B) : Closure F T V B :=
  ⟨query, .goals (rest.map RegisterOp.goal) sk, original, fk⟩

/-- The complete original query, with the untranslated register tail as
its source continuation, is available for compiling the choice frame. -/
def captureChoice (replies : Codes (B × V)) (closures : Codes (Closure F T V B))
    (plan : Plan M A s codec code seed (.choice query rest values original))
    (sk : Success F T) (fk : Failure F T V B) :
    Option (Captured replies closures M A (choiceClosure query rest original sk fk) values) :=
  (query_values plan.exact_exit).1 ▸
    (ConditionFrame.capture replies closures M A (choiceClosure query rest original sk fk) :
      Option (Captured replies closures M A (choiceClosure query rest original sk fk)
        (A.list query original.base.bindings)))

omit [DecidableEq V] in
theorem read_choice_word {op : Operands F T V B} {code : RegisterCode F T} {fields : Fields} {current word : Word}
    (read : readStep codec op code fields current word = some (.leave (.choice query rest values original))) :
    word = 2 := by
  obtain ⟨m, _, rest⟩ := Option.bind_eq_some_iff.mp read
  obtain ⟨update, _, endOfRead⟩ := Option.bind_eq_some_iff.mp rest
  obtain ⟨tag, tagRead, result⟩ := Option.bind_eq_some_iff.mp endOfRead
  have selected : tag = Tag.choice := by
    cases tag with
    | failed | returned | wrongMatch => cases result
    | advance =>
      obtain ⟨_, _, impossible⟩ := Option.map_eq_some_iff.mp result
      cases impossible
    | choice => rfl
  rw [selected] at tagRead
  by_contra notChoice
  simp only [readTag, if_neg notChoice] at tagRead
  split_ifs at tagRead <;> cases tagRead

private theorem tisa_choice_word_eq {exit : RegisterCode.Exit F T V B}
    (plan : Plan M A s codec code seed exit) (chosen : exit = .choice query rest values original)
    {state : WordExecution.State} (report : RegisterPlan.TIsa.Reports plan state) : state.registers 11 = 2 := by
  induction plan with
  | last =>
    have read := report.1
    rw [chosen] at read
    exact read_choice_word read
  | next _ _ _ _ _ ih => exact ih chosen report

theorem tisa_choice_word (plan : Plan M A s codec code seed (.choice query rest values original))
    {state : WordExecution.State} (report : RegisterPlan.TIsa.Reports plan state) : state.registers 11 = 2 :=
  tisa_choice_word_eq plan rfl report

private theorem x86_choice_word_eq {exit : RegisterCode.Exit F T V B}
    (plan : Plan M A s codec code seed exit) (chosen : exit = .choice query rest values original)
    {state : X86RegisterRefinement.State} (report : RegisterPlan.X86.Reports plan state) :
    X86RegisterRefinement.lookup state 11 = some 2 := by
  induction plan with
  | last =>
    obtain ⟨_, _, _, result, _, source⟩ := report
    rw [chosen] at source
    rw [read_choice_word source] at result
    exact result
  | next _ _ _ _ _ ih => exact ih chosen report

theorem x86_choice_word (plan : Plan M A s codec code seed (.choice query rest values original))
    {state : X86RegisterRefinement.State} (report : RegisterPlan.X86.Reports plan state) :
    X86RegisterRefinement.lookup state 11 = some 2 :=
  x86_choice_word_eq plan rfl report

end Mettapedia.Machines.TIsa.StoreInstructions.RegisterChoiceFrame
