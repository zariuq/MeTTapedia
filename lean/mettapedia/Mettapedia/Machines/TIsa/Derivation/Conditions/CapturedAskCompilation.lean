module

public import Mettapedia.Machines.TIsa.Derivation.Conditions.RetainedAsks

/-!
# Capturing code and its dependencies from one question

For a known condition, the same observation supplies the ordered answer candidates for the
machine's residual and the theory reads for its stamp. The read ledger counts visits to theory
cells during preparation, not matching, key deduplication, or stamp maintenance.
-/


@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Machines.TIsa.Derivation.Conditions.StampedAsks

open Mettapedia.GSLT.Contracts.ReadWindowCuts (Cut)
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting
open RuleSyntax.ComputedConditions (RuleWithCondition Tabulation callRow)
open ReadOnlyQuery ReadOnlySpecialization VersionedValidation

variable {F T V B Key Cell Class : Type} {steps : Nat}
  {M : Matcher T V B} {table : Tabulation F T}

def knownBlock (key : AskKey F T B) (points : List V) : ConditionBlock M table :=
  let next (candidates : List V) : Program (AskKey F T B) (List V)
      (Supercompilation.Boundary (AskKey F T B) (StaticAsk V B)) :=
    .pure ⟨true, [], StaticAsk.build M (callRow table key.condition) key.2 candidates⟩
  ⟨key, Residual.pull (key := key) (next := next) (value := points) (Residual.keep (next points))⟩

@[simp] private theorem knownBlock_reads (key : AskKey F T B) (points : List V) :
    (knownBlock (M := M) (table := table) key points).residual.reads = [(key, points)] := rfl

private theorem knownBlock_agrees (query : Query F T B V Key Cell) (theory : Key → Cell) (key : AskKey F T B) :
    Agrees (askMemory (snapshotAnswers table query theory))
      (knownBlock (M := M) (table := table) key (ReadOnlyQuery.run theory (query key)).answer).residual.reads := by
  intro read found
  rw [knownBlock_reads, List.mem_singleton] at found
  subst read
  exact askMemory_snapshotAnswers table query theory key

variable [DecidableEq Class] [DecidableEq F] [DecidableEq T] [DecidableEq B]

/-- Only the questions chosen for specialization are read. Repeated uses of the same
question with the same bindings share one block, but nothing removes repeated answers. -/
def knownKeys (static : AskKey F T B → Bool) (entries : List (RuleWithCondition F T × B)) : List (AskKey F T B) :=
  ((entries.flatMap fun (rule, bindings) => rule.conditions.map (AskKey.ofCondition · bindings)).filter static).dedup

theorem knownKeys_nodup (static : AskKey F T B → Bool) (entries : List (RuleWithCondition F T × B)) :
    (knownKeys static entries).Nodup := List.nodup_dedup _

structure Compilation (query : Query F T B V Key Cell) (history : History steps Key Cell)
    (classOf : Key → Class) (version : Cut steps → Class → Nat) (before : Cut steps) where
  cache : StampedAsks (M := M) (table := table) query history classOf version before
  queryReads : Nat

def compileEntry (M : Matcher T V B) (table : Tabulation F T) (query : Query F T B V Key Cell)
    (history : History steps Key Cell) (classOf : Key → Class) (version : Cut steps → Class → Nat)
    (before : Cut steps) (key : AskKey F T B) : (ConditionBlock M table × Stamp Class) × Nat :=
  let observed := ReadOnlyQuery.run (history before) (query key)
  let block := knownBlock (M := M) (table := table) key observed.answer
  ((block, takeStamp classOf version before observed.reads), observed.reads.length)

/-- Build residuals of the existing conditions machine, together with their stamps. A
question not selected here continues to execute as an ordinary condition. -/
def compileKnown (M : Matcher T V B) (table : Tabulation F T) (query : Query F T B V Key Cell)
    (history : History steps Key Cell) (classOf : Key → Class) (version : Cut steps → Class → Nat)
    (before : Cut steps) (static : AskKey F T B → Bool) (entries : List (RuleWithCondition F T × B)) :
    Compilation (M := M) (table := table) query history classOf version before :=
  let built := (knownKeys static entries).map (compileEntry M table query history classOf version before)
  { cache :=
      { entries := built.map Prod.fst
        answersAgree := by
          intro entry found
          simp only [built, List.map_map] at found
          obtain ⟨key, _, rfl⟩ := List.mem_map.mp found
          exact knownBlock_agrees query (history before) key
        records := by
          intro entry found
          simp only [built, List.map_map] at found
          obtain ⟨key, _, rfl⟩ := List.mem_map.mp found
          simp [compileEntry, Function.comp_apply, questionReads] }
    queryReads := (built.map Prod.snd).sum }

theorem compiled_keys (query : Query F T B V Key Cell) (history : History steps Key Cell)
    (classOf : Key → Class) (version : Cut steps → Class → Nat) (before : Cut steps)
    (static : AskKey F T B → Bool) (entries : List (RuleWithCondition F T × B)) :
    (compileKnown M table query history classOf version before static entries).cache.entries.map
      (fun entry => entry.1.config) = knownKeys static entries := by
  simp [compileKnown, compileEntry, List.map_map, Function.comp_def, knownBlock]

theorem compiled_queryReads (query : Query F T B V Key Cell) (history : History steps Key Cell)
    (classOf : Key → Class) (version : Cut steps → Class → Nat) (before : Cut steps)
    (static : AskKey F T B → Bool) (entries : List (RuleWithCondition F T × B)) :
    (compileKnown M table query history classOf version before static entries).queryReads =
      ((knownKeys static entries).map fun key => (ReadOnlyQuery.run (history before) (query key)).reads.length).sum := by
  simp [compileKnown, compileEntry, List.map_map, Function.comp_def]

end Mettapedia.Machines.TIsa.Derivation.Conditions.StampedAsks
