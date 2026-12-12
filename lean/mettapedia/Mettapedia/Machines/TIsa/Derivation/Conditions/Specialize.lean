module

public import Mettapedia.Machines.TIsa.Derivation.Conditions.StaticAsk
public import Mettapedia.Machines.Supercompilation.Driving

/-!
# Specializing computed conditions of a rule

Drive known queries in the existing residual graph. An entry is keyed by a question and the
bindings on which it was specialized, not by a rule name or by an observed answer. The graph
is compiled for an immutable condition service. A missing or live query returns to ordinary
execution before it has done any of that query's work.
-/


@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Machines.Supercompilation.Graph

open ReadOnlyQuery ReadOnlySpecialization

variable {Config Key Value View : Type} [DecidableEq Config]
  {describe : Description Config Key Value View}

/-- Compiling against one memory does not require re-reading it at each entry in that very
memory. Every captured prefix agrees with it, including prefixes from folded blocks. -/
theorem drive_captures_agree (static : Key → Bool) (memory : Key → Value) (reads visits : Nat)
    (roots : List Config) (blocks : Graph describe)
    (earlier : ∀ b ∈ blocks, Agrees memory b.residual.reads) :
    ∀ b ∈ drive static memory reads visits roots blocks, Agrees memory b.residual.reads := by
  induction visits generalizing roots blocks with
  | zero => exact earlier
  | succ n ih =>
    cases roots with
    | nil => exact earlier
    | cons config rest =>
      cases found : lookup blocks config with
      | some _ => simpa only [drive, found] using ih rest blocks earlier
      | none =>
        simp only [drive, found]
        apply ih
        intro b member
        rcases List.mem_cons.mp member with rfl | member
        · exact drive_agrees static memory reads (describe config)
        · exact earlier b member

theorem lookup_captures_agree (memory : Key → Value) (blocks : Graph describe)
    (accurate : ∀ b ∈ blocks, Agrees memory b.residual.reads) (config : Config)
    {residual : Residual (describe config)} (found : lookup blocks config = some residual) :
    Agrees memory residual.reads := by
  induction blocks with
  | nil => cases found
  | cons block rest ih =>
    by_cases same : block.config = config
    · subst config
      simp only [lookup, dite_true, Option.some.injEq] at found
      subst residual
      exact accurate block (List.mem_cons_self ..)
    · apply ih (fun b member => accurate b (List.mem_cons_of_mem _ member))
      simpa only [lookup, dif_neg same] using found

end Mettapedia.Machines.Supercompilation.Graph

namespace Mettapedia.Machines.TIsa.Derivation.Conditions

open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting
open RuleSyntax.ComputedConditions (Condition RuleWithCondition Tabulation callRow)
open Supercompilation (Boundary Description Graph)
open ReadOnlyQuery ReadOnlySpecialization

variable {F T V B : Type}

/-- Ordered fields of a call and its input bindings. No answer occurrence is part of the key. -/
abbrev AskKey (F T B : Type) := (F × T × List T) × B

def AskKey.ofCondition (c : Condition F T) (bindings : B) : AskKey F T B :=
  ((c.name, c.value, c.arguments), bindings)

def AskKey.condition (key : AskKey F T B) : Condition F T := ⟨key.1.2.1, key.1.1, key.1.2.2⟩

@[simp] theorem AskKey.condition_ofCondition (c : Condition F T) (bindings : B) :
    (AskKey.ofCondition c bindings).condition = c := rfl

@[simp] theorem AskKey.bindings_ofCondition (c : Condition F T) (bindings : B) :
    (AskKey.ofCondition c bindings).2 = bindings := rfl

def askMemory (A : Answers F T V B) (key : AskKey F T B) : List V := A.list key.condition key.2

/-- Describe a condition by its read followed by pure calculation of its residual. `halted`
marks the end of the descriptor, not completion of the caller. -/
def askDescription (M : Matcher T V B) (table : Tabulation F T) :
    Description (AskKey F T B) (AskKey F T B) (List V) (StaticAsk V B) :=
  fun key => .read key fun points => .pure
    ⟨true, [], StaticAsk.build M (callRow table key.condition) key.2 points⟩

/-- The compiled graph carries evidence of the snapshot it was compiled for. -/
structure SpecializedAsks (M : Matcher T V B) (A : Answers F T V B) where
  blocks : Graph (askDescription M A.table)
  captures : ∀ b ∈ blocks, Agrees (askMemory A) b.residual.reads

namespace SpecializedAsks

variable [DecidableEq F] [DecidableEq T] [DecidableEq B]
  {M : Matcher T V B} {A : Answers F T V B}

/-- Drive precisely the statically selected conditions of the supplied definitions, under the
entry bindings. Repeated keys fold to one block. The program's rule order is untouched. -/
def compile (M : Matcher T V B) (A : Answers F T V B) (static : AskKey F T B → Bool)
    (entries : List (RuleWithCondition F T × B)) : SpecializedAsks M A :=
  let roots := entries.flatMap fun (rule, bindings) => rule.conditions.map (AskKey.ofCondition · bindings)
  ⟨Graph.compile (askDescription M A.table) static (askMemory A) 1 roots.length roots,
    Graph.drive_captures_agree static (askMemory A) 1 roots.length roots [] (by simp)⟩

/-- Enter only a fully driven question. Its result is looked up, not recomputed from the service. -/
def resolve? (plan : SpecializedAsks M A) (c : Condition F T) (bindings : B) :
    Option { block : StaticAsk V B // block = StaticAsk.compile M A c bindings } :=
  let key := AskKey.ofCondition c bindings
  match found : plan.blocks.lookup key with
  | none => none
  | some block =>
    match ready : block.suffix with
    | .read _ _ => none
    | .pure boundary => some ⟨boundary.view, by
      have agreed := Graph.lookup_captures_agree (askMemory A) plan.blocks plan.captures key found
      have same := block.exactOn (askMemory A) agreed
      rw [ready] at same
      simpa [observeSuffix, ReadOnlyQuery.run, askDescription, askMemory, key, StaticAsk.compile] using
        congrArg (fun result => result.answer.view) same⟩

variable [DecidableEq V] (plan : SpecializedAsks M A) (P : List (RuleWithCondition F T))

/-- Offer one segment of the actual conditions machine, at exactly the entry which has been
compiled. A dynamic goal, a different binding, or a missing block keeps the ordinary state. -/
def prepare (stopAtFiring : Bool := false) :
    (state : (core M A P stopAtFiring).State) → Option (Specialization.Driving.Advance (core M A P stopAtFiring) state)
  | .solve a s (.condition c :: gs) m sk fk =>
    (plan.resolve? c m.base.bindings).map fun ⟨block, exactBlock⟩ =>
      block.advance M A P a s c gs m sk fk exactBlock stopAtFiring
  | _ => none

/-- A compiled prefix under its source debit can hand the entire reached configuration back.
This is equality before interpreting the observation, and hence also preserves every observer
of the remaining bounded execution. -/
theorem handback (visits allowance : Nat) (state : Config F T V B) :
    let driven := Specialization.Driving.run (core M A P) (plan.prepare P false) visits allowance state
    let suffix := (core M A P).runSlice (allowance - driven.used) driven.target
    (suffix.1, driven.used + suffix.2) = (core M A P).runSlice allowance state :=
  (Specialization.Driving.run (core M A P) (plan.prepare P false) visits allowance state).continue_exact

end SpecializedAsks

end Mettapedia.Machines.TIsa.Derivation.Conditions
