module

public import Mettapedia.Machines.TIsa.StoreInstructions.ConditionAnswerTape
public import Mettapedia.Machines.TIsa.StoreInstructions.WordFrameTransfer

/-!
# Saved frames for conditions

An entered condition has the ordered tape from its query and a closure
holding its original match and the two continuations. A saved frame
records its position on that tape. Restore never evaluates the query
again and never resets the saved position.
-/


@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Machines.TIsa.StoreInstructions.ConditionFrame

open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting
open RuleSyntax.ComputedConditions (Condition RuleWithCondition)
open Derivation (Matcher Store)
open Derivation.Conditions
open PackedOccurrences (Codes)
open ConditionAnswerTape (Tape)

variable {F T V B : Type}

structure Closure (F T V B : Type) where
  question : Condition F T
  success : Success F T
  seed : PointedMatch V B
  older : Failure F T V B

def Closure.ask (closure : Closure F T V B) (allowance : Nat) (s : Store V) (candidates : List V) :
    Config F T V B :=
  .ask allowance s closure.question closure.success candidates closure.seed closure.older

def Closure.retry (closure : Closure F T V B) (allowance : Nat) (s : Store V) (candidates : List V) :
    Config F T V B :=
  .fail allowance s (.ask closure.question closure.success candidates closure.seed closure.older)

/-- The first entry uses the actual answer stream of the query at hand. -/
def entry (A : Answers F T V B) (closure : Closure F T V B) : List V :=
  A.list closure.question closure.seed.base.bindings

structure Captured (replies : Codes (B × V)) (closures : Codes (Closure F T V B))
    (M : Matcher T V B) (A : Answers F T V B) (closure : Closure F T V B) (points : List V) where
  tape : Tape replies M A closure.question closure.seed points
  fits : tape.words.length < 2 ^ 64
  handle : Word
  denotes : closures.encode closure = some handle

def capture (replies : Codes (B × V)) (closures : Codes (Closure F T V B))
    (M : Matcher T V B) (A : Answers F T V B) (closure : Closure F T V B) :
    Option (Captured replies closures M A closure (entry A closure)) := do
  let tape ← ConditionAnswerTape.enter replies M A closure.question closure.seed
  if fits : tape.words.length < 2 ^ 64 then
    match known : closures.encode closure with
    | some handle => some ⟨tape, fits, handle, known⟩
    | none => none
  else none

variable {replies : Codes (B × V)} {closures : Codes (Closure F T V B)}
  {M : Matcher T V B} {A : Answers F T V B} {closure : Closure F T V B} {points : List V}

def words (saved : Captured replies closures M A closure points) (pos : Nat) (tapeBase : Word) :
    WordFrameTransfer.Words 4 := fun field =>
  match field.val with
  | 0 => BitVec.ofNat 64 pos
  | 1 => BitVec.ofNat 64 saved.tape.words.length
  | 2 => tapeBase
  | _ => saved.handle

def advancePosition (length pos : Nat) : Nat := if pos < length then pos + 1 else pos

theorem Captured.decode_handle (saved : Captured replies closures M A closure points) :
    closures.decode saved.handle = some closure :=
  closures.reads saved.denotes

theorem distinct_position_and_closure (bank : WordRegion.Region 4) :
    Disjoint (X86PlacedMemory.footprint (bank.cell 0).address)
      (X86PlacedMemory.footprint (bank.cell 3).address) :=
  bank.separate_words (by decide)

variable [DecidableEq V] (P : List (RuleWithCondition F T))

theorem dispatch_ask (a : Nat) (s : Store V) (rest : List (Goal F T)) (sk : Success F T)
    (m : PointedMatch V B) (fk : Failure F T V B) (c : Condition F T) :
    Derivation.Conditions.execute M A P .askCondition (.solve a s (.condition c :: rest) m sk fk) =
      some ((⟨c, .goals rest sk, m, fk⟩ : Closure F T V B).ask a s (entry A ⟨c, .goals rest sk, m, fk⟩)) :=
  rfl

theorem dispatch_retry (a : Nat) (s : Store V) (pos : Nat) :
    Derivation.Conditions.execute M A P .retry (closure.retry a s (points.drop pos)) =
      some (closure.ask a s (points.drop pos)) :=
  rfl

end Mettapedia.Machines.TIsa.StoreInstructions.ConditionFrame
