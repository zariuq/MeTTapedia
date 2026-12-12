module

public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.BagReordering
public import Mettapedia.Languages.MeTTa.StoreAndDemand.FirstDemandBuffering
public import Mettapedia.Languages.MeTTa.StoreAndDemand.SearchCursor
public import Mettapedia.Machines.StoreAndDemand.PreferredFirstAnswer

/-!
# Retained alternatives across a nested edit

The call opens two right alternatives. The first publishes a nested
permutation. The second keeps its original source selection but reads
the current operand in its body. A new call instead opens the left
alternative. Keeping one returned answer is not permission to run the
unrequested second body.
-/


@[expose] public section

set_option autoImplicit false
set_option maxRecDepth 8192

namespace Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.NestedEquationDemandControls

open Mettapedia.Languages.MeTTa.PeTTa.LibTransform
open Mettapedia.Languages.MeTTa.StoreAndDemand.FirstDemandBuffering
open Mettapedia.OSLF.MeTTaIL.Syntax (Pattern)
open Mettapedia.GSLT.Compilation.EvaluationWirePaths (wire)
open Mettapedia.Algorithms.Compression.FramedTree (Tree)
open Publication

local instance : DecidableEq Tree := RuleDomains.Interchange.Ground.structuralEq

def left : Pattern := .apply "slot" [.fvar "left"]
def right : Pattern := .apply "slot" [.fvar "right"]
def members := [right,left,right]
def host := Pattern.apply "scene" [Pattern.mkBag members,.apply "spare" []]
def order : Equiv.Perm (Fin members.length) := Equiv.swap ⟨0,by decide⟩ ⟨1,by decide⟩

def bagSite : Address Nat := (0,(CollectionWire.resolve host [0]).getD [])
def operand : Address Nat := (0,(CollectionWire.resolve host [0,0]).getD [])

inductive Seen where
  | requiredError
  | firstRight
  | secondRight (leftNow : Bool)
  | freshLeft
  deriving DecidableEq

structure World where
  storage : Store Nat
  effects : List Seen

def start : World := ⟨⟨{0},fun _ => wire host⟩,[]⟩

def mark (s : World) (visit : Seen) : Trace World Seen :=
  .answer visit {s with effects := s.effects ++ [visit]} .done

def enter : Nat → Search World Seen
  | 0 => fun s =>
    match BagReordering.publish? s.storage bagSite members none order (fun _ => true) with
    | none => .done s
    | some current => mark {s with storage := current} .firstRight
  | 1 => fun s => mark s (.secondRight (decide (s.storage.read operand = some (wire left))))
  | _ => fun s => mark s .freshLeft

def openWord (s : World) : List Nat :=
  if s.storage.read operand = some (wire right) then [0,1]
  else if s.storage.read operand = some (wire left) then [2]
  else []

def call : Search World Seen := fun s => ((Search.superpose (openWord s)).bind enter) s

theorem resumed_body_reads_live_operand_without_reselecting :
    (call start).drain.1 = [.firstRight,.secondRight true] ∧
      openWord (call start).drain.2 = [2] ∧
      (call (call start).drain.2).drain.1 = [.freshLeft] := by
  exact ⟨rfl,rfl,rfl⟩

theorem an_unused_body_can_change_effects_without_changing_results_or_storage :
    let cut := (Search.once call start).drain
    let buffered := (afterDrain call start).drain
    cut.1 = buffered.1 ∧ cut.2.storage = buffered.2.storage ∧
      cut.2.effects = [.firstRight] ∧ buffered.2.effects = [.firstRight,.secondRight true] := by
  exact ⟨rfl,rfl,rfl,rfl⟩

section PreferredFirst

open Mettapedia.Languages.MeTTa.StoreAndDemand
open Mettapedia.Machines.StoreAndDemand
open Mettapedia.Machines.Cursor (advance resume)

abbrev ReplyValue := Except String Seen

def withError : Search World ReplyValue := fun world =>
  let arrived := {world with effects := world.effects ++ [.requiredError]}
  .answer (.error "failed") arrived fun reached =>
    (call reached).bind fun seen state => .answer (.ok seen) state .done

def isError : ReplyValue → Bool
  | .error _ => true
  | .ok _ => false

def preferred :=
  PreferredFirstAnswer.step (SearchCursor.next (World := World) (Answer := ReplyValue)) isError

def charged := FirstAnswer.provider preferred
def client := FirstAnswer.client ReplyValue Empty
def waiting := FirstAnswer.start preferred (⟨start,withError⟩,none)

theorem pause_keeps_the_error_and_does_not_run_the_reorder :
    match (advance charged client (fun _ _ => 1) 1 waiting).2 with
    | .done _ => False
    | .paused packet =>
      packet.2.2.2 = some (.error "failed") ∧
      packet.2.2.1.world.effects = [.requiredError] ∧
      packet.2.2.1.world.storage.read operand = some (wire right) := by
  exact ⟨rfl,rfl,rfl⟩

theorem resume_accepts_success_without_the_unused_nested_body :
    let completed := resume charged client (fun _ _ => 1) 2
      (advance charged client (fun _ _ => 1) 1 waiting)
    completed.1 = 2 ∧
      match completed.2 with
      | .paused _ => False
      | .done reached =>
        reached.2.1 = .answer (.ok .firstRight) ∧
        reached.2.2.2 = none ∧
        reached.2.2.1.world.effects = [.requiredError,.firstRight] ∧
        reached.2.2.1.world.storage.read operand = some (wire left) := by
  exact ⟨rfl,rfl,rfl,rfl,rfl⟩

end PreferredFirst

end Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.NestedEquationDemandControls
