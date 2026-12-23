module

public import Mettapedia.Logic.TierZero.QDag

/-!
# Separating examples for proof graph storage and scheduling

The examples compare observers that can distinguish proposed schedules.
In particular, an observation is not a consumer, yet its position can
force the observed result to stay in a bank.
-/

@[expose] public section
set_option autoImplicit false

namespace Mettapedia.Logic.TierZero.QDag.Controls

inductive Kind where | term | proof
  deriving DecidableEq

open Kind

def held : Store Kind Nat := Store.empty.write (proof,.save) 7

theorem repeated :
    held.fetch [(proof,.keep 0),(proof,.take 0)] =
      some ([7,7], held.setBank proof [none]) := by
  rfl

theorem bad_order :
    held.fetch [(proof,.take 0),(proof,.keep 0)] = none := by
  rfl

theorem wrong_sort : held.read (term,.keep 0) = none := by
  rfl

theorem reuse :
    ((held.setBank proof [none]).write (proof,.save) 9).read (proof,.keep 0) =
      some (9,(held.setBank proof [none]).write (proof,.save) 9) := by
  rfl

def buried : Store Kind Nat :=
  ((Store.empty.write (proof,.push) 7).write (term,.push) 5).write (proof,.push) 9

theorem same_sort_shadows :
    (buried.read (proof,.borrow)).map Prod.fst = some 9 ∧
    (buried.read (term,.borrow)).map Prod.fst = some 5 := by
  exact ⟨rfl,rfl⟩

/-- Two operands of the same sort, with a third sort interleaved.
The result distinguishes all permutations of the arguments. -/
inductive Op where | leaf (a : Nat) | digits

def digits : Op → List Nat → Option Nat
  | .leaf n, [] => some n
  | .digits, [x,y,z] => some (100*x + 10*y + z)
  | _, _ => none

def sample : Tree Kind Op :=
  .node proof .digits [.node term (.leaf 2) [], .node proof (.leaf 3) [], .node term (.leaf 4) []]

theorem ordered (m : Store Kind Nat) :
    Tree.readOne (Tree.reverseArgs digits) m sample.mirror = some (234,m) := by
  rw [Tree.postorder]
  rfl

def tight : List (Action Kind Nat) :=
  [.output (proof,.save) 4, .input (proof,.take 0), .output (proof,.save) 7,
   .output (proof,.discard) 8, .input (proof,.take 0)]

theorem tight_peak :
    (summarize Store.empty tight).map (fun z =>
      (z.livePeak proof, z.final.width proof, Bank.live (z.final.bank proof))) =
      some (1,1,0) := by
  rfl

abbrev TestState := State Kind Nat Nat

def initial : TestState := ⟨10,.success,.empty⟩

def rejected : Record Kind Nat Nat :=
  ⟨[],[(proof,.save),(proof,.push)],fun _ _ _ => .refuse⟩

def failed : TestState :=
  ⟨10,.refused,(Store.empty.write (proof,.save) none).write (proof,.push) none⟩

theorem failed_pair : step true rejected initial = .commit failed := by rfl

theorem strict_stops : step false rejected initial = .refused .refused := by rfl

def tryUse (ports : List (Port Kind)) : Record Kind Nat Nat :=
  ⟨ports,[],fun _ w _ => .done (w+1) []⟩

theorem dependency_prevents_execution :
    step true (tryUse [(proof,.borrow)]) failed = .commit {failed with previous := .dependent} := by
  rfl

theorem malformed_precedes_dependency :
    step true (tryUse [(proof,.borrow),(proof,.keep 1)]) failed = .malformed := by
  rfl

def retry : Record Kind Nat Nat :=
  ⟨[(proof,.take 0)],[(proof,.save),(proof,.push)],fun _ _ _ => .interrupt⟩

def ticket : TestState := ⟨10,.success,Store.empty.write (proof,.save) (some 6)⟩

theorem interrupted_take :
    step true retry ticket = .resource ∧
    Result.state ticket (step true retry ticket) = ticket := by
  exact ⟨rfl,rfl⟩

def tested : Record Kind Nat Nat :=
  ⟨[],[],fun _ _ _ => .checkFailed⟩

theorem failed_observation :
    step true tested initial = .commit { initial with previous := .checkFailed } ∧
    step false tested initial = .refused .checkFailed := by
  exact ⟨rfl,rfl⟩

section Order
open Schedule

def base : World Nat Nat Nat := ⟨0,fun _ => none⟩

def capture : Let Nat Nat Nat := ⟨0,[],fun w _ => some w⟩

def extend : Event Nat Nat Nat :=
  .barrier fun w => some {w with context := w.context+1}

theorem cannot_cross_extension :
    (run base [.bind capture,extend]).bind (fun w => w.entries 0) = some 0 ∧
    (run base [extend,.bind capture]).bind (fun w => w.entries 0) = some 1 := by
  exact ⟨rfl,rfl⟩

def bad : Let Nat Nat Nat := ⟨0,[],fun _ _ => none⟩

theorem cannot_prune_failure :
    run base [.bind bad] = none ∧ run base [] = some base := by
  exact ⟨rfl,rfl⟩

end Order
end Mettapedia.Logic.TierZero.QDag.Controls
