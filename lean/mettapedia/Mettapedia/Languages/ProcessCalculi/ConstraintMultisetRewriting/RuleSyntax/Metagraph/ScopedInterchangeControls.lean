module

public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.ScopedTransferSchedules
public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.ScopedRuleUseControls

/-! # Two actual edits beneath the same pair of binders
All four initial parts have the same term. A single shared capture may
feed two different uses. Watching a sibling's binder reference is not
equivalent to watching just its destination, nor to checking that both
final copies are well scoped. -/

@[expose] public section
set_option autoImplicit false
namespace Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.ScopedInterchangeControls
open Mettapedia.OSLF.Binding
open ContextualBinding.Controls
open ScopedRuleUse.Tests (lam inner swapped entire reverse_ repeats two)
open ScopedEncoding (Scope BindingContext fillContext)
open ScopedTransfers
open ScopedTransfers.Live (Rule)
open Publication (Address)
local instance : DecidableEq base.Srt := inferInstanceAs (DecidableEq Unit)
local instance : DecidableEq extended.Srt := inferInstanceAs (DecidableEq Unit)

abbrev outer (_ : Nat) : Scope extended := ([],())
abbrev Roots_ := ScopedOccurrences.Roots (S:=extended) outer
abbrev R := Request base declaration Nat
abbrev G := Rule base declaration Nat
def double : Term extended two () := pair (.var .zero) (.var .zero)
def root (b d : Term extended two ()) := lam (lam (pair (pair inner b) (pair inner d)))
def initial : Roots_ := fun o => if o=0 then some (root inner inner) else none

def src : Address Nat := (0,[0,0,0,0])
def aPort : Address Nat := (0,[0,0,0,1])
def bPort : Address Nat := (0,[0,0,1,1])

def a : R := ⟨fId,src,aPort,two,two,entire,reverse_⟩
def b : R := ⟨gId,src,bPort,two,two,entire,repeats⟩
def depends : R := ⟨gId,aPort,bPort,two,two,entire,entire⟩
def ordinary (r : R) : G := ⟨r,.pure true,fun _ => .pure true⟩

/-- This predicate observes which binder the selected variable denotes.
A constructor, missing part, or outer binder is not the nearest binder. -/
def nearest : Live.Q extended Nat Bool := .read ((0,aPort.2++[0]),(two,())) (fun reply =>
  match reply with
  | some ⟨_,.var v⟩ => .pure (CommonABT.index v == 0)
  | _ => .pure false)

def guarded : G := {ordinary b with demand:=nearest}
def restricted : G := {ordinary b with writer:=fun _ => nearest}
def traceOnly : G := {ordinary b with demand:=Mettapedia.Machines.ReadOnlyQuery.map (fun _ => true) nearest}
def world : Schedules.World base declaration outer Bool := ⟨initial,[]⟩
def pick (second : G) (left : Bool) : G := if left then ordinary a else second
def result (second : G) (word : List Bool) :=
  JointRound.run (Schedules.step (pick second)) world word
def finalRoot (second : G) (word : List Bool) := (result second word).bind (fun s => s.roots 0)

theorem footprints :
    independent a b = true ∧ independent a depends = false ∧ a.source=b.source := ⟨rfl,rfl,rfl⟩

theorem distinct_references : swapped ≠ ScopedRuleUse.Tests.inner := by intro h; cases h

def indexAt (host : Term extended [] ()) (p : Path) : Option Nat := do
  let value ← ScopedAddress.read host p (two,())
  match value with
  | .var i => return CommonABT.index i
  | .op _ _ => none

/-- The zipper includes old siblings. Replacing through the old zipper
after an independent edit would overwrite that edit. -/
theorem stale_zipper :
    let ctx := ((PartTransfer.atAs? (root inner inner) bPort.2 (two,())).get (by rfl)).1
    let erroneous := fillContext ctx double
    erroneous = root inner double ∧ erroneous ≠ root swapped double := by
  intro ctx erroneous; refine ⟨rfl,?_⟩
  intro h; have bad := congrArg (fun t => indexAt t (aPort.2++[0])) h
  change some 0 = some 1 at bad
  cases bad


end Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.ScopedInterchangeControls
