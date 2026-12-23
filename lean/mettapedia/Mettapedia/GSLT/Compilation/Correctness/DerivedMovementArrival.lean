module

public import Mettapedia.GSLT.Compilation.Correctness.DerivedMovementMenu
public import Mettapedia.GSLT.Compilation.Correctness.DerivedOnlineWaiting

/-!
# Collapsing the distinction between retrying and arriving

Use the installed RetryProcess file. Retry and Arrived both go to
Arrived. The receiver can skip the change of state and still see
the recurring signal. If the receiver may also skip the original
retry loop, arbitrarily many active steps can disappear.
-/

@[expose] public section
set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.AuthoredStages.Derived.Movement

open Mettapedia.OSLF.MeTTaIL Syntax ReferenceStep
open Structural (Event)
open Ordered.Native.Copying.Converting (Proof)

variable {A B C : Stage} {f g : Pattern → Pattern}

namespace Signal

open Prefixes.Online.Wait (machineStage arrived)
open Retry (retry pulse)
open Mettapedia.GSLT.Control (SyntaxAction OperatorTemplates.term)
open Movement.Cycle (policy scan safe)

abbrev machine : Object := ⟨machineStage⟩

def replace := OperatorTemplates.term [⟨"Retry",0,arrived,rfl⟩]
theorem natural : SyntaxAction replace := .templates _

def retrying : Ticket machine := ⟨.fire pulse.val,pulse.property⟩
def arrival : Ticket machine := ⟨.fire Prefixes.Online.Wait.enter.val,Prefixes.Online.Wait.enter.property⟩

def signal : Ticket machine :=
  ⟨.fire Prefixes.Online.Wait.stay.val,Prefixes.Online.Wait.stay.property⟩

def comparison : Ticket machine := ⟨.convert arrived arrived .refl,by
  change Proof.refl.verify _ _ (.conv arrived arrived) = true
  simp [Proof.refl,Proof.verify,EngineCoded.Schematic.Uniform.Conversion.rules,Proof.verifyList]⟩

inductive Choice where
  | announce
  | arrive
  | still
  | compare
  | ignore
  deriving DecidableEq, Repr

def issued := Path.single signal.val signal.property

def offer : Choice → Menu.Entry machine
  | .announce => ⟨retrying.val,issued⟩
  | .arrive => ⟨arrival.val,.stay arrived⟩
  | .still => ⟨signal.val,issued⟩
  | .compare => ⟨comparison.val,.stay arrived⟩
  | .ignore => ⟨retrying.val,.stay arrived⟩

def reader := Menu.reader machine replace offer

def normal : Cycle.Plans machine Choice :=
  [(retrying,.announce),(arrival,.arrive),(signal,.still),(comparison,.compare),
   (signal,.ignore)]

def permissive : Cycle.Plans machine Choice := (retrying,.ignore)::normal

def reporting := policy reader normal
def lossy := policy reader permissive

theorem included : ∀ c ys, reporting.sends c ys → lossy.sends c ys := by
  rintro c ys ⟨t,mem,hit,done⟩
  exact ⟨t,List.mem_cons_of_mem _ mem,hit,done⟩

theorem visible :
    reporting.sends retrying.val [signal.val] ∧
    reporting.sends arrival.val [] ∧
    reporting.sends signal.val [signal.val] ∧
    reporting.sends comparison.val [] := by
  refine ⟨⟨(retrying,.announce),by simp [normal],rfl,?_⟩,
    ⟨(arrival,.arrive),by simp [normal],rfl,?_⟩,⟨(signal,.still),by simp [normal],rfl,?_⟩,
    ⟨(comparison,.compare),by simp [normal],rfl,?_⟩⟩ <;>
      exact (Menu.at_key ..).mpr (by exact of_decide_eq_true (by kernel_reflexivity))

set_option maxHeartbeats 2500000 in
theorem graph :
    scan reader normal = [arrival.val,comparison.val] ∧
      scan reader permissive = [retrying.val,arrival.val,comparison.val] := by
  apply of_decide_eq_true
  kernel_reflexivity

set_option maxHeartbeats 2500000 in
theorem audit : safe reader normal ∧ ¬safe reader permissive := by
  simp only [safe,graph.1,graph.2]
  apply of_decide_eq_true
  kernel_reflexivity

theorem policies : reporting.PreservesProgress ∧ ¬lossy.PreservesProgress :=
  ⟨(Cycle.exact ..).mp audit.1,fun h => audit.2 ((Cycle.exact ..).mpr h)⟩

end Signal

end Mettapedia.GSLT.Compilation.Correctness.AuthoredStages.Derived.Movement
