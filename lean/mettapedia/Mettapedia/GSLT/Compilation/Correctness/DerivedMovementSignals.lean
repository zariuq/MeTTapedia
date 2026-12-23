module

public import Mettapedia.GSLT.Compilation.Correctness.DerivedMovementArrival
public import Mettapedia.GSLT.Compilation.Correctness.DerivedMovementStreams

/-!
# A successful infinite run and two incompatible readings of retry

The reporting policy hides a single arrival. A second policy may
announce or ignore a retry. The two choices coexist on the same
source and the same map of terms. Observing only mapped endpoints
does not determine whether an active source stays active.
-/

@[expose] public section
set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.AuthoredStages.Derived.Movement

open Mettapedia.OSLF.MeTTaIL Syntax ReferenceStep
open Structural (Event)
open Ordered.Native.Copying.Converting (Proof)

variable {A B C : Stage} {f g : Pattern → Pattern}

namespace Signal

open Prefixes.Online.Wait (arrived)
open Retry (retry)

def forever (x : Pattern) (w : Word) (valid : Checked machine.stage x x w) : Run machine :=
  ⟨fun _ => x,fun _ => w,fun _ => valid⟩

def waiting := forever retry [retrying.val] (Path.single _ retrying.property).checked
def signals := forever arrived [signal.val] issued.checked
def silent := forever arrived [] ((nil ..).mpr rfl)

def reaches : Run machine :=
  ⟨fun i => if i = 0 then retry else arrived, fun i => if i = 0 then [arrival.val] else [signal.val],
   by rintro (_|n)
      · exact (Path.single _ arrival.property).checked
      · exact issued.checked⟩

def delayed : Run machine :=
  ⟨fun _ => arrived,fun i => if i = 0 then [] else [signal.val],
    by rintro (_|n)
       · exact (nil ..).mpr rfl
       · exact issued.checked⟩

theorem work (n : ℕ) :
    waiting.count n = n ∧ signals.count n = n ∧ silent.count n = 0 ∧
    reaches.count n = n ∧ delayed.count n = n-1 := by
  induction n with
  | zero => exact ⟨rfl,rfl,rfl,rfl,rfl⟩
  | succ n ih =>
    obtain ⟨a,b,c,d,e⟩ := ih
    rw [Run.tick,Run.tick,Run.tick,Run.tick,Run.tick,a,b,c,d,e]
    cases n <;> exact ⟨rfl,rfl,rfl,rfl,rfl⟩

theorem arrivals : reporting.runs reaches delayed := by
  constructor
  · rintro (_|_) <;> rfl
  · rintro (_|_)
    · exact (reporting.once ..).mpr visible.2.1
    · exact (reporting.once ..).mpr visible.2.2.1

theorem continuing : reporting.runs waiting signals :=
  ⟨fun _ => rfl,fun _ => (reporting.once ..).mpr visible.1⟩

theorem fork : lossy.runs waiting signals ∧ lossy.runs waiting silent := by
  have hide : lossy.sends retrying.val [] := by
    refine ⟨(retrying,.ignore),List.mem_cons_self,rfl,?_⟩
    exact (Menu.at_key ..).mpr (of_decide_eq_true (by kernel_reflexivity))
  exact ⟨⟨fun _ => rfl,fun _ => (lossy.once ..).mpr (included _ _ visible.1)⟩,
    fun _ => rfl,fun _ => (lossy.once ..).mpr hide⟩

theorem nonvacuous : waiting.Active ∧ signals.Active ∧ ¬ silent.Active ∧
    reaches.Active ∧ delayed.Active := by
  have awake := waiting.unbounded.mpr fun n => ⟨n,(work n).1.ge⟩
  have first := reaches.unbounded.mpr fun n => ⟨n,(work n).2.2.2.1.ge⟩
  refine ⟨awake,policies.1 _ _ continuing awake,?_,first,policies.1 _ _ arrivals first⟩
  intro alive
  obtain ⟨n,h⟩ := silent.unbounded.mp alive 1
  rw [(work n).2.2.1] at h
  omega

end Signal

end Mettapedia.GSLT.Compilation.Correctness.AuthoredStages.Derived.Movement
