module

public import Mettapedia.GSLT.Compilation.Correctness.DerivedMovementCycles
public import Mettapedia.GSLT.Compilation.Correctness.DerivedMovementJoin

/-!
# The displayed equation is part of the proof

The same one-command request has infinitely many supported responses
at the first conversion level, each with a different checking cost.
This concerns replay of a supplied derivation. It gives no lower bound
on the cost of finding just one certificate.
-/

@[expose] public section
set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.AuthoredStages.Derived.Movement

open Mettapedia.OSLF.MeTTaIL Syntax ReferenceStep
open Structural (Event)
open Ordered.Native.Copying.Converting (Proof)

variable {A B C : Stage} {f g : Pattern → Pattern}

namespace Join

open Frames
open Ordered.ConvertedJobs (pending resume middleProof longer)

theorem direct : checked middleProof := typed_and_tested.2.1
theorem indirect : checked longer := typed_and_tested.2.2.1

theorem bad : ¬checked (Proof.raw 0 pending resume) ∧ ¬checked .refl ∧
    ¬checked middleProof.reverse := typed_and_tested.2.2.2

theorem command_eq {p q : Proof} (left : checked p) (right : checked q) :
    response p left = response q right ↔ p = q := by
  constructor
  · intro h
    have eq := congrArg Path.steps h
    change [Command.convert pending resume p] = [.convert pending resume q] at eq
    simpa using eq
  · rintro rfl
    rfl

abbrev run (n : ℕ) (p : Proof) :=
  Check.visit Shop.target.provider Shop.target.definition n (some [(claim,p)])

theorem two : run 2 middleProof = (some [],2) :=
  Check.cost _ _ claim middleProof direct 2 (by decide +kernel)

theorem four : run 4 longer = (some [],4) :=
  Check.cost _ _ claim longer indirect 4 (by decide +kernel)

theorem pending_at_two : Check.status (run 2 longer).1 = .pending := by
  apply Check.paused
  · exact List.forall_mem_singleton.mpr indirect
  · decide +kernel

theorem same_level : middleProof.depth = 1 ∧ longer.depth = 1 := by decide +kernel

theorem different : response middleProof direct ≠ response longer indirect := by
  intro eq
  have count := congrArg Check.nodes ((command_eq direct indirect).mp eq)
  change 2 = 4 at count
  contradiction

def loop := Check.turn pending resume middleProof

theorem legitimate (n : ℕ) : checked (loop n) :=
  Check.honest (x := pending) (y := resume) direct n

def history (n : ℕ) := response (loop n) (legitimate n)

theorem distinguish : Function.Injective history := by
  intro i j eq
  exact Check.separate _ _ middleProof ((command_eq _ _).mp eq)

theorem read (n : ℕ) :
    program.result request [.explain (loop n)] = some (history n) :=
  respond _ (legitimate n)

theorem requests (n : ℕ) :
    (loop n).depth = 1 ∧ run (2 + 7*n) (loop n) = (some [],2 + 7*n) := by
  have count : Check.nodes (loop n) = 2 + 7*n := Check.length ..
  refine ⟨(Check.depth ..).trans same_level.1,?_⟩
  exact (Check.cost _ _ claim (loop n) (legitimate n) (2 + 7*n) count.le).trans
    (congrArg (Prod.mk _) count)

theorem no_limit (n : ℕ) : Check.status (run n (loop (n+1))).1 = .pending :=
  Check.still_waiting (x := pending) (y := resume) direct n

theorem offered (n : ℕ) :
    program.view.carries request (history n) ∧ Silent (history n).steps ∧
    (history n).steps ≠ [] :=
  ⟨(program.exact ..).mp ⟨_,read n⟩,rfl,List.cons_ne_nil _ _⟩

end Join

end Mettapedia.GSLT.Compilation.Correctness.AuthoredStages.Derived.Movement
