module

public import Mettapedia.Machines.TIsa.Questions.WideSum
public import Mettapedia.Machines.TIsa.Questions.Scan

/-!
# Controls at a private host handoff

With one read remaining the current sum is still representable.
The last reply makes it overflow. No host answer was published by
the first image. An unconditional wrap or a treated-as-absent
refusal would both change the result.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Machines.TIsa.Questions

open Mettapedia.Machines.ReadOnlyQuery


open SourceSyntax WordExecution

namespace Sum

/-- The issued action can be computed without unfolding the physical
register allocation. This is a consequence of the assembly theorem. -/
theorem one_visit (s : Input) (w : State) (packed : pack s = some w) :
    physical.issue (install w) =
      match signed.turn s with
      | none => .decline
      | some x => encode physical.enter x := by
  have eq := (physical.assembly.program (installed w)).observe_eq
    physical.readNext physical.readRet
  have input : signed.input s = some w := packed
  rw [Placement.issue, show physical.poll (install w) = false from rfl, Interface.turn]
  simp only [Bool.false_eq_true, ite_false, eq, input, Option.bind_eq_bind, Option.bind_some]
  cases signed.receive _ <;> rfl

def sourceAt (z : Int) (k : ℕ) : Option Int :=
  if k = 1 then some 9223372036854775807 else if k = 0 then some z else none

private theorem late :
    let a := (9223372036854775807 : Int)
    let w := initial 0 a 1 false
    physical.issue (install w) = .decline := by
  dsimp only
  rw [one_visit (.more 0 9223372036854775807 1) _ rfl]
  suffices signed.turn (.more 0 9223372036854775807 1) = none by rw [this]
  simp only [signed,Interface.turn,addition,FundedLoop.Extended.conserves]
  rfl

theorem overflow :
    let s := Input.more 2 0 0
    let world := sourceAt 1
    let v := drive physical.issue (some ∘ world) 3 (install (initial 2 0 0 false))
    v.atCut = .declined ∧ v.calls = 2 ∧ v.turns = 3 ∧
    ((narrow world).tryAt 3 s).otherwise ((hosted world).tryAt 3 s) =
      .observed (some (some 9223372036854775808)) := by
  intro s world v
  have e : physical.issue (install (initial 2 0 0 false)) =
      .ask 1 (fun reply => physical.enter (match reply with
        | none => .missing
        | some x => .more 1 0 x)) := by
    rw [one_visit (.more 2 0 0) _ rfl]
    simp only [signed,Interface.turn,addition,FundedLoop.Extended.conserves]
    rfl
  have f : physical.issue (install (initial 1 0 9223372036854775807 false)) =
      .ask 0 (fun reply => physical.enter (match reply with
        | none => .missing
        | some x => .more 0 9223372036854775807 x)) := by
    rw [one_visit (.more 1 0 9223372036854775807) _ rfl]
    simp only [signed,Interface.turn,addition,FundedLoop.Extended.conserves]
    rfl
  have trace : v = ⟨.declined,3,2⟩ := by
    unfold v
    rw [drive,e]
    change (drive physical.issue (some ∘ world) 2
      (install (initial 1 0 9223372036854775807 false))).add 1 = _
    rw [drive,f]
    change ((drive physical.issue (some ∘ world) 1
      (install (initial 0 9223372036854775807 1 false))).add 1).add 1 = _
    rw [drive,late]
    rfl
  rw [trace,both]
  exact ⟨rfl,rfl,rfl,rfl⟩

theorem missing :
    ((narrow (fun _ => none)).tryAt 2 (.more 1 0 0)).otherwise
      ((hosted (fun _ => none)).tryAt 2 (.more 1 0 0)) = .observed (some none) := by
  rw [both]
  rfl

/-- A packet with an absent row is a real reply. A service declining
to answer has supplied no such packet. -/
theorem refused :
    let p : Phase Int ℕ (Option Int) (Option Int) :=
      .waiting 0 (fun reply => some (reply.getD (-1)))
    tick (fun _ => .interrupt) (fun _ => none) p = .declined ∧
    tick (fun _ => .interrupt) (fun _ => some none) p = .executing (-1) ∧
    Trial.otherwise (.interrupted : Trial (Option Int)) (.observed (some none)) = .interrupted :=
  ⟨rfl,rfl,rfl⟩

/-- A changed negative read cannot be silently retained. -/
theorem changed :
    let s := Input.more 1 0 0
    let current := fun _ : ℕ => some (5 : Int)
    let previous := fun _ : ℕ => (none : Option Int)
    (run previous (cut task 2 s)).answer = some none ∧
    (run current (cut task 2 s)).answer = some (some 5) ∧
    ¬ Agrees current (run previous (cut task 2 s)).reads := by
  intro s current previous
  refine ⟨rfl,rfl,?_⟩
  intro ok
  have bad : some (5 : Int) = none := ok (0,none) (List.mem_cons_self ..)
  cases bad

end Sum

end Mettapedia.Machines.TIsa.Questions
