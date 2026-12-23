module

public import Mettapedia.GSLT.Compilation.Correctness.DerivedMovementUniform
public import Mettapedia.GSLT.Compilation.Correctness.DerivedMovementSignals

/-!
# Later agreement of finite records on a running machine

A revision removes one leading use of reflexivity from every
conversion proof. It never removes an explicit conversion command,
and it never deletes a firing. In the installed retry process a
proof with n such uses needs exactly n rounds to agree with the
short proof. Both proofs are at level zero.
-/

@[expose] public section
set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.AuthoredStages.Derived.Movement

open Mettapedia.OSLF.MeTTaIL Syntax ReferenceStep
open Structural (Event)
open Ordered.Native.Copying.Converting (Proof)

variable {A B C : Stage} {f g : Pattern → Pattern}

namespace Audit

open Retry (retry)
open EngineCoded.Schematic.Uniform.Conversion (rules)
open Signal (machine retrying)

def peel (x : Pattern) : Proof → Proof
  | .infer (.trans z) [.infer .refl [],p] =>
    if z = x then p else .trans z .refl p
  | q => q

theorem correct (x y : Pattern) (p : Proof)
    (ok : p.verify A.provider A.definition (.conv x y)) :
    (peel x p).verify A.provider A.definition (.conv x y) := by
  unfold peel
  split
  · rename_i z q
    split
    · subst z
      exact ((Proof.trans_iff _ _ x x y .refl q).mp ok).2
    exact ok
  exact ok

def revise : Command → Command
  | .fire e => .fire e
  | .convert x y p => .convert x y (peel x p)

def reduction : Revision machine where
  edit := revise
  first c := by cases c <;> rfl
  last c := by cases c <;> rfl
  event c := by cases c <;> rfl
  valid c h := by
    cases c with
    | fire => exact h
    | convert x y p => exact correct (A := machine.stage) x y p h

def proof : ℕ → Proof
  | 0 => .refl
  | n+1 => .trans retry .refl (proof n)

def record (n : ℕ) := Command.convert retry retry (proof n)

theorem legal (n : ℕ) :
    (proof n).verify machine.stage.provider machine.stage.definition (.conv retry retry) := by
  have yes : Proof.refl.verify machine.stage.provider machine.stage.definition (.conv retry retry) := by
    simp [Proof.refl,Proof.verify,rules,Proof.verifyList]
  induction n with
  | zero => exact yes
  | succ n ih => exact (Proof.trans_iff ..).mpr ⟨yes,ih⟩

theorem size (n : ℕ) : Check.nodes (proof n) = 2*n+1 ∧ (proof n).depth = 0 := by
  induction n with
  | zero => exact ⟨rfl,rfl⟩
  | succ n ih =>
    simp only [proof,Proof.trans,Proof.refl,Check.nodes,Check.nodesList,Proof.depth,Proof.depthList,
      EngineCoded.Schematic.Uniform.Conversion.Label.cost,ih.1,ih.2]
    omega

theorem exact_steps : Function.Injective record := by
  intro i j eq
  have same := (Command.convert.inj eq).2.2
  have count := congrArg Check.nodes same
  rw [(size i).1,(size j).1] at count
  omega

theorem decreases (i : ℕ) : reduction.edit (record i) = record (i-1) := by
  cases i with
  | zero => rfl
  | succ n =>
    apply congrArg (Command.convert retry retry)
    change peel retry (Proof.trans retry .refl (proof n)) = proof n
    simp [peel,Proof.trans,Proof.refl]

theorem remaining (n i : ℕ) : reduction.edit^[n] (record i) = record (i-n) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply',ih,decreases,Nat.sub_sub]

theorem sharp (n i : ℕ) :
    reduction.edit^[n] (record i) = reduction.edit^[n] (record 0) ↔ i ≤ n := by
  rw [remaining,remaining,exact_steps.eq_iff,Nat.zero_sub,Nat.sub_eq_zero_iff_le]

end Audit

end Mettapedia.GSLT.Compilation.Correctness.AuthoredStages.Derived.Movement
