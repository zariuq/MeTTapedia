module

public import Mettapedia.GSLT.Compilation.Correctness.DerivedMovementWire
public import Mettapedia.GSLT.Compilation.Correctness.DerivedMovementFile

/-!
# Three identical receiving rows and two different clients

The client can ask to use reflexivity before or after grouping the
use of Join. The receiving proofs have the same endpoints, depth,
cost, fact citations and ordered equality leaves. The bracketing
alone decides which request was met.
-/

@[expose] public section
set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.AuthoredStages.Derived.Movement

open Mettapedia.OSLF.MeTTaIL Syntax ReferenceStep
open Structural (Event)
open Ordered.Native.Copying.Converting (Proof)

variable {A B C : Stage} {f g : Pattern → Pattern}

namespace Join
open Ordered.ConvertedJobs (pending resume middleProof longer)
open Columns (confirm)
open EngineCoded.Schematic.Uniform.Conversion (rules)

def left := Proof.trans resume longer .refl
def right := Proof.trans pending .refl (Proof.trans resume middleProof .refl)

theorem left_ok : checked left :=
  (Proof.trans_iff _ _ pending resume resume longer .refl).mpr
    ⟨indirect,by simp [Proof.refl,Proof.verify,rules,Proof.verifyList]⟩

theorem right_ok : checked right := by
  apply (Proof.trans_iff _ _ pending pending resume .refl _).mpr
  exact ⟨by simp [Proof.refl,Proof.verify,rules,Proof.verifyList],(Proof.trans_iff ..).mpr
    ⟨direct,by simp [Proof.refl,Proof.verify,rules,Proof.verifyList]⟩⟩

def first := Columns.issue (response left left_ok)
def second := Columns.issue (response right right_ok)

theorem appearance :
    first.commands = second.commands ∧ first.commands.length = 3 ∧
    left.depth = right.depth ∧ Check.nodes left = Check.nodes right :=
  ⟨rfl,rfl,rfl,rfl⟩

theorem groups :
    first.groups = [.equality (.cut (.cut .leaf .leaf) .leaf)] ∧
    second.groups = [.equality (.cut .leaf (.cut .leaf .leaf))] := ⟨rfl,rfl⟩

theorem unequal : response left left_ok ≠ response right right_ok := by
  intro eq
  have h : first.groups = second.groups := congrArg (fun p => (Columns.issue p).groups) eq
  rw [groups.1,groups.2] at h
  contradiction

theorem at_key (p q : Proof) (ok : checked p) (ok' : checked q) :
    confirm program request [.explain p] (Columns.issue (response q ok')) ↔ p = q := by
  rw [Columns.replays,respond _ ok,Option.some.injEq,command_eq]

theorem distinguish_groups :
    confirm program request [.explain left] first ∧
    confirm program request [.explain right] second ∧
    ¬confirm program request [.explain left] second ∧
    ¬confirm program request [.explain right] first := by
  have no := mt (command_eq left_ok right_ok).mpr unequal
  exact ⟨(at_key _ _ left_ok left_ok).mpr rfl,(at_key _ _ right_ok right_ok).mpr rfl,
    mt (at_key _ _ left_ok right_ok).mp no,mt (at_key _ _ right_ok left_ok).mp (Ne.symm no)⟩

theorem actual (n : ℕ) :
    confirm program request [.explain (loop n)] (Columns.issue (history n)) :=
  (Columns.replays ..).mpr (read n)

theorem wrong_loop (i j : ℕ) (ne : i ≠ j) :
    ¬confirm program request [.explain (loop i)] (Columns.issue (history j)) := by
  rw [Columns.replays,read,Option.some.injEq]
  exact distinguish.ne ne

end Join

namespace File

open Columns (confirm)

def missing := Columns.issue (Path.stay (A := Frames.Editorial.later) done)
theorem received : confirm program request [key] missing :=
  (Columns.replays ..).mpr answer

theorem failed (k : Frames.Origin.Request) : ¬confirm program request [.inl k] missing := by
  rw [confirm,no_fallback]
  exact Bool.false_ne_true

theorem necessary : ¬confirm program request [] missing := by
  intro yes
  have eq := Columns.key_slots _ _ _ yes
  contradiction

end File

end Mettapedia.GSLT.Compilation.Correctness.AuthoredStages.Derived.Movement
