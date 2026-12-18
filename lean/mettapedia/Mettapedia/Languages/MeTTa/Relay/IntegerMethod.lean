module

public import Mettapedia.Machines.RegisterCodeRefinement
public import Mettapedia.Machines.TIsa.PreparedWordGuards

/-!
# Integer methods with a live fallback

A scalar equation has local slots and exact integer operations. Its
register realization may decline at a word boundary. This instantiates
the generic lowering and reuse laws with the checked t-ISA arithmetic.
The observations are values at a fixed call depth, not evaluation time,
step counts, callbacks, or an arbitrary race among branches.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.MeTTa.Relay.IntegerMethod

open Mettapedia.Machines.RegisterCode Mettapedia.Machines.RegisterCode.Refinement
open Mettapedia.Machines.TIsa Mettapedia.Machines.TIsa.PreparedWordGuards

inductive Op where
  | add | sub | mul | eq | lt | le | gt | ge
  deriving DecidableEq

inductive Value where
  | num (z : ℤ)
  | flag (b : Bool)
  deriving DecidableEq

def arithmetic (x y : ℤ) : Op → Value
  | .add => .num (x + y)
  | .sub => .num (x - y)
  | .mul => .num (x * y)
  | .eq => .flag (decide (x = y))
  | .lt => .flag (decide (x < y))
  | .le => .flag (decide (x ≤ y))
  | .gt => .flag (decide (y < x))
  | .ge => .flag (decide (y ≤ x))

def word (x y : Word) : Op → Option Value
  | .add => ((checkedAdd x y).map BitVec.toInt).map Value.num
  | .sub => ((checkedSub x y).map BitVec.toInt).map Value.num
  | .mul => ((checkedMul x y).map BitVec.toInt).map Value.num
  | .eq => some (.flag (Comparison.equal.evaluate x y))
  | .lt => some (.flag (Comparison.lessSigned.evaluate x y))
  | .le => some (.flag (Comparison.lessEqualSigned.evaluate x y))
  | .gt => some (.flag (Comparison.lessSigned.evaluate y x))
  | .ge => some (.flag (Comparison.lessEqualSigned.evaluate y x))

theorem word_correct (x y : Word) (op : Op) :
    Extends (word x y op) (some (arithmetic x.toInt y.toInt op)) := by
  intro v hv
  cases op <;> simp only [word, checked_add_exact, checked_sub_exact, checked_mul_exact,
    Comparison.evaluate, BitVec.slt_eq_decide, BitVec.sle_eq_decide, arithmetic] at hv ⊢
  all_goals try split at hv <;> simp_all
  all_goals simp_all [BitVec.toInt_inj]
  by_cases e : x = y
  · subst y
    simpa using hv
  · have ne : (x == y) = false := Bool.eq_false_iff.mpr (fun bad => e (eq_of_beq bad))
    simpa [ne, e] using hv

def exactOp (o : Op) : List Value → Option Value
  | [.num x, .num y] => some (arithmetic x y o)
  | _ => none

def checkedOp (o : Op) : List Value → Option Value
  | [.num x, .num y] =>
    if Fits (2^63) x ∧ Fits (2^63) y then word (.ofInt 64 x) (.ofInt 64 y) o else none
  | _ => none

theorem scalar (o : Op) (vs : List Value) : Extends (checkedOp o vs) (exactOp o vs) := by
  intro v hv
  unfold checkedOp at hv
  split at hv
  · rename_i x y
    split at hv
    · rename_i ok
      have h := word_correct _ _ _ _ hv
      simpa only [exactOp, decode_in_range _ ok.1, decode_in_range _ ok.2] using h
    · contradiction
  · contradiction

variable {H : Type}

abbrev Body (H : Type) := Node ℤ Op Empty H
abbrev Entry (H : Type) := Entered Value ℤ Op Empty H
abbrev Lookup (H : Type) := H → List Value → Option (Entry H)

def semantics (lookup : Lookup H) : Sem Value ℤ Op Empty H where
  patReads := Empty.elim
  patSlots := Empty.elim
  lit := .num
  op := exactOp
  truth
    | .flag b => some b
    | .num _ => none
  bindLet := Empty.elim
  bindLet_frame := by intro p; exact p.elim
  bindLet_local := by intro p; exact p.elim
  enter := lookup

def portion (lookup : Lookup H) (keep : H → Bool) : Fragment (semantics lookup) where
  operation := checkedOp
  select h vs := if keep h then lookup h vs else none
  exact_op := scalar
  exact_entry h vs e chosen := by
    split at chosen
    · exact chosen
    · contradiction

def fuse (op : Op) (n : ℕ) :=
  match op with
  | .add | .sub | .mul => false
  | _ => n == 2

/-- The selected region can span many mutually recursive equations.
Calls leaving it decline to the live (unrestricted) interpreter. -/
theorem reuse_exact (old live : Lookup H) (keep : H → Bool)
    (aligned : ∀ h, keep h = true → old h = live h)
    (good : EntersScoped (semantics live))
    (junk : ℕ → H → List Value → Regs Value) (n : ℕ) (h : H) (args : List Value) :
    (match codeAnswer (engine (portion old keep)) fuse junk n h args with
     | some v => some v
     | none => nodeAnswer (semantics live) n h args) =
      nodeAnswer (semantics live) n h args := by
  have cover : ∀ k vs e, (portion old keep).select k vs = some e → keep k = true := by
    intro k vs e selected
    simp only [portion] at selected
    split at selected
    · assumption
    · contradiction
  have law := reuse (portion old keep) fuse junk live (fun k => keep k = true)
    good cover aligned n h args
  cases run : codeAnswer (engine (portion old keep)) fuse junk n h args <;>
    rw [run] at law; exact law

namespace Controls

inductive Head where
  | integrate | read | unused
  deriving DecidableEq

def body (offset other : ℤ) : Head → Body Head
  | .read => .op .add [.slot 0, .lit offset]
  | .unused => .lit other
  | .integrate => .ite (.op .le [.slot 0, .lit 0]) (.slot 1)
      (.call .integrate [.op .sub [.slot 0, .lit 1],
                         .op .add [.call .read [.slot 0], .slot 1]])

def arity : Head → ℕ
  | .integrate => 2
  | _ => 1

def library (offset other : ℤ) : Lookup Head := fun h vs =>
  if vs.length = arity h then
    some ⟨body offset other h, arity h, Finset.range (arity h), fun i => vs[i]?⟩
  else none

theorem library_scoped (offset other : ℤ) : EntersScoped (semantics (library offset other)) := by
  intro h vs e entered
  change library offset other h vs = some e at entered
  unfold library at entered
  split at entered
  · cases entered
    cases h <;> simp [arity, body, Scoped, ScopedArgs]
  · contradiction

def used (h : Head) : Bool := h != .unused
def junk (_ : ℕ) (_ : Head) (_ : List Value) : Regs Value := fun i => some (.num (i + 91))

theorem can_reuse (offset before after : ℤ) (n : ℕ) (h : Head) (vs : List Value) :
    (match codeAnswer (engine (portion (library offset before) used)) fuse junk n h vs with
     | some v => some v
     | none => nodeAnswer (semantics (library offset after)) n h vs) =
      nodeAnswer (semantics (library offset after)) n h vs := by
  refine reuse_exact _ _ _ ?_ (library_scoped _ _) junk n h vs
  intro k hk
  cases k <;> first | rfl | contradiction

theorem changed_observed :
    codeAnswer (engine (portion (library 3 0) used)) fuse junk 4
        .integrate [.num 2, .num 0] = some (.num 9) ∧
      nodeAnswer (semantics (library 7 0)) 4 .integrate [.num 2, .num 0] = some (.num 17) := by
  decide

theorem multiplication_declines :
    checkedOp .mul [.num (2^32), .num 0] = none ∧
      exactOp .mul [.num (2^32), .num 0] = some (.num 0) := by
  decide

end Controls

end Mettapedia.Languages.MeTTa.Relay.IntegerMethod
