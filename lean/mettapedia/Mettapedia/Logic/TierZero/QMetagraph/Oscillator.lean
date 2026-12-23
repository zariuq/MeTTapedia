module

public import Mettapedia.Logic.TierZero.QMetagraph.Guarded

/-!
# A productive pair of cyclic definitions

The first stream begins with false and continues with the second. The
second begins with true and continues with the first. Both back edges are
local to the block. The observations alternate, independently of any seed.
-/

@[expose] public section
set_option autoImplicit false

namespace Mettapedia.Logic.TierZero.QMetagraph.Oscillator
open Mettapedia.OSLF.Binding (Signature Var Term)

abbrev bits : Signature where
  Srt := Unit
  Op _ := Bool
  arity _ := [([],())]

abbrev Local := [(),()]
abbrev Input := Block.Ports (S := bits) (fun _ => Bool) Local

def first : Var Local () := .zero
def second : Var Local () := .succ .zero

def pair : Block bits [] Local () where
  equations
    | _, .zero => .op false (.cons (.var second) .nil)
    | _, .succ .zero => .op true (.cons (.var first) .nil)
  result := .var first

def sample (input : Stream Input) (n : Nat) : {s : bits.Srt} → Term bits Local s → Bool
  | s, .var i => input n s i
  | _, .op b (.cons t .nil) =>
    match n with
    | 0 => b
    | k+1 => sample input k t
termination_by structural n

@[simp] theorem sample_var (x : Stream Input) (n) (i : Var Local ()) :
    sample x n (.var i) = x n () i := by
  cases n <;> rfl

def read : Block.Reader (S := bits) (fun _ => Bool) [] Local :=
  fun _ t input n => sample input n t

theorem guarded : Guarded (pair.feedback read) := by
  apply Block.guarded_of_bodies
  intro t i n x y prev
  cases i with
  | zero =>
    cases n with
    | zero => rfl
    | succ k => simp [read,pair,sample,prev k (Nat.lt_succ_self _)]
  | succ j =>
    cases j with
    | zero =>
      cases n with
      | zero => rfl
      | succ k => simp [read,pair,sample,prev k (Nat.lt_succ_self _)]
    | succ v => cases v

def alternating : Stream Input
  | n, _, .zero => n % 2 == 1
  | n, _, .succ .zero => n % 2 == 0

theorem solution : pair.feedback read alternating = alternating := by
  funext n s i
  cases i with
  | zero =>
    cases n with
    | zero => rfl
    | succ n =>
      simp [Block.feedback, pair, read, sample, alternating, second]
      omega
  | succ j =>
    cases j with
    | zero =>
      cases n with
      | zero => rfl
      | succ n =>
        simp [Block.feedback, pair, read, sample, alternating, first]
        omega
    | succ v => cases v

theorem result (seed : Stream Input) (n : Nat) :
    pair.observe read seed n = (n % 2 == 1) := by
  rw [pair.observe_solution read guarded seed alternating solution]
  simp [pair,read,first,alternating]

end Mettapedia.Logic.TierZero.QMetagraph.Oscillator
