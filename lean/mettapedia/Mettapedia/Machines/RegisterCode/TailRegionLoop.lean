module

public import Mettapedia.Machines.RegisterCode.LocalDestinations
public import Mathlib.Algebra.Order.Group.Nat

/-!
# One retained frame for a deterministic region

Both ordinary lowering and delivery directly into a binding are
admissible. The run is sliced at equation boundaries. A nonterminal packet contains
only the next request, its actuals and the one reusable register file.
A refusal is distinguished from a suspended packet. Neither permits
announcing that a search produced no answers.

`answers` relates this machine to the independent source node evaluator.
`bounded` prices the executed instructions including one entry per turn.
A static span pays for either arm of a conditional, never both.
The bound counts register instructions, excluding the internal cost of
primitive operations, matching and selecting an equation.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Machines.RegisterCode.TailRegion

variable {V L O P H : Type}

inductive State (V H : Type) where
  | request (head : H) (actuals : List V) (frame : Regs V)
  | finish (value : Option V)

def leave : Option (Exit V H) → State V H
  | some (.transfer h vs frame) => .request h vs frame
  | some (.ordinary (.ret v)) => .finish (some v)
  | some (.ordinary (.next _)) | none => .finish none

variable (S : Sem V L O P H) (plan : Layout S)

def Admitted : Prop := ∀ h vs e, S.enter h vs = some e → ready (plan.emit e) = true

/-- Only head parameters overwrite old storage on entry. -/
def enter (h : H) (vs : List V) (frame : Regs V) : Run V H :=
  match S.enter h vs with
  | none => (none,0)
  | some e => walk S (plan.emit e) (e.fill frame)

def machine : MachineCore (H × List V) where
  State := State V H
  load q := .request q.1 q.2 (fun _ => none)
  step
    | .request h vs frame => some (leave (enter S plan h vs frame).1)
    | .finish _ => none

def slice (fuel : Nat) (s : State V H) : State V H × Nat :=
  (machine S plan).runSlice fuel s

theorem resume (n m : Nat) (s : State V H) :
    slice S plan (n+m) s =
      let a := slice S plan n s
      let b := slice S plan m a.1
      (b.1, a.2 + b.2) :=
  MachineCore.runSlice_add (machine S plan) n m s

theorem stopped (fuel : Nat) (v : Option V) :
    slice S plan fuel (.finish v) = (.finish v,0) :=
  MachineCore.runSlice_of_final (machine S plan) _ rfl _

theorem start (n : Nat) (h : H) (vs : List V) (frame : Regs V) :
    slice S plan (n+1) (.request h vs frame) =
      let t := slice S plan n (leave (enter S plan h vs frame).1)
      (t.1,t.2+1) := by
  rfl

/-- This projection deliberately forgets the distinction between refusal
and insufficient depth. Keep the packet itself to resume after a pause. -/
def value : State V H → Option V
  | .finish v => v
  | .request .. => none

theorem one (scopeOK : EntersScoped S) (ok : Admitted S plan)
    (n : Nat) (h : H) (vs : List V) (frame : Regs V) :
    answer (resolve (nodeAnswer S n) (enter S plan h vs frame).1) =
      nodeAnswer S (n+1) h vs := by
  rw [nodeAnswer,enter]
  cases found : S.enter h vs with
  | none => rfl
  | some e =>
    have hb := (scopeOK h vs e found).1
    change answer (resolve _ (walk S (plan.emit e) (e.fill frame)).1) = _
    rw [walk_eq S _ _ (ok h vs e found)]
    exact ((plan.built h vs e found).correct (nodeAnswer S n) hb
      (fun i hi => by simp [Entered.fill,hi])).answer_eq

/-- A proof for every fuel and every contents of all leftover locals,
including values written by discarded alternatives. -/
theorem answers (scopeOK : EntersScoped S) (ok : Admitted S plan)
    (n : Nat) (h : H) (vs : List V) (frame : Regs V) :
    value (slice S plan n (.request h vs frame)).1 = nodeAnswer S n h vs := by
  induction n generalizing h vs frame with
  | zero => rfl
  | succ n ih =>
    rw [start,← one S plan scopeOK ok n h vs frame]
    generalize (enter S plan h vs frame).1 = out
    change value (slice S plan n (leave out)).1 = _
    cases out with
    | none => rw [leave,stopped]; rfl
    | some e =>
      cases e with
      | ordinary o => cases o <;> rw [leave,stopped] <;> rfl
      | transfer head args r =>
        rw [leave,ih,resolve]
        cases nodeAnswer S n head args <;> rfl

def price : State V H → Nat
  | .request h vs frame => (enter S plan h vs frame).2 + 1
  | .finish _ => 0

def Within (width : Nat) : Prop :=
  ∀ h vs e, S.enter h vs = some e → span (plan.emit e) ≤ width

theorem price_le {width : Nat} (fits : Within S plan width)
    (s : State V H) : price S plan s ≤ width + 1 := by
  cases s with
  | finish => exact Nat.zero_le _
  | request h vs frame =>
    rw [price,enter]
    cases found : S.enter h vs with
    | none => exact Nat.succ_le_succ (Nat.zero_le _)
    | some e =>
      exact Nat.succ_le_succ ((walk_le S _ (e.fill frame)).trans (fits h vs e found))

theorem bounded {width : Nat} (fits : Within S plan width) (n : Nat) (s : State V H) :
    (machine S plan).sliceCost (price S plan) n s ≤ (slice S plan n s).2 * (width + 1) :=
  MachineCore.sliceCost_le_used (machine S plan) (price S plan) (width+1)
    (price_le S plan fits) n s

open Refinement in
/-- A word-sized or shape-restricted implementation may decline an
entry or primitive. The original boundary values suffice for fallback. -/
theorem fallback (F : Fragment S) (scopeOK : EntersScoped S)
    (plan : Layout (engine F)) (ok : Admitted (engine F) plan) (n : Nat) (h : H) (vs : List V) (frame : Regs V) :
    (match value (slice (engine F) plan n (.request h vs frame)).1 with
      | some v => some v
      | none => nodeAnswer S n h vs) = nodeAnswer S n h vs := by
  rw [answers _ _ (entered F scopeOK) ok]
  split
  · rename_i v produced
    exact (calls_refine F n h vs v produced).symm
  · rfl

end Mettapedia.Machines.RegisterCode.TailRegion
