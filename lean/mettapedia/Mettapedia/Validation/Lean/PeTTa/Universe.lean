module

public import Mathlib.Logic.Equiv.Nat
public import Mettapedia.Languages.Lean.Spec.LevelEquality
public import Mettapedia.Validation.Lean.PeTTa.IntegerCheck

/-!
# Universe syntax at the message boundary

Parameters of a message can be any integer, including the negative
parameter introduced for a recursor. A single bijection gives all of
them distinct variables of the level algebra. Positions in a particular
declaration are a later renaming.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Validation.Lean.PeTTa

open Mettapedia.Languages.MeTTa.OSLFCore (Atom)
open Mettapedia.Languages.ProcessCalculi.MORK (Subst applySubst)
open Mettapedia.Languages.MeTTa.PeTTa
open SpaceSemantics (Program)
open Serial (form Returns Applies Definition)
open _root_.Mettapedia.Languages.MeTTa.PeTTa.Effects (State)


open Lean4Lean (VLevel)

namespace Universe

def label (i : Nat) := Intern.int (Equiv.intEquivNat.symm i)

theorem label_inj {i j : Nat} : label i = label j ↔ i = j := by
  simp [label, Intern.int]

theorem label_of_int (i : Int) : label (Equiv.intEquivNat i) = Intern.int i := by
  simp [label]

def term : VLevel → Atom
  | .zero => .symbol "Zero"
  | .param i => form "Param" [label i]
  | .succ u => form "Succ" [term u]
  | .max u v => form "Max" [term u, term v]
  | .imax u v => form "IMax" [term u, term v]

theorem level (u : VLevel) : Intern.Level (term u) := by
  induction u with
  | zero => exact .zero
  | param i => exact .param _
  | succ _ h => exact .succ h
  | max _ _ h j => exact .max h j
  | imax _ _ h j => exact .imax h j

theorem range {x : Atom} (h : Intern.Level x) : ∃ u, x = term u := by
  induction h with
  | zero => exact ⟨.zero, rfl⟩
  | param i => exact ⟨.param (Equiv.intEquivNat i), by rw [term, label_of_int]⟩
  | succ _ h =>
    obtain ⟨u, rfl⟩ := h
    exact ⟨.succ u, rfl⟩
  | max _ _ h j =>
    obtain ⟨u,rfl⟩ := h
    obtain ⟨v,rfl⟩ := j
    exact ⟨.max u v, rfl⟩
  | imax _ _ h j =>
    obtain ⟨u,rfl⟩ := h
    obtain ⟨v,rfl⟩ := j
    exact ⟨.imax u v, rfl⟩

theorem term_injective : Function.Injective term := by
  intro u
  induction u <;> intro v eq <;> cases v <;> simp [term, form, label_inj] at eq ⊢
  all_goals grind

theorem term_number {m : Intern.Table} (ok : Intern.Valid m) {u v : VLevel} {x y : Atom}
    (l : Intern.Encodes m (term u) x) (r : Intern.Encodes m (term v) y) : x = y ↔ u = v :=
  (Intern.Sorted.codes Intern.Level.sorted ok (level u) (level v) l r).trans
    term_injective.eq_iff

def uses (u : VLevel) := decide (0 < u.bound)

theorem uses_iff (u : VLevel) : uses u = false ↔ VLevel.WF 0 u := by
  simp only [uses, decide_eq_false_iff_not, not_lt, Nat.le_zero]
  induction u <;> simp_all [VLevel.WF, VLevel.bound]

theorem uses_max (u v : VLevel) : uses (.max u v) = (uses u || uses v) := by
  simp [uses, VLevel.bound]

theorem uses_imax (u v : VLevel) : uses (.imax u v) = (uses u || uses v) :=
  uses_max u v

end Universe

end Mettapedia.Validation.Lean.PeTTa
