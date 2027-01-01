module

public import Mettapedia.Languages.Lean.ParserThresholds

/-!
# Separating parser table observations

A minimal category has a trailing rule, a second copy of it, a rule
with a bad body at a higher precedence, and a bad header. Two further
registrations distinguish a category change from a new precedence.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.Lean.ParserRegistrationCompiler.Controls

open ParserDescription ParserDescriptorLowering
open Mettapedia.Machines.ThresholdTable

def term : Name := .str .anonymous "term"
def binder : Name := .str .anonymous "binder"
def op : Name := .str .anonymous "op"

def grammar : Bindings where
  categoryRef cat n := (if cat = term then "t" else "b") ++ toString n
  primitiveRef := fun n => if n = binder then some "variable" else none
  whitespace := "ws"

def application : Registration :=
  ⟨term, op, 1000, .trailingNode op 1023 1024 (.constant binder)⟩

def badBody : Registration := ⟨term, op, 1000, .node op 1030 (.parser op)⟩
def badHeader : Registration := ⟨term, op, 1000, .symbol "kw"⟩

def rules := [application, badBody, application, badHeader]

/-- Two occurrences of the same operator contribute two rows. -/
theorem multiplicity : ((compileTable grammar rules).table ⟨term, 1023⟩).length = 4 := by
  decide

/-- The same token stream crosses a grammar cut if an operand of 1024
is replaced by zero. The error in the body is retained at either query. -/
theorem crossed :
    (compileTable grammar rules).table ⟨term, 0⟩ ≠
      (compileTable grammar rules).table ⟨term, 1024⟩ := by
  rw [Ne, default_agrees]
  intro agree
  exact absurd (agree 1023 (by decide)) (by decide)

theorem errors_retained :
    (compileTable grammar rules).table ⟨term, 1024⟩ =
      [.error (.descriptorHeader op), .error (.descriptorBody op (.parser op))] ∧
    (compileTable grammar rules).table ⟨term, 1031⟩ = [.error (.descriptorHeader op)] := by
  constructor <;> rfl

theorem same_interval :
    (compileTable grammar rules).table ⟨term, 1024⟩ =
      (compileTable grammar rules).table ⟨term, 1030⟩ :=
  (same_candidates _ _ _ _ _).mpr (by
    change ∀ k ∈ [1030, 1023], (1024 ≤ k ↔ 1030 ≤ k)
    simp)

/-- The three distinct lists require at least three codes. -/
theorem two_insufficient (encode : Nat → Bool) (read : Bool → List Candidate) :
    ¬ ∀ p, read (encode p) = (compileTable grammar rules).table ⟨term, p⟩ := by
  intro valid
  have bound := necessary grammar term rules encode read valid
  change 2 + 1 ≤ Fintype.card Bool at bound
  simp at bound

def extra (cat : Name) : Registration :=
  ⟨cat, op, 1000, .node op 1026 (.constant binder)⟩

theorem extension :
    key (candidates grammar term (extra binder :: rules)) 1024 =
      key (candidates grammar term (extra binder :: rules)) 1030 ∧
    key (candidates grammar term (extra term :: rules)) 1024 ≠
      key (candidates grammar term (extra term :: rules)) 1030 := by
  decide

end Mettapedia.Languages.Lean.ParserRegistrationCompiler.Controls
