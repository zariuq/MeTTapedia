module

public import Mettapedia.Languages.Lean.ParserRegistrationCompiler
public import Mettapedia.Machines.ThresholdTable

/-!
# The exact precedence partition of a category

A pending category call can share candidate rows with a request at
another precedence precisely when no active rule separates the two.
This holds for the ordered table, including unresolved descriptors
and repeated registrations. Executable parsers can observe the numeric
precedence itself, so they still receive the original argument.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.Lean.ParserRegistrationCompiler

open ParserDescription ParserDescriptorLowering
open Mettapedia.Machines.ThresholdTable

abbrev Candidate := Except Refusal Row

/-- Classify a registration once, before the call supplies a precedence.
A bad header is visible at every precedence of the same category.
A bad body is visible only while its header is eligible. -/
def candidate (bindings : Bindings) (cat : Name) (reg : Registration) :
    Option (Entry Candidate) := do
  guard (reg.category = cat)
  let some info := header reg.descriptor |
    return ⟨none, .error (.descriptorHeader reg.declaration)⟩
  let some body := lower bindings info.body |
    return ⟨some info.precedence, .error (.descriptorBody reg.declaration info.body)⟩
  let rhs := match info.leftPrecedence with
    | none => body
    | some left => .seq (.ref (bindings.categoryRef cat left)) body
  return ⟨some info.precedence, .ok ⟨reg.declaration, info.kind, reg.priority,
    info.precedence, info.leftPrecedence, rhs⟩⟩

def candidates (bindings : Bindings) (cat : Name) (regs : List Registration) :
    List (Entry Candidate) :=
  regs.reverse.filterMap (candidate bindings cat)

variable (bindings : Bindings) (cat : Name) (regs : List Registration)

private theorem one (reg : Registration) (p : Nat) :
    select (candidate bindings cat reg).toList p = compileRows bindings reg ⟨cat, p⟩ := by
  by_cases same : reg.category = cat
  · subst cat
    cases h : header reg.descriptor with
    | none => simp [candidate, h, select, eligible, compileRows]
    | some head =>
      by_cases hit : p ≤ head.precedence
      · cases l : head.leftPrecedence <;> cases b : lower bindings head.body <;>
          simp [candidate, h, b, l, select, eligible, compileRows, hit, Nat.not_lt_of_le hit]
      · cases b : lower bindings head.body <;>
          simp [candidate, h, b, select, eligible, compileRows, hit, Nat.lt_of_not_ge hit]
  · simp [candidate, same, select, compileRows, Ne.symm same]

theorem selected (p : Nat) :
    select (candidates bindings cat regs) p = (compileTable bindings regs).table ⟨cat, p⟩ := by
  unfold candidates compileTable
  generalize regs.reverse = xs
  change select (xs.filterMap _) p = xs.flatMap _
  induction xs with
  | nil => rfl
  | cons r rs ih =>
    rw [List.flatMap_cons, ← ih, ← one]
    cases h : candidate bindings cat r with
    | none => simp [h, select]
    | some row => cases a : eligible p row.limit <;> simp [h, select, a]

theorem same_candidates (p q : Nat) :
    (compileTable bindings regs).table ⟨cat, p⟩ = (compileTable bindings regs).table ⟨cat, q⟩ ↔
      ∀ k ∈ limits (candidates bindings cat regs), (p ≤ k ↔ q ≤ k) := by
  rw [← selected, ← selected, same_iff]

/-- A parser table with d finite cutoffs admits a code with d+1 values. -/
theorem lookup (p : Nat) :
    decode (candidates bindings cat regs) (key (candidates bindings cat regs) p) =
      (compileTable bindings regs).table ⟨cat, p⟩ := by
  rw [recover, selected]

theorem necessary {β : Type} [Fintype β] (encode : Nat → β) (read : β → List Candidate)
    (correct : ∀ p, read (encode p) = (compileTable bindings regs).table ⟨cat, p⟩) :
    (limits (candidates bindings cat regs)).length + 1 ≤ Fintype.card β :=
  least _ encode read fun p => (correct p).trans (selected bindings cat regs p).symm

/-- A missing number is observationally harmless for dispatch at this one
category exactly when all its possible completions give the same cut. -/
theorem default_agrees (p : Nat) :
    (compileTable bindings regs).table ⟨cat, 0⟩ = (compileTable bindings regs).table ⟨cat, p⟩ ↔
      ∀ k ∈ limits (candidates bindings cat regs), p ≤ k := by
  simp [same_candidates]

end Mettapedia.Languages.Lean.ParserRegistrationCompiler
