module

public import Mettapedia.Languages.Lean.Spec.Versions.RevisionCheck

/-!
# Constructor equality at the actual indices

A K-enabled recursor may replace a neutral proof with its nullary
constructor before a computation. The replacement needs both the
computation permission and K. The proof and the constructor must check
at one and the same proposition, including its indices. Proof
irrelevance then gives the equality. The recursor equation, if used,
is a separately registered rule.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.Lean.Spec.Revision.KRule

open Theory Check
open Lean4Lean
open _root_.Lean (Name DefinitionSafety)

def offer (t : Theory) (n : Name) (levels : List VLevel) (args : List Expr) : Option Expr := do
  if t.revision != .v438 || !t.allow Features.large n || !t.allow Features.k n then none else
    let some (.inductInfo _ _ _ np ni _ _ [c] ..) := t.visible.lookup n | none
    let some (.ctorInfo _ _ _ parent 0 params 0 _) := t.visible.lookup c | none
    if nameEqB n parent && np == params && args.length == np + ni then
      some ((Expr.const c levels).appN (args.take np))
    else none

def replace (t : Theory) (laws : List Equation) (fuel U : Nat) (s : DefinitionSafety)
    (Γ : List LocalDecl) (n : Name) (levels : List VLevel) (args : List Expr)
    (major : Expr) : Option Expr := do
  let value ← offer t n levels args
  let target := (Expr.const n levels).appN args
  let typed := check false t.guard t.visible laws [] U s fuel Γ
  if typed target target (.sort .zero) && typed major major target && typed value value target
    then some value else none

variable {t : Theory} {n : Name} {ls : List VLevel} {xs : List Expr} {major value : Expr}
    {laws : List Equation} {U fuel : Nat} {s : DefinitionSafety} {Γ : List LocalDecl}

theorem grants (yes : offer t n ls xs = some value) :
    t.revision = .v438 ∧ t.allow Features.large n ∧ t.allow Features.k n := by
  unfold offer at yes
  split at yes
  · contradiction
  · rename_i h
    simpa [or_assoc] using h

theorem sound (prior : ∀ df ∈ laws, t.equations df)
    (yes : replace t laws fuel U s Γ n ls xs major = some value) :
    t.allow Features.large n ∧ t.allow Features.k n ∧
    Derives t U s Γ major value ((Expr.const n ls).appN xs) := by
  simp only [replace,Option.bind_eq_bind,Option.bind_eq_some_iff] at yes
  obtain ⟨ctor,proposed,checked⟩ := yes
  split at checked
  · rename_i ok
    cases checked
    simp only [Bool.and_eq_true] at ok
    have allowed := grants proposed
    exact ⟨allowed.2.1,allowed.2.2,.proofIrrel (Core.typed prior ok.1.1)
      (Core.typed prior ok.1.2) (Core.typed prior ok.2)⟩
  · contradiction

end Mettapedia.Languages.Lean.Spec.Revision.KRule
