module

public import Mettapedia.Languages.Lean.Spec.InductDecl

/-!
# Field occurrence checks at the two admission modes

Syntactic uniformity applies before a definition or an annotation can
discard an argument. For a marked family, a negative occurrence in the
domain of a product is compatible with either a recursive or an ordinary
field. The codomain and its indices still determine whether the method
gets an induction hypothesis.

A witness for an ordinary field must expose a family-free terminal.
A stuck application that still contains the family supplies no such
witness.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.Lean.Spec

open Lean4Lean Expr

namespace Nested

/-- At the parameter prefix check the whole application, without treating
its partially applied subterms as additional occurrences. An overapplication
is visited again one argument down, so every index is inspected. -/
def prefixCheck (src : InductDecl) (k : Nat) (e : Expr) : Option Bool :=
  let (f, xs) := e.unApp
  match f with
  | .const n us =>
    if src.typeNames.any (nameEqB · n) && decide (xs.length ≤ src.nparams) then
      some (decide (src.nparams ≤ k ∧ us = VLevel.params src.uvars ∧
        xs = bvarsFrom (k - src.nparams) src.nparams))
    else none
  | _ => none

/-- Syntactic uniformity, checked before reducing or erasing any argument. -/
def uniform (src : InductDecl) : Nat → Expr → Bool
  | k, .const n us => (prefixCheck src k (.const n us)).getD true
  | k, .app f a =>
    (prefixCheck src k (.app f a)).getD (uniform src k f && uniform src k a)
  | k, .lam A b | k, .forallE A b => uniform src k A && uniform src (k+1) b
  | k, .letE A v b => uniform src k A && uniform src k v && uniform src (k+1) b
  | k, .proj _ _ s => uniform src k s
  | _, _ => true

end Nested

namespace Block

/-- Drop just the displayed products. Exposure of a hidden product
requires a separate typed comparison. -/
def terminal : Expr → Expr
  | .forallE _ b => terminal b
  | e => e

theorem terminal_telescope (xs : List Expr) (e : Expr) :
    terminal (forallTel xs e) = terminal e := by
  induction xs with
  | nil => rfl
  | cons _ xs ih => exact ih

/-- In ordinary mode the entire representative must be family-free.
For a marked declaration every occurrence must respect the common
parameters, including occurrences in the written and stripped types. -/
def conflict (marked : Bool) (d : InductDecl) (depth : Nat) (dom type a : Expr) : Bool :=
  if marked then
    (terminal a).mentions d.typeNames || !Nested.uniform d depth dom ||
      !Nested.uniform d depth type || !Nested.uniform d depth a
  else a.mentions d.typeNames

theorem conflict_marked {d : InductDecl} {depth : Nat} {dom type a : Expr} :
    conflict true d depth dom type a = false ↔
      (terminal a).mentions d.typeNames = false ∧ Nested.uniform d depth dom = true ∧
        Nested.uniform d depth type = true ∧ Nested.uniform d depth a = true := by
  simp [conflict,and_assoc]

/-- The extra argument domains of a recursive field may contain
negative occurrences only in marked declarations. The field itself
must still have the indicated telescope ending in a family application. -/
def Inputs (marked : Bool) (d : InductDecl) (depth : Nat) (f : Field)
    (xs : List Expr) (j : Nat) (indices : List Expr) : Prop :=
  if marked then
    Nested.uniform d depth f.dom = true ∧ Nested.uniform d depth f.type = true ∧
      Nested.uniform d depth
        (forallTel xs (d.typeApp j (depth - d.nparams + xs.length) indices)) = true
  else ∀ x ∈ xs, x.mentions d.typeNames = false

instance {marked d depth f xs j indices} : Decidable (Inputs marked d depth f xs j indices) := by
  cases marked <;> simp only [Inputs, Bool.false_eq_true, ↓reduceIte] <;> infer_instance

/-- No branch can introduce the family into the return indices.
The raw public constructor is inspected in full for marked blocks.
The parameters stored on restored container rows are not declarations. -/
def ResultIndices (marked : Bool) (d : InductDecl) (i : Nat) (c : Constructor) : Prop :=
  if marked then
    (∀ e ∈ c.ret, e.mentions d.typeNames = false) ∧
      (d.containerOf i = none →
        (∀ e ∈ c.params, e.mentions d.typeNames = false) ∧
        Nested.uniform d 0 (d.ctorType i c) = true)
  else ∀ e ∈ c.ret, e.mentions d.typeNames = false

instance {marked d i c} : Decidable (ResultIndices marked d i c) := by
  cases marked <;> simp only [ResultIndices, Bool.false_eq_true, ↓reduceIte] <;> infer_instance

theorem ResultIndices.clear {marked d i c} (ok : ResultIndices marked d i c) :
    ∀ e ∈ c.ret, e.mentions d.typeNames = false := by
  cases marked
  · exact ok
  · exact ok.1

/-- The historical reflexivity bit consults written product domains,
independently of the induction hypotheses computed after reduction. -/
def writtenFunction (names : List Name) (e : Expr) : Bool :=
  match e with
  | .forallE .. => e.mentions names
  | _ => false

theorem writtenFunction_strip (names : List Name) (e : Expr) :
    writtenFunction names (Spec.ofV e.eraseV) = writtenFunction names e := by
  cases e <;> try rfl
  change (Spec.ofV (Expr.forallE _ _).eraseV).mentions names = _
  rw [mentions_ofV, Expr.mentions_eraseV]
  rfl

def writtenReflexive (d : InductDecl) : Bool :=
  d.ctors.any fun p =>
    p.2.params.any (writtenFunction d.typeNames) ||
      p.2.fields.any (fun f => writtenFunction d.typeNames f.dom)

end Block

end Mettapedia.Languages.Lean.Spec
