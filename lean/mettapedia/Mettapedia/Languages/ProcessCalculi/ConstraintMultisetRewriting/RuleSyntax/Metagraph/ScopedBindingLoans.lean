module

public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.PersistentParts

/-!
# A binding may carry a part without copying its enclosing value

The loan is scoped to an owner and generation. Reading a borrowed child uses
the record's coordinate, while the independent interpretation asks the
unfolded value for its child. A terminal word may mix owned and borrowed
answers; its observation uses their values, never representation tags.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.ScopedBindingLoans

open Mettapedia.Algorithms.Compression.FramedTree (Tree)
open Mettapedia.Algorithms.Compression.CompactDag

structure Scope where
  owner : Nat
  generation : Nat
  deriving DecidableEq

inductive Binding where
  | owned (value : Tree)
  | loan (scope : Scope) (address : Nat)

def observe (live : Scope) (values : List Tree) : Binding → Option Tree
  | .owned value => some value
  | .loan scope address => if scope = live then values[address]? else none

def project (live : Scope) (heap : Heap) (port : Nat) : Binding → Option Binding
  | .owned value => (part? value [port]).map .owned
  | .loan scope address =>
    if scope = live then
      match heap[address]? with
      | some (.node _ children) => children[port]?.map (.loan scope)
      | _ => none
    else none

theorem project_exact {heap : Heap} {values : List Tree} (layout : Layout heap values)
    (live : Scope) (binding : Binding) (port : Nat) :
    (project live heap port binding).bind (observe live values) =
      (observe live values binding).bind (fun value => part? value [port]) := by
  cases binding with
  | owned value =>
    cases h : part? value [port] <;> simp [project, observe, h]
  | loan scope address =>
    by_cases valid : scope = live
    · subst scope
      cases get : heap[address]? with
      | none =>
        have missing : values[address]? = none := List.getElem?_eq_none_iff.mpr (by
          rw [← layout.length_eq]
          exact List.getElem?_eq_none_iff.mp get)
        simp [project, observe, get, missing]
      | some record =>
        obtain ⟨value, read, resolves⟩ := layout.record get
        cases record with
        | leaf bytes =>
          simp [resolve] at resolves
          subst value
          simp [project, observe, get, read, part?]
        | node tag children =>
          cases entries : gather values children with
          | none => simp [resolve, entries] at resolves
          | some kids =>
            simp [resolve, entries] at resolves
            subst value
            have samePort := gather_port entries port
            cases child : children[port]? with
            | none => simp [project, observe, get, read, part?, samePort, child, Option.bind]
            | some address =>
              cases content : values[address]? <;>
                simp [project, observe, get, read, part?, samePort, child, content, Option.bind]
    · simp [project, observe, valid]

def follow (live : Scope) (heap : Heap) : Path → Binding → Option Binding
  | [], binding => some binding
  | port :: rest, binding => (project live heap port binding).bind (follow live heap rest)

/-- Every consecutive native coordinate selection makes the same
observation as selecting from an already materialized binding. This
includes empty constructors and nonexistent ports. -/
theorem follow_exact {heap : Heap} {values : List Tree} (layout : Layout heap values)
    (live : Scope) (path : Path) (binding : Binding) :
    (follow live heap path binding).bind (observe live values) =
      (observe live values binding).bind (fun value => part? value path) := by
  induction path generalizing binding with
  | nil => cases h : observe live values binding <;> simp [follow, part?, h]
  | cons port rest ih =>
    rw [follow, Option.bind_assoc]
    simp only [ih]
    rw [← Option.bind_assoc, project_exact layout]
    rw [Option.bind_assoc]
    cases h : observe live values binding with
    | none => rfl
    | some value =>
      cases value with
      | leaf => simp [part?, Option.bind]
      | node tag children =>
        cases child : children[port]? <;> simp [part?, child, Option.bind]

def collect (live : Scope) (values : List Tree) : List Binding → Option (List Tree)
  | [] => some []
  | first :: rest =>
    (observe live values first).bind fun v =>
      (collect live values rest).map (fun vs => v :: vs)

theorem collect_owned (live : Scope) (values word : List Tree) :
    collect live values (word.map .owned) = some word := by
  induction word with
  | nil => rfl
  | cons hd tl ih => simp [collect, observe, ih]

/-- Normalizing at a table handoff changes neither order nor multiplicity.
The premise is that all of the actual loans still resolve. -/
theorem collect_owned_exact (live : Scope) (values : List Tree)
    (returns : List Binding) (word : List Tree) (valid : collect live values returns = some word) :
    collect live values (word.map .owned) = collect live values returns := by
  exact (collect_owned live values word).trans valid.symm

def detach (live : Scope) (values : List Tree) (returns : List Binding) :
    Option (List Binding) :=
  (collect live values returns).map (List.map .owned)

/-- Detach before publishing a result outside the loan's scope. Later
observations may use a different owner or generation without consulting
the old source. Refusal remains a refusal for the complete word. -/
theorem detached_word_survives (live later : Scope) (oldValues newValues : List Tree)
    (returns : List Binding) :
    (detach live oldValues returns).bind (collect later newValues) =
      collect live oldValues returns := by
  cases h : collect live oldValues returns <;> simp [detach, h, collect_owned]

/-- Equal values reached by different representations are two
occurrences even when used as a single answer class. -/
theorem mixed_returns_keep_both :
    let scope : Scope := ⟨1, 0⟩
    let value : Tree := .leaf [true]
    collect scope [value] [.loan scope 0, .owned value, .loan scope 0] =
      some [value, value, value] := by rfl

/-- Reusing the same physical address after collection does not
authorize the old binding, even though a new loan can see the new part. -/
theorem recycled_scope_refuses_old_loan :
    let old : Scope := ⟨1, 0⟩
    let live : Scope := ⟨1, 1⟩
    let value : Tree := .leaf [false]
    observe live [value] (.loan old 0) = none ∧
      observe live [value] (.loan live 0) = some value := by
  constructor <;> rfl

theorem a_stale_suffix_does_not_publish_an_owned_prefix :
    let old : Scope := ⟨1, 0⟩
    let live : Scope := ⟨1, 1⟩
    detach live [.leaf [false]] [.owned (.leaf [true]), .loan old 0] = none := by rfl

end Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.ScopedBindingLoans
