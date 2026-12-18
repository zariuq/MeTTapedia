module

public import Mettapedia.Languages.MeTTa.PeTTa.ActivationDispatch
public import Mettapedia.GSLT.Dynamics.PartialRegionPlan

/-!
# Branching on scoped observations

A pure test can inspect the shape of an operand to a specified depth or the
length of its expression spine. The two operands may come from distinct
activations. Compare after reading just these observations, and return the
selected continuation without entering its sibling. The source interpreter
instead substitutes both operands first.

Unknown tests, including any for which this observation is insufficient,
return the original entrance to the interpreter. In particular a finite
prefix of a tree cannot certify equality of arbitrary terms. The continuation
may observe work, bindings, effects and ordered occurrences.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.MeTTa.PeTTa.ActivationBranch

open Mettapedia.Languages.MeTTa.OSLFCore (Atom)
open Mettapedia.Languages.MeTTa.SubstitutionAlgebra (Subst)
open Mettapedia.Languages.MeTTa.PeTTa.ReadbackElision
  (Acyclic resolution observeRoot)
open Mettapedia.Languages.MeTTa.PeTTa.ReadbackObservers
  (Shape shape shapeThrough shapeThrough_eq elements elements_observeRoot)
open Mettapedia.Languages.MeTTa.PeTTa.ActivationReadsThroughFrame
  (readThrough readThrough_eq_rename)
open Mettapedia.Languages.MeTTa.PeTTa.LibTransformStep (rename)
open Mettapedia.GSLT.Dynamics.PartialRegionPlan

inductive Read where
  | tree (depth : Nat)
  | size

structure Operand where
  activation : Nat
  source : Atom
  read : Read

abbrev Observation := Shape ⊕ Option Nat

variable {σ : Subst} (acyclic : Acyclic σ)

def inspect (read : Read) (term : Atom) : Observation :=
  match read with
  | .tree depth => .inl (shape depth term)
  | .size => .inr ((elements term).map List.length)

noncomputable def direct (op : Operand) : Observation :=
  let term := rename op.activation op.source
  match op.read with
  | .tree depth => .inl (shapeThrough σ acyclic depth term)
  | .size => .inr ((elements (observeRoot σ acyclic term)).map List.length)

noncomputable def materialized (op : Operand) : Observation :=
  inspect op.read (readThrough (resolution σ acyclic) op.activation op.source)

theorem direct_eq (op : Operand) : direct acyclic op = materialized acyclic op := by
  unfold direct materialized
  rw [readThrough_eq_rename]
  cases op.read with
  | tree depth => exact congrArg Sum.inl (shapeThrough_eq acyclic depth _)
  | size =>
    simp only [inspect, ← elements_observeRoot acyclic, Option.map_map]
    simp [Function.comp_def]

structure Test where
  left : Operand
  right : Operand
  compare : Observation → Observation → Option Bool

variable {Result : Type} (resume : Test → Bool → Result) (unknown : Test → Result)

noncomputable def sourceBranch (t : Test) : Result :=
  match t.compare (materialized acyclic t.left) (materialized acyclic t.right) with
  | none => unknown t
  | some side => resume t side

noncomputable def compiledBranch (t : Test) : Attempt Test Result :=
  match t.compare (direct acyclic t.left) (direct acyclic t.right) with
  | none => .declined t
  | some side => .committed (resume t side)

theorem branch_exact :
    realize (compiledBranch acyclic resume) (sourceBranch acyclic resume unknown) =
      sourceBranch acyclic resume unknown := by
  apply realize_exact
  · intro t restored h
    unfold compiledBranch at h
    split at h <;> cases h
    rfl
  · intro t result h
    simp only [compiledBranch, direct_eq] at h
    unfold sourceBranch
    split at h <;> simp_all

/-- Two distinct arguments with the same outer shape need a deeper
observation. Comparing only the roots here would take the wrong branch. -/
theorem root_alone_insufficient :
    let a := Atom.expression [.symbol "left"]
    let b := Atom.expression [.symbol "right"]
    inspect (.tree 1) a = inspect (.tree 1) b ∧ a ≠ b := by
  exact ⟨rfl, by decide⟩

open Mettapedia.Languages.MeTTa.SubstitutionAlgebra
  (subst vars subst_eq_self_of_silentOn)

/-- A private destination is joined to the binder before the producer
runs. Its name must not be visible in the continuation. -/
def join (temporary binder : String) : Subst :=
  fun x => if x = temporary then some (.var binder) else none

/-- Eliminate a binder-first join in front of an ordered producer. The
producer sees its destination after the join. It can fail or provide
several different solutions. The body is read after each such solution,
including any bindings of aliases acquired by the producer. -/
theorem directDestination (temporary binder : String) (body : Atom)
    (fresh : temporary ∉ vars body)
    (produce : Atom → List Subst) (answer : Atom → List Result) :
    (produce (subst (join temporary binder) (.var temporary))).flatMap
        (fun solution => answer (subst solution (subst (join temporary binder) body))) =
      (produce (.var binder)).flatMap (fun solution => answer (subst solution body)) := by
  have keep : subst (join temporary binder) body = body := by
    apply subst_eq_self_of_silentOn
    intro x member
    have ne : x ≠ temporary := fun eq => fresh (eq ▸ member)
    simp [join, ne]
  rw [keep]
  simp [subst, join]

theorem capturedDestination :
    subst (join "temp" "local") (.var "temp") ≠ .var "temp" := by
  decide

end Mettapedia.Languages.MeTTa.PeTTa.ActivationBranch
