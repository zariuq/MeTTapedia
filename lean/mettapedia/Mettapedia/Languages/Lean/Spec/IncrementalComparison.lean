module

public import Mettapedia.Languages.Lean.Spec.OpenReuse
public import Mettapedia.Machines.IncrementalInspection

/-!
# Updating generated Lean comparisons

A read-only producer may depend on source text, failed lookups, ordered
instance choices or executed metaprograms. After an edit, only producers
whose observations change need new observations. A changed observation
may still present the same pair of expressions in the shared vocabulary.

The environment, permission policy, arithmetic, equations and search depth
are fixed for this second reuse. No recursive cost or failure is inferred
from equality of terms between different theories.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.Lean.Spec.OpenTerms.Incremental

open _root_.Lean (DefinitionSafety)
open Mettapedia.Machines ReadOnlyQuery IncrementalInspection
open NatLitArith (NatOp)
open Check (Res)

structure Goal (registry : Registry) where
  context : List LocalDecl
  names : Nat → Nat
  assigned : Assigned registry context names
  left : Expr
  right : Expr

structure Theory where
  ext : Bool
  guard : ProjGuardPolicy
  env : Env
  equations : Equation → Prop
  rules : List Equation
  operations : List NatOp
  universes : Nat
  safety : DefinitionSafety
  depth : Nat
  closed : EnvClosed env equations
  allowed : ∀ rule ∈ rules, equations rule
  arithmetic : ∀ op ∈ operations, op.Family ext guard env equations universes safety

variable {registry : Registry} {Job Key Word : Type}

def key (goal : Goal registry) :=
  (ren goal.names goal.left, ren goal.names goal.right)

def compare (theory : Theory) (goal : Goal registry) : Res Expr :=
  (Check.run theory.ext theory.guard theory.env theory.rules theory.operations
    theory.universes theory.safety theory.depth
    (.synth goal.context goal.left goal.right)).map (ren goal.names)

theorem agree (theory : Theory) {a b : Goal registry} (same : key a = key b) :
    compare theory a = compare theory b :=
  compare_named theory.closed theory.allowed a.assigned b.assigned
    (congrArg Prod.fst same) (congrArg Prod.snd same)

theorem authority (theory : Theory) {goal : Goal registry} {type : Expr}
    (checked : compare theory goal = .ok type) :
    ∃ B, ren goal.names B = type ∧
      TypedDefEq theory.ext theory.guard theory.env theory.equations
        theory.universes theory.safety goal.context goal.left goal.right B := by
  obtain ⟨B, accepted, same⟩ := Check.Res.map_eq_ok checked
  exact ⟨B, same, Check.run_sound theory.allowed theory.arithmetic _ _ _ accepted⟩

variable [DecidableEq Job] [DecidableEq Key]
    (jobs : Finset Job) (make : Job → Program Key Word (Goal registry))
    {before : Snapshot Job Key Word (Goal registry)} {old new : Key → Word}
    {edits : Finset Key}

def comparisons (before after : Snapshot Job Key Word (Goal registry))
    (edits : Finset Key) : Finset Job :=
  (affected before edits).filter fun j =>
    key (before.results j).answer ≠ key (after.results j).answer

omit [DecidableEq Key] in
theorem comparisons_subset (before after : Snapshot Job Key Word (Goal registry)) (edits : Finset Key) :
    comparisons before after edits ⊆ affected before edits := Finset.filter_subset _ _

theorem compared_iff (prior : Describes jobs make old before) (delta : Edits old new edits) (j : Job) :
    j ∈ comparisons before (refresh make before new edits) edits ↔
      j ∈ jobs ∧ key (run old (make j)).answer ≠ key (run new (make j)).answer := by
  rw [comparisons, Finset.mem_filter]
  constructor
  · rintro ⟨affected, changed⟩
    have mem := ((affected_iff jobs make prior delta j).mp affected).1
    rw [prior.correct _ mem, (updated jobs make prior delta).correct _ mem] at changed
    exact ⟨mem, changed⟩
  · rintro ⟨mem, changed⟩
    have touch := answer_change jobs make prior delta mem (fun eq => changed (congrArg key eq))
    refine ⟨touch, ?_⟩
    rwa [prior.correct _ mem, (updated jobs make prior delta).correct _ mem]

def resume (theory : Theory) (before : Snapshot Job Key Word (Goal registry))
    (new : Key → Word) (edits : Finset Key) (saved : Job → Res Expr) : Job → Res Expr :=
  let now := refresh make before new edits
  let work := comparisons before now edits
  fun job => if job ∈ work then compare theory (now.results job).answer else saved job

/-- All outcomes coincide, including a failed or incomplete search.
The producer uses the updated read index and the comparison uses only
the updated goals whose opened operands changed. -/
theorem exact_resume (theory : Theory) (prior : Describes jobs make old before)
    (delta : Edits old new edits) {saved : Job → Res Expr}
    (previous : ∀ j ∈ jobs, saved j = compare theory (before.results j).answer)
    {j : Job} (mem : j ∈ jobs) :
    resume make theory before new edits saved j = compare theory (run new (make j)).answer := by
  unfold resume
  split
  · rw [(updated jobs make prior delta).correct j mem]
  · rename_i unchanged
    rw [previous j mem, prior.correct j mem]
    exact agree theory (by
      by_contra changed
      exact unchanged ((compared_iff jobs make prior delta j).mpr ⟨mem, changed⟩))

theorem accepted (theory : Theory) (prior : Describes jobs make old before)
    (delta : Edits old new edits) {saved : Job → Res Expr}
    (previous : ∀ j ∈ jobs, saved j = compare theory (before.results j).answer)
    {j : Job} (mem : j ∈ jobs) {type : Expr}
    (ok : resume make theory before new edits saved j = .ok type) :
    let goal := (run new (make j)).answer
    ∃ B, ren goal.names B = type ∧
      TypedDefEq theory.ext theory.guard theory.env theory.equations
        theory.universes theory.safety goal.context goal.left goal.right B := by
  rw [exact_resume jobs make theory prior delta previous mem] at ok
  exact authority theory ok

end Mettapedia.Languages.Lean.Spec.OpenTerms.Incremental
