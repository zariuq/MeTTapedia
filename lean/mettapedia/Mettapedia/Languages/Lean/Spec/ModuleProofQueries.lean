module

public import Mettapedia.Languages.Lean.Spec.ModuleProofAccess

/-!
# The cost of deferring access to theorem bodies

A client can interleave constant lookups and reductions, choosing its
next question from the answer, including a failed lookup. Compiling
this interaction over one shared table produces just the questions
about access. No access read licenses reuse across all callers. After
a read the same license still holds for callers agreeing on the
observations made, including denials.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.Lean.Spec.ModuleSurface.Publication.Queries

open _root_.Lean (Name DefinitionSafety)
open Lean4Lean (VLevel)
open Mettapedia.Machines.ReadOnlyQuery

inductive Question where
  | typeOf (U : Nat) (s : DefinitionSafety) (n : Name) (ls ls' : List VLevel)
  | bodyOf (U : Nat) (s : DefinitionSafety) (n : Name) (ls : List VLevel)

inductive Reply where
  | typeOf (ty : Option Expr)
  | bodyOf (rhs : Option (Expr × Expr))

/-- The caller first receives a projected environment. -/
def answer (r : Revision) (e : Env) : Question → Reply
  | .typeOf U s n ls ls' => .typeOf (Check.constJ e U s n ls ls')
  | .bodyOf U s n ls => .bodyOf (r.unfoldAt e U s n ls)

/-- A type question never consults the proof view. -/
def lower (r : Revision) (e : Env) : Question → Program Name Bool Reply
  | .typeOf U s n ls ls' => .pure (.typeOf (Check.constJ e U s n ls ls'))
  | .bodyOf U s n ls => map Reply.bodyOf (demand r e U s n ls)

variable {A : Type} {r : Revision} {e : Env} {before after : Permission}

def compile (r : Revision) (e : Env) : Program Question Reply A → Program Name Bool A
  | .pure a => .pure a
  | .read q next =>
    Mettapedia.Machines.ReadOnlyQuery.bind (lower r e q) fun a => compile r e (next a)

theorem one (p : Permission) (q : Question) :
    (run p (lower r e q)).answer = answer r (restrict e p) q := by
  cases q with
  | typeOf => simp [lower, run, answer, typing_any]
  | bodyOf => simp only [lower, run_map, answer, demand_eq]

/-- Every path has the same result as projecting the environment
first. The answer type may distinguish each form of failure. -/
theorem correct (p : Permission) (client : Program Question Reply A) :
    (run p (compile r e client)).answer = (run (answer r (restrict e p)) client).answer := by
  induction client with
  | pure => rfl
  | read q next ih =>
    rw [compile, run_bind]
    simp only [one, ih, run]

theorem same_result (client : Program Question Reply A)
    (agree : Agrees after (run before (compile r e client)).reads) :
    (run (answer r (restrict e after)) client).answer =
      (run (answer r (restrict e before)) client).answer := by
  rw [← correct, ← correct, run_eq_of_agrees before after _ agree]

theorem independent (client : Program Question Reply A)
    (noneRead : (run before (compile r e client)).reads = []) (after : Permission) :
    (run (answer r (restrict e after)) client).answer =
      (run (answer r (restrict e before)) client).answer := by
  apply same_result
  rw [noneRead]
  intro pair h
  contradiction

/-- This characterizes stability of the complete observation. A
program can still ignore the answer to an unnecessary question. -/
theorem all_callers_iff (p : Permission) (code : Program Name Bool A) :
    (∀ q : Permission, run q code = run p code) ↔ (run p code).reads = [] := by
  constructor
  · intro h
    cases code with
    | pure => rfl
    | read n next =>
      have eq := congrArg Observation.reads (h (fun m => !(p m)))
      simp only [run, List.cons.injEq, Prod.mk.injEq] at eq
      have hh := eq.1.2
      cases hn : p n <;> simp [hn] at hh
  · intro nil q
    apply run_eq_of_agrees
    rw [nil]
    intro pair h
    contradiction

theorem no_access_new (client : Program Question Reply A) (p : Permission) :
    (run p (compile .v438 e client)).reads = [] := by
  induction client with
  | pure => rfl
  | read q next ih =>
    rw [compile, run_bind]
    cases q <;> simp only [lower, run_map, no_demand_new, run, ih, List.nil_append]

end Mettapedia.Languages.Lean.Spec.ModuleSurface.Publication.Queries
