module

public import Mettapedia.Languages.HOLLight.ReplayOccupancy

/-!
# Updating the three indices on actual HOLR records

Only a committed record changes the indices. Every successful output
contributes one live bit per result. Failed identifiers still advance
the appropriate high-water mark. A type definition has two result
identifiers. The name dictionary has no droppable object cells.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.HOLLight.ReplayOccupancy

open Mettapedia.Machines.SparseOccupancy
open RuleModulePrimitives RuleModuleKernelSoundness

structure Indices where
  types : Index
  terms : Index
  thms : Index

structure Covers (x : Indices) (tb : Tables) : Prop where
  types : Tracks x.types tb.types
  terms : Tracks x.terms tb.terms
  thms : Tracks x.thms tb.thms

def initial : Indices := ⟨Index.empty 0,Index.empty 0,Index.empty 0⟩

theorem start (p : Policy) (m : Mode) : Covers initial (initialReplay p m).tables :=
  ⟨.init,.init,.init⟩

def outputs (x : Indices) (tb : Tables) (active : Bool) : Out → Indices
  | .none => x
  | .type => {x with types := x.types.push (val tb.types.next) active}
  | .term => {x with terms := x.terms.push (val tb.terms.next) active}
  | .thm => {x with thms := x.thms.push (val tb.thms.next) active}
  | .thm2 =>
    let first := x.thms.push (val tb.thms.next) active
    {x with thms := first.push (val (natInc tb.thms.next)) active}

def success (x : Indices) (tb : Tables) : Record → Indices
  | .dropType i => {x with types := x.types.set (val i) false}
  | .dropTerm i => {x with terms := x.terms.set (val i) false}
  | .dropThm i => {x with thms := x.thms.set (val i) false}
  | r => outputs x tb true (recOut r)

variable {x : Indices} {rp final : Replay} {tb : Tables} {r : Record} {o : Exec}

theorem Covers.failed (h : Covers x tb) (out : Out) :
    Covers (outputs x tb false out) (putFailed tb out) := by
  cases out with
  | none => exact h
  | type => exact ⟨h.types.put .failed,h.terms,h.thms⟩
  | term => exact ⟨h.types,h.terms.put .failed,h.thms⟩
  | thm => exact ⟨h.types,h.terms,h.thms.put .failed⟩
  | thm2 => exact ⟨h.types,h.terms,(h.thms.put .failed).put .failed⟩

theorem Covers.execution (h : Covers x rp.tables)
    (allowed : validate rp.tables r = .valid) (exec : ExecRel rp r o)
    (done : o = .ok final) :
    final.book.nfailed = rp.book.nfailed ∧ Covers (success x rp.tables r) final.tables := by
  cases exec <;> try contradiction
  all_goals
    try simp only [execTy,execTm,execKr,execCheck] at done
    try split at done
    all_goals
      cases done
    refine ⟨rfl,?_⟩
    first
    | exact h
    | exact ⟨h.types,h.terms,h.thms⟩
    | exact ⟨h.types.put (.ok _),h.terms,h.thms⟩
    | exact ⟨h.types,h.terms.put (.ok _),h.thms⟩
    | exact ⟨h.types,h.terms,h.thms.put (.ok _)⟩
    | exact ⟨h.types,h.terms,(h.thms.put (.ok _)).put (.ok _)⟩
    | exact ⟨h.types.drop allowed,h.terms,h.thms⟩
    | exact ⟨h.types,h.terms.drop allowed,h.thms⟩
    | exact ⟨h.types,h.terms,h.thms.drop allowed⟩

/-- Probe-mode failures reserve failed slots. A failed check,
which has no output identifier, changes no slot. -/
def commit (x : Indices) (rp : Replay) (r : Record) (ok : Bool) :=
  if ok then success x rp.tables r else outputs x rp.tables false (recOut r)

private theorem check_has_no_output (exec : ExecRel rp r o)
    (failed : o = .checkFailed) : recOut r = .none := by
  cases exec <;> try rfl
  all_goals try contradiction
  all_goals
    simp only [execTy,execTm,execKr] at failed
    split at failed <;> contradiction

def advance (x : Indices) (rp : Replay) (r : Record) (final : Replay) :=
  commit x rp r (decide (final.book.nfailed = rp.book.nfailed))

private theorem failed_output (rp : Replay) (x : Indices) (r : Record) (out : Out) (f : Flag) :
    advance x rp r (commitFailed rp out f) = outputs x rp.tables false (recOut r) := by
  have ne : natInc rp.book.nfailed ≠ rp.book.nfailed := by
    intro stuck
    have := val_natInc rp.book.nfailed
    rw [stuck] at this
    omega
  simp [advance,commitFailed,ne,commit]

theorem Covers.continued (h : Covers x rp.tables) (step : StepRel rp r (.continue final)) :
    Covers (advance x rp r final) final.tables := by
  cases step with
  | depfail | refusedProbe =>
    rw [failed_output]
    exact h.failed _
  | ok allowed exec =>
    obtain ⟨counts,accepted⟩ := h.execution allowed exec rfl
    simp only [advance,commitOk,counts,decide_true,commit,ite_true]
    exact accepted
  | checkFailedProbe _ exec =>
    rw [failed_output,check_has_no_output exec rfl]
    exact h

/-- Prefixes end just before the next record becomes visible. -/
inductive Prefix : Replay → List (Record × Replay) → Replay → Prop where
  | empty {rp : Replay} : Prefix rp [] rp
  | next {rp final endState : Replay} {r : Record} {follow : List (Record × Replay)} :
      StepRel rp r (.continue final) → Prefix final follow endState →
      Prefix rp ((r,final) :: follow) endState

def run (x : Indices) (rp : Replay) : List (Record × Replay) → Indices
  | [] => x
  | (r,after) :: more => run (advance x rp r after) after more

theorem Covers.prefix (h : Covers x rp.tables) {path : List (Record × Replay)}
    (steps : Prefix rp path final) : Covers (run x rp path) final.tables := by
  induction steps generalizing x with
  | empty => exact h
  | next step _ ih => exact ih (h.continued step)

end Mettapedia.Languages.HOLLight.ReplayOccupancy
