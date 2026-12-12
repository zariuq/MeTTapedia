module

public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.ScopedKnowledgeObservations

/-! # Checkpoints for edits to a live equation history
Each occurrence carries its original constraints and continuation budget.
A removal or replacement restores the actual solver cut immediately before
that occurrence. Only surviving later batches are run again. Index zero is
the most recent occurrence; equal equations are not the same occurrence.
This is a host edit to the history, not a new tcalc command for untelling. -/

@[expose] public section
set_option autoImplicit false
namespace Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.LiveKnowledge.History
open Mettapedia.OSLF.Binding
open ContextualResidual (Problem)
open ContextualFrameWorklist (Result)
variable {S : Signature} {V : Type} {d : V → MetaArity S}

structure Batch (d : V → MetaArity S) where
  equations : Problem d
  fuel : Nat
  apart : Problem d := []

def theory : List (Batch d) → Problem d
  | [] => []
  | b::older => theory older ++ b.equations

def exclusions : List (Batch d) → Problem d
  | [] => []
  | b::older => exclusions older ++ b.apart

def facts (w : List (Batch d)) : Facts d := ⟨theory w,exclusions w⟩

variable [DecidableEq S.Srt] [∀ s, DecidableEq (S.Op s)] [DecidableEq V]
def fresh : (word : List (Batch d)) → Result (theory word)
  | [] => ContextualFrameWorklist.run 0 d []
  | b::older => (fresh older).resume b.fuel b.equations

structure Cut (word : List (Batch d)) where
  result : Result (theory word)
  original : result = fresh word

inductive Book (d : V → MetaArity S) : List (Batch d) → Type 1 where
  | nil : Book d []
  | snoc {w : List (Batch d)} (older : Book d w) (b : Batch d) (saved : Cut (b::w)) : Book d (b::w)

def current {w : List (Batch d)} : Book d w → Cut w
  | .nil => ⟨ContextualFrameWorklist.run 0 d [],rfl⟩
  | .snoc _ _ saved => saved

def push {w : List (Batch d)} (book : Book d w) (b : Batch d) : Book d (b::w) :=
  .snoc book b ⟨(current book).result.resume b.fuel b.equations,
    congrArg (fun past => past.resume b.fuel b.equations) (current book).original⟩

def rebuild : (w : List (Batch d)) → Book d w
  | [] => .nil
  | b::older => push (rebuild older) b

/-- Cost here counts solver resume calls, not internal unification steps. -/
structure Repair (d : V → MetaArity S) where
  word : List (Batch d)
  checkpoint : Book d word
  calls : Nat

def edit (replacement : Option (Batch d)) : List (Batch d) → Nat → Option (List (Batch d))
  | [],_ => none
  | _::older,0 => some (replacement.toList ++ older)
  | b::older,i+1 => (edit replacement older i).map (b::·)

def repair (replacement : Option (Batch d)) : {w : List (Batch d)} → Book d w → Nat → Option (Repair d)
  | _,.nil,_ => none
  | _,.snoc (w:=w) older _ _,0 =>
    match replacement with
    | none => some ⟨w,older,0⟩
    | some b => some ⟨b::w,push older b,1⟩
  | _,.snoc older b _,i+1 => (repair replacement older i).map fun out =>
    ⟨b::out.word,push out.checkpoint b,out.calls+1⟩

theorem edit_exact {w : List (Batch d)} (b : Book d w) (i : Nat) (replacement : Option (Batch d)) :
    (repair replacement b i).map Repair.word = edit replacement w i := by
  induction b generalizing i with
  | nil => rfl
  | snoc older entry cut ih =>
    cases i with
    | zero => cases replacement <;> rfl
    | succ i =>
      simp only [repair,edit,← ih i]
      cases repair replacement older i <;> rfl

theorem work_exact {w : List (Batch d)} (b : Book d w) (i : Nat) (replacement : Option (Batch d))
    {out : Repair d} (ok : repair replacement b i=some out) :
    out.calls=i+replacement.toList.length := by
  induction b generalizing i out with
  | nil => cases ok
  | snoc older entry cut ih =>
    cases i with
    | zero => cases replacement <;> cases ok <;> rfl
    | succ i =>
      obtain ⟨prior,found,rfl⟩ := Option.map_eq_some_iff.mp ok
      change prior.calls+1=_; rw [ih i found]; omega

/-- All cut observers, including a budget-sensitive unknown result, agree
with rerunning the *edited ordered batches and their original budgets*. -/
theorem repaired_inspect {w : List (Batch d)} (b : Book d w) (i : Nat) (replacement : Option (Batch d))
    {out : Repair d} (ok : repair replacement b i=some out) (q : Query d) (possible : Bool) (fuel : Nat) :
    edit replacement w i=some out.word ∧
    inspect (facts out.word) (current out.checkpoint).result q possible fuel = inspect (facts out.word) (fresh out.word) q possible fuel := by
  exact ⟨(edit_exact b i replacement).symm.trans (by rw [ok]; rfl),congrArg (fun s => inspect (facts out.word) s q possible fuel) (current out.checkpoint).original⟩

end Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.LiveKnowledge.History
