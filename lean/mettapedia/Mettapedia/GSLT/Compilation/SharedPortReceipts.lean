module

public import Mettapedia.GSLT.Compilation.SharedPortEvaluation
public import Mettapedia.GSLT.Compilation.EvaluationLookupTrace

/-! # Restoring a shared evaluator entry after a provider change

A receipt owns the ordered answers that its queries read. Reuse compares
those answers with the live provider and checks the value currently at the
requested handle. The former provider is needed only in the proof. -/

@[expose] public section

set_option autoImplicit false
namespace Mettapedia.GSLT.Compilation.PositionedEvaluation
open Mettapedia.OSLF.MeTTaIL.Syntax (LanguageDef.Source Pattern)
open Mettapedia.OSLF.MeTTaIL.Engine (RelationEnv)
open Mettapedia.OSLF.MeTTaIL.ReferenceStep (stepsAt)
open Mettapedia.Algorithms.Compression.FramedTree (Tree)
open EvaluationMetagraphValues (term?)
open EvaluationLookupTrace (Request requests)
abbrev Reading := Request × List (List Pattern)

def readings (env : RelationEnv) (qs : List Request) : List Reading :=
  qs.map fun q => (q,env.tuples q.1 q.2)

structure Receipt (l : LanguageDef.Source) (fuel : Nat) (source : Pattern) where
  rows : Candidates
  trace : List Reading
  origin : ∃ env, rows = stepsAt env l fuel source ∧ trace = readings env (requests env l fuel source)

def Receipt.capture (env : RelationEnv) (l : LanguageDef.Source) (fuel : Nat) (source : Pattern) : Receipt l fuel source :=
  ⟨stepsAt env l fuel source,readings env (requests env l fuel source),env,rfl,rfl⟩

def Receipt.current {l n s} (r : Receipt l n s) (now : RelationEnv) : Bool :=
  r.trace.all fun (q,old) => old == now.tuples q.1 q.2

theorem Receipt.replay {l n s} (r : Receipt l n s) (now : RelationEnv) (fresh : r.current now = true) :
    r.rows = stepsAt now l n s := by
  obtain ⟨env,rows,trace⟩ := r.origin
  rw [rows]
  apply EvaluationLookupTrace.replay
  intro q used
  have inside : (q,env.tuples q.1 q.2) ∈ r.trace :=
    trace ▸ List.mem_map.mpr ⟨q,used,rfl⟩
  exact beq_iff_eq.mp (List.all_eq_true.mp fresh _ inside)

/-- An entry may be transferred between arenas or provider revisions
when the new handle denotes the same syntax and its recorded reads pass. -/
def Memo.restore? {l : LanguageDef.Source} {s : Pattern} {vs : List Tree} (now : RelationEnv)
    (c : Memo (candidates l now) vs) (i : Nat) (r : Receipt l 1 s) : Option (Memo (candidates l now) vs) :=
  match at_ : vs[i]? with
  | none => none
  | some t =>
    if decoded : term? t = some s then
      if fresh : r.current now = true then
        some (c.insert i t at_ r.rows (by simpa only [candidates,decoded] using r.replay now fresh))
      else none
    else none

/-- The caller gets a genuine hit with the original ordered witness list. -/
theorem Memo.restored {l s vs} (now : RelationEnv) (c : Memo (candidates l now) vs) (i : Nat)
    (r : Receipt l 1 s) (out : Memo (candidates l now) vs) (ok : c.restore? now i r = some out) :
    out.fetch i = (r.rows,out) := by
  unfold Memo.restore? at ok
  split at ok
  · contradiction
  · split at ok
    · split at ok
      · obtain rfl := Option.some.inj ok
        apply Memo.fetch_hit
        simp [Memo.insert]
      · contradiction
    · contradiction

end Mettapedia.GSLT.Compilation.PositionedEvaluation
