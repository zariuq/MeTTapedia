module

public import Mettapedia.Machines.PatternFields
public import Mettapedia.Machines.ConstraintPropagation.ClosedCall

/-!
# A private match with a watched input

Following a field of an already matched constructor is a read. Returning
that field to an outer variable can write to the outer variable, or to
a free name when aliases are oriented. The receiver decides the actual
target and image. An output that needs a general unification may require
a larger set of targets.

The local variables are private and occur once in the matched pattern.
Only publication writes to the shared table. A watch elsewhere in the
input imposes no extra inspection for this projection. An observer of
the published identity forces one field read, and a pending watch at
the actual target is exactly the obstruction to silent publication.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Machines.ProjectionWatches

open PatternFields ReadOnlyQuery ConstraintPropagation ConstraintPropagation.ClosedCall

variable {S K V I G A : Type} [DecidableEq S] [DecidableEq I]

/-- Match a linear head, publish its selected field, then commit. If
matching did not supply the field, later clauses remain available. -/
def source [DecidableEq V] (fields : List (S × K)) (out : S)
    (row : K → V) (s : TableState I A G) (orient : V → I × A)
    (later : List (TableState I A G)) : List (TableState I A G) :=
  match (solve row fields (fun _ => none)).bind (· out) with
  | none => later
  | some v => [s.bind (orient v).1 (orient v).2]

theorem selected [DecidableEq V] (fields : List (S × K)) (out : S)
    (linear : (fields.map Prod.fst).Nodup) (k : K) (atField : (out,k) ∈ fields)
    (row : K → V) (s : TableState I A G) (orient : V → I × A)
    (later : List (TableState I A G)) :
    source fields out row s orient later =
      [s.bind (orient (row k)).1 (orient (row k)).2] := by
  unfold source
  rw [solve_linear row linear (by simp)]
  simp [reads _ _ linear atField]

/-- Silence requires exactly this one test, assuming a known target.
In particular an empty queue is no evidence about the next binding. -/
theorem silent_iff (s : TableState I A G) (i : I) (a : A) :
    s.bind i a = batch s [(i,a)] ↔ s.watching i = [] := by
  refine ⟨?_, one s i a⟩
  intro eq
  have h := congrArg TableState.woken eq
  change s.woken ++ s.watching i = s.woken at h
  exact List.append_cancel_left (h.trans (List.append_nil _).symm)

theorem private_match [DecidableEq V] (fields : List (S × K)) (out : S)
    (linear : (fields.map Prod.fst).Nodup) (k : K) (atField : (out,k) ∈ fields)
    (row : K → V) (s : TableState I A G) (orient : V → I × A)
    (later : List (TableState I A G)) :
    source fields out row s orient later = [batch s [orient (row k)]] ↔
      s.watching (orient (row k)).1 = [] := by
  rw [selected fields out linear k atField]
  simp only [List.cons.injEq, and_true]
  exact silent_iff _ _ _

omit [DecidableEq I] in
theorem field_only (fields : List (S × K)) (out : S)
    (linear : (fields.map Prod.fst).Nodup) (k : K) (atField : (out,k) ∈ fields)
    (row : K → V) :
    project row (fun _ => none) fields out = some (row k) := reads _ _ linear atField

omit [DecidableEq I] in
theorem minimum [DecidableEq K] [Nontrivial V] (fields : List (S × K)) (out : S)
    (linear : (fields.map Prod.fst).Nodup) (k : K) (atField : (out,k) ∈ fields)
    (q : Program K V (Option V))
    (right : ∀ row, (run row q).answer = project row (fun _ => none) fields out)
    (row : K → V) :
    k ∈ (run row q).reads.map Prod.fst := by
  obtain ⟨v,hv⟩ := exists_ne (row k)
  apply must_read_changed _ q right row k v
  simp [field_only fields out linear k atField, hv]

theorem unrelated :
    source [(0,1),(1,2)] 0 id waiting (fun v => (6,v)) [] = [batch waiting [(6,1)]] := by
  exact (private_match [(0,1),(1,2)] 0 (by decide) 1 (by decide) id waiting
    (fun v => (6,v)) []).mpr rfl

theorem alias_wakes :
    (waiting.bind 1 4).woken = [2,0,1] ∧ (batch waiting [(1,4)]).woken = [2] := by
  decide

theorem equality_before_commit :
    source [(0,1),(0,2)] 0 id waiting (fun v => (6,v)) [] = [] := by
  simp [source, repeated_slot]

end Mettapedia.Machines.ProjectionWatches
