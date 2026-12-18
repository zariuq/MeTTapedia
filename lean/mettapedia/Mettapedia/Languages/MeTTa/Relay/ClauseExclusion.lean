module

public import Mettapedia.Languages.MeTTa.Relay.ClauseArticle
public import Mettapedia.Logic.LP.FiniteClauseCover

/-!
# Replay of tabular exclusions

Each record identifies a domain size, a table rank, an input clause,
and values of that clause's slots. Recompute the table and test just
this assignment. Exhausting the table space is evidence against all
models only in the function-free fragment.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.MeTTa.Relay.ClauseArticle.Cover

open Mettapedia.Logic.LP ClauseModels FirstOrderBridge

structure Against where
  domain : ℕ
  address : ℕ
  clause : ℕ
  assignment : List ℕ

abbrev count (d : Alphabet) (n : ℕ) :=
  (∏ r, 2 ^ (n ^ (sig d).relationArity r)) * n ^ d.constants.length

def rank {d : Alphabet} (ff : (sig d).isFunctionFree) (n : ℕ) :
    Tables (sig d) n ≃ Fin (count d n) :=
  FiniteCover.tableRank d.constants.length n (sig d).relationArity
    ℕ (sig d).functionArity ff

def atSize (d : Alphabet) (j : ℕ) := ∑ m ∈ Finset.range j, count d (m+1)

variable {d : Alphabet} {j : ℕ}

/-- Slots in a scoped expression are de Bruijn indices. In the packet,
assignments are written in binder order. -/
def assignment (j : ℕ) (values : List ℕ) : Option (ℕ → Fin (j+1)) := do
  let xs ← values.reverse.mapM fun v =>
    if h : v < j + 1 then some (⟨v,h⟩ : Fin (j+1)) else none
  return fun i => xs[i]?.getD 0

def failed (cs : Inputs) (problem : Problem (sig d)) (T : Tables (sig d) (j+1))
    (index : ℕ) (row : Option Against) : Bool :=
  match row with
  | none => false
  | some r =>
    if h : r.clause < problem.length then
      match cs[r.clause]?, assignment j r.assignment with
      | some src, some ρ =>
          r.domain == j+1 && r.address == index && r.assignment.length == src.1 &&
          !(problem[r.clause]).any (accepts T ρ)
      | _,_ => false
    else false

theorem failed_sound {cs : Inputs} {p : Problem (sig d)} {T : Tables (sig d) (j+1)}
    {idx : ℕ} {row : Option Against} (h : failed cs p T idx row = true) :
    ¬ @Models _ p (Fin (j+1)) T.structureOf := by
  intro model
  unfold failed at h
  split at h
  · contradiction
  next r =>
    split at h
    next inRange =>
      split at h
      next src ρ _ _ =>
        obtain ⟨l,hl,ok⟩ := model _ (List.getElem_mem inRange) ρ
        have success := List.any_eq_true.mpr ⟨l,hl,(accepts_iff T ρ l).mpr ok⟩
        simp [success] at h
      next => contradiction
    next => contradiction

def replay (ff : (sig d).isFunctionFree) (cs : Inputs) (p : Problem (sig d))
    (rows : Array Against) : Bool :=
  rows.size == atSize d (max 1 d.constants.length) &&
    decide (∀ j : Fin (max 1 d.constants.length), ∀ i : Fin (count d (j.val+1)),
      failed cs p ((rank ff (j.val+1)).symm i) i.val (rows[atSize d j.val + i.val]?) = true)

theorem replay_sound {cs : Inputs} {p : Problem (sig d)} {ff : (sig d).isFunctionFree}
    {rows : Array Against} (h : replay ff cs p rows = true)
    {M : Type*} [(language (sig d)).Structure M] [Nonempty M] :
    ¬ Models p M := by
  intro model
  obtain ⟨k,pos,le,T,yes⟩ := small_model ff model
  cases k with
  | zero => contradiction
  | succ n =>
    have below : n < max 1 d.constants.length := by
      simpa [bound, sig] using le
    unfold replay at h
    rw [Bool.and_eq_true] at h
    have checks := of_decide_eq_true h.2
    have bad := checks ⟨n,below⟩ (rank ff (n+1) T)
    simp only [Equiv.symm_apply_apply] at bad
    exact failed_sound bad yes

theorem noFunctions (d : Alphabet) (h : d.functions.length = 0) : (sig d).isFunctionFree :=
  ⟨fun f => Nat.not_lt_zero _ (lt_of_lt_of_eq f.isLt h)⟩

/-- Check easy lower bounds on the number of records first. In
particular, avoid computing a doubly-exponential capacity for a short
article which cannot possibly cover even one predicate column. -/
def enough (d : Alphabet) (length : ℕ) : Bool :=
  let n := max 1 d.constants.length
  n ≤ length && d.tests.length ≤ length &&
    (n == 1 || d.tests.all fun r => r.2 ≤ length && n ^ r.2 ≤ length)

def verify (d : Alphabet) (cs : Inputs) (rows : Array Against) : Bool :=
  if empty : d.functions.length = 0 then
    match decode d cs with
    | none => false
    | some p => enough d rows.size && replay (noFunctions d empty) cs p rows
  else false

theorem verify_excludes (d : Alphabet) (cs : Inputs) (rows : Array Against)
    (accepted : verify d cs rows = true) :
    ∃ p, decode d cs = some p ∧
      ∀ (M : Type*) [s : (language (sig d)).Structure M] [Nonempty M],
        ¬ @Models _ p M s := by
  unfold verify at accepted
  split at accepted
  · split at accepted
    · contradiction
    next p parsed =>
      refine ⟨p,parsed,?_⟩
      intro M s ne
      rw [Bool.and_eq_true] at accepted
      exact replay_sound accepted.2
  · contradiction

end Mettapedia.Languages.MeTTa.Relay.ClauseArticle.Cover
