module

public import Mettapedia.GSLT.Compilation.Correctness.RuleExecution
public import Std.Data.HashSet.Lemmas

/-!
# An index for long readback certificates

Lines are still read in order with the original premise list. Only
membership of already established claims is indexed. The index need
not distinguish every pair of claims by its hash. Equality of claims
is the same decision used by the line interpreter.
-/

@[expose] public section
set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.RuleExecution.Indexed

open Mettapedia.Computability
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting

variable {C L : Type} [DecidableEq C] [Hashable C] (rules : Rules C L)

def scan : List (C × L) → Std.HashSet C → Option (Std.HashSet C)
  | [],s => some s
  | (x,l) :: ls,s => do
    let ps ← rules x l
    if ps.all s.contains then scan ls (s.insert x) else none

omit [Hashable C] in
/-- A missing line cannot be made up by a later conclusion, even
when that later conclusion is another occurrence of the same claim. -/
theorem length_le (ls : List (C × L)) (seen : List C) :
    (ls.foldl (acceptLine rules) seen).length ≤ seen.length + ls.length := by
  induction ls generalizing seen with
  | nil => simp
  | cons l ls ih =>
    rw [List.foldl_cons]
    apply Nat.le_trans (ih _)
    unfold acceptLine
    split
    · split <;> simp
      omega
    · simp

def Agrees (s : Std.HashSet C) (seen : List C) := ∀ c, c ∈ s ↔ c ∈ seen

theorem inserted {s : Std.HashSet C} {seen : List C} (agree : Agrees s seen) (x : C) :
    Agrees (s.insert x) (seen ++ [x]) := by
  intro c
  rw [Std.HashSet.mem_insert,agree c,List.mem_append,List.mem_singleton,beq_iff_eq]
  exact or_comm.trans (or_congr Iff.rfl eq_comm)

theorem exact_scan (ls : List (C × L)) (s : Std.HashSet C) (seen : List C) (agree : Agrees s seen) :
    let facts := ls.foldl (acceptLine rules) seen
    match scan rules ls s with
    | none => facts.length < seen.length + ls.length
    | some out => facts = seen ++ ls.map Prod.fst ∧ Agrees out facts := by
  induction ls generalizing s seen with
  | nil => simpa [scan] using agree
  | cons l ls ih =>
    obtain ⟨x,l⟩ := l
    have short := length_le rules ls seen
    cases h : rules x l with
    | none =>
      simp only [scan,h,bind,Option.bind_none,List.foldl_cons,acceptLine,List.length_cons]
      omega
    | some ps =>
      have same : ps.all s.contains = ps.all (seen.contains ·) := by
        apply Bool.eq_iff_iff.mpr
        simp only [List.all_eq_true,Std.HashSet.contains_iff_mem,List.contains_iff_mem,agree _]
      simp only [scan,acceptLine,h,List.foldl_cons,bind,Option.bind_some,same]
      by_cases good : ps.all (seen.contains ·) = true
      · simp only [ite_eq_left good]
        have next := ih (s.insert x) (seen ++ [x]) (inserted agree x)
        cases ht : scan rules ls (s.insert x) <;> rw [ht] at next
        · simp only [List.length_cons,List.length_append,List.length_nil] at next ⊢
          omega
        · simpa only [List.append_assoc,List.singleton_append,List.map_cons] using next
      · simp only [ite_eq_right good,List.length_cons]
        omega

variable (S : InferenceTheory.{0}) [DecidableEq S.Judgment] [Hashable S.Judgment]
  (read : Rules S.Judgment L)

def check (hs : List S.Judgment) (goal : S.Judgment) (ls : List (S.Judgment × Option L)) : Bool :=
  (scan (localRules S read hs) ls ∅).any (·.contains goal)

theorem check_eq (hs : List S.Judgment) (goal : S.Judgment) (ls : List (S.Judgment × Option L)) :
    check S read hs goal ls = accepts S read hs goal ls := by
  let R := localRules S read hs
  have law := exact_scan R ls ∅ [] (by intro c; simp)
  change (scan R ls ∅).any _ = (established R ls == ls.map Prod.fst && (established R ls).contains goal)
  cases h : scan R ls ∅ with
  | none =>
    have short : (established R ls).length < ls.length := by simpa [established,h] using law
    have diff : established R ls ≠ ls.map Prod.fst := by
      intro eq
      rw [eq,List.length_map] at short
      exact Nat.lt_irrefl _ short
    simp [diff]
  | some out =>
    have valid : established R ls = ls.map Prod.fst ∧ Agrees out (established R ls) := by
      simpa [established,h] using law
    apply Bool.eq_iff_iff.mpr
    simp [Std.HashSet.contains_iff_mem,valid.2 goal,valid.1]

#print axioms check_eq
end Mettapedia.GSLT.Compilation.Correctness.RuleExecution.Indexed
