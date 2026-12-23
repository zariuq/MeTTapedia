module

public import Mettapedia.GSLT.Compilation.Correctness.CertifiedProvider

/-!
# All readings of a bounded inference question

An offer lists possible assignments per authored declaration. The bound
counts nesting in the inference proof. Siblings choose independently,
even if they ask exactly the same question. The enumeration retains a
separate hypothesis occurrence for each hit in the caller's telescope.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.CertifiedStages.Inference.Family

open Mettapedia.GSLT.LanguageDef.ModuleSource.Judgments.Meaning (slots Instance)
open Mettapedia.TypeTheory.TelescopeJudgment (Var)

abbrev Offers := Nat → List Values

variable (f : Family) (offers : Offers)

def Eligible : Nat → Receipt → Prop
  | 0,_ => False
  | _+1,.hyp _ => True
  | n+1,.rule i args kids => args ∈ offers i ∧ ∀ d ∈ kids, Eligible n d

def expand (q : f.Question) (i : Fin f.rules.length)
    (inst : Instance f.object f.headers (f.rules.get i) q.concl) : List f.Question :=
  List.ofFn fun j : Fin (slots (f.rules.get i)).length => f.system.hypothesis (judgment := q) (.inr ⟨i,inst⟩) j

def branch (sub : f.Question → List Receipt) (q : f.Question)
    (i : Nat) (args : Values) : List (List Receipt) :=
  if h : i < f.rules.length then
    match f.activate q ⟨i,h⟩ args with
    | none => []
    | some inst => (f.expand q ⟨i,h⟩ inst).mapM sub
  else []

def search : Nat → f.Question → List Receipt
  | 0,_ => []
  | n+1,q =>
    let locals := ((List.range q.hyps.length).filter fun i =>
      (variableAt (α := f.J) q.concl q.hyps i).isSome).map Receipt.hyp
    locals ++ (List.range f.rules.length).flatMap fun i =>
      (offers i).flatMap fun vs =>
        (f.branch (search n) q i vs).map (Receipt.rule i vs)

theorem forest_iff {n : Nat} (ih : ∀ q p, p ∈ f.search offers n q ↔
    Eligible offers n p ∧ (f.replay q p).isSome) (qs : List f.Question) (ds : List Receipt) :
    ds ∈ qs.mapM (f.search offers n) ↔
      (∀ d ∈ ds, Eligible offers n d) ∧ (f.forest qs ds).isSome := by
  induction qs generalizing ds with
  | nil => cases ds <;> simp [forest]
  | cons q qs rest =>
    cases ds with
    | nil => simp [List.mapM_cons,forest]
    | cons d ds =>
      simp only [List.mapM_cons,bind,pure,List.mem_flatMap,List.mem_singleton,
        List.cons.injEq,List.forall_mem_cons,forest,ih,rest]
      cases h : f.replay q d <;> cases k : f.forest qs ds <;>
        simp [h,k]

theorem variable_bound {α : Type} [DecidableEq α] {j : α} {xs : List α} {n : Nat}
    (seen : (variableAt j xs n).isSome) : n < xs.length := by
  induction xs generalizing n with
  | nil => contradiction
  | cons x xs ih =>
    cases n with
    | zero => exact Nat.zero_lt_succ _
    | succ n =>
      rw [variableAt,Option.isSome_map] at seen
      exact Nat.succ_lt_succ (ih seen)

private theorem isSome_after {A B : Type} (x : Option A) (fn : A → B) :
    (x.bind fun a => some (fn a)).isSome = x.isSome := by
  cases x <;> rfl

theorem branch_iff {n : Nat} (ih : ∀ q p, p ∈ f.search offers n q ↔
    Eligible offers n p ∧ (f.replay q p).isSome)
    (q : f.Question) (i : Nat) (args : Values) (ds : List Receipt) :
    i < f.rules.length ∧ ds ∈ f.branch (f.search offers n) q i args ↔
      (∀ d ∈ ds, Eligible offers n d) ∧ (f.replay q (.rule i args ds)).isSome := by
  rw [branch,replay]
  by_cases h : i < f.rules.length
  · rw [dite_eq_left h,dite_eq_left h]
    cases hit : f.activate q ⟨i,h⟩ args with
    | none => simp [hit]
    | some inst =>
      simp only [h,true_and,Option.bind_eq_bind,Option.bind_some,hit,forest_iff f offers ih]
      simp only [Option.pure_def,isSome_after]
      rfl
  · simp [h]

theorem search_iff (n : Nat) (q : f.Question) (p : Receipt) :
    p ∈ f.search offers n q ↔ Eligible offers n p ∧ (f.replay q p).isSome := by
  induction n generalizing q p with
  | zero => simp [search,Eligible]
  | succ n ih =>
    cases p with
    | hyp i =>
      simp only [search,List.mem_append,List.mem_map,List.mem_filter,List.mem_range,
        List.mem_flatMap,Receipt.hyp.injEq,reduceCtorEq,Eligible,true_and,replay]
      simp only [Option.bind_eq_bind,Option.pure_def,isSome_after]
      simp
      exact variable_bound
    | rule i args ds =>
      rw [search]
      simp only [List.mem_append,List.mem_map,List.mem_filter,List.mem_range,List.mem_flatMap,
        reduceCtorEq,Receipt.rule.injEq,Eligible]
      rw [and_assoc]
      exact Iff.trans (by simp; tauto) (and_congr_right (fun _ => f.branch_iff offers ih q i args ds))

end Mettapedia.GSLT.Compilation.Correctness.CertifiedStages.Inference.Family
