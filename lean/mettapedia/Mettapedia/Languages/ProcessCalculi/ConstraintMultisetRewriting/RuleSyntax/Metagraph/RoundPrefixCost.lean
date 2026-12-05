module

public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.RoundPrefixWork

/-! # Break-even for one prepared index over a workload of prefix probes
Price each surviving occurrence's exact test independently. Scanning
and probing may also have different non-matching costs. The savings are
derived from the omitted occurrences, not assumed from measured totals.
This accounting is conditional on the supplied cost units; it is not an
instruction bound for a C implementation. -/

@[expose] public section
namespace Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.RoundPrefixCost
open RoundPrefixView
variable {I A : Type} [DecidableEq I] {n : Nat}

structure Probe (I A : Type) (n : Nat) where
  prefixState : Delta I A
  wanted : Option (Fin n)
  occurrencePrice : I × A → Nat
  madePrice : A → Nat
  scanOverhead : Nat
  indexOverhead : Nat

def madeCost (p : Probe I A n) := (p.prefixState.made.map p.madePrice).sum

def fullMatch (base : Entries I A) (p : Probe I A n) :=
  ((keep p.prefixState.gone base).map p.occurrencePrice).sum + madeCost p

def indexMatch (base : Entries I A) (table : Array (List (I × A))) (p : Probe I A n) :=
  match p.wanted with
  | none => fullMatch base p
  | some k =>
    ((keep p.prefixState.gone (bucket table (k.val+1) ++ bucket table 0)).map p.occurrencePrice).sum + madeCost p

def savedMatch (key : A → Option (Fin n)) (base : Entries I A) (p : Probe I A n) :=
  match p.wanted with
  | none => 0
  | some k =>
    (((keep p.prefixState.gone base).filter
      (fun x => slot key x != 0 && slot key x != k.val+1)).map p.occurrencePrice).sum

theorem partition (key : A → Option (Fin n)) (base : Entries I A) (p : Probe I A n) :
    indexMatch base (prepare key base) p + savedMatch key base p = fullMatch base p := by
  cases h : p.wanted with
  | none => simp [indexMatch,savedMatch,h]
  | some k =>
    simp only [indexMatch,savedMatch,h,fullMatch]
    rw [bucket_exact key base ⟨k.val+1,by omega⟩,bucket_exact key base ⟨0,by omega⟩]
    simp only [keep,List.filter_append,List.map_append,List.sum_append]
    induction base with
    | nil => simp
    | cons x xs ih =>
      by_cases erased : x.1 ∈ p.prefixState.gone <;> by_cases zero : slot key x = 0 <;> by_cases asked : slot key x = k.val+1 <;>
        simp_all <;> omega

def scanTotal (base : Entries I A) (work : List (Probe I A n)) := (work.map fun p => fullMatch base p + p.scanOverhead).sum
def indexTotal (base : Entries I A) (table : Array (List (I × A))) (setup : Nat) (work : List (Probe I A n)) :=
  setup + (work.map fun p => indexMatch base table p + p.indexOverhead).sum

theorem break_even (key : A → Option (Fin n)) (base : Entries I A) (setup : Nat) (work : List (Probe I A n)) :
    indexTotal base (prepare key base) setup work ≤ scanTotal base work ↔
      setup + (work.map Probe.indexOverhead).sum ≤
        (work.map (savedMatch key base)).sum + (work.map Probe.scanOverhead).sum := by
  have total : (work.map (fullMatch base)).sum =
      (work.map (indexMatch base (prepare key base))).sum + (work.map (savedMatch key base)).sum := by
    induction work with
    | nil => rfl
    | cons p ps ih => simp only [List.map_cons,List.sum_cons]; have := partition key base p; omega
  have sumPair (f g : Probe I A n → Nat) :
      (work.map fun p => f p + g p).sum = (work.map f).sum + (work.map g).sum := by
    clear total
    induction work with
    | nil => rfl
    | cons p ps ih => simp only [List.map_cons,List.sum_cons]; omega
  unfold indexTotal scanTotal
  rw [sumPair,sumPair,total]; omega

/-- Two distinct demands can amortize a shared index without a repeated
answer. A cheaper single query on the same entry does not pay for setup. -/
theorem examples :
    let key (x : Nat) : Option (Fin 2) := some ⟨x%2, Nat.mod_lt _ (by decide)⟩
    let base : Entries Nat Nat := [(0,0),(1,1),(2,3)]
    let priced (k : Fin 2) : Probe Nat Nat 2 := ⟨empty,some k,fun x => if x.1 = 2 then 8 else 1,fun _ => 1,0,1⟩
    indexTotal base (prepare key base) 5 [priced 0,priced 1] = 17 ∧
    scanTotal base [priced 0,priced 1] = 20 ∧
    indexTotal base (prepare key base) 5 [priced 1] = 15 ∧ scanTotal base [priced 1] = 10 := by decide_cbv

end Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.RoundPrefixCost
