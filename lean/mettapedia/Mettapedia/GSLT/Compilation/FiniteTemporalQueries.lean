module

public import Mettapedia.Logic.FutureLTL
public import Mettapedia.Logic.Relation.GeneralizedBuchi

/-! # Temporal queries on a finite GSLT transition graph

The product follows one object execution and one formula tableau at once.
All until obligations must recur in that same execution. The infinite-run
query and the query which stutters at a deadlock have distinct entry points.
-/


@[expose] public section

namespace Mettapedia.GSLT.Compilation.FiniteTemporalQueries

open Mettapedia.Logic.FutureLTL
open Mettapedia.Logic.Relation
variable {X P : Type} [DecidableEq X] [DecidableEq P]

def productStarts (start : Finset X) (f : Formula P) : Finset (X × State f) :=
  start.product (Finset.univ.filter fun q => initial f q = true)

def productNext (next : X → Finset X) (read : X → P → Bool) (f : Formula P) (s : X × State f) :
    Finset (X × State f) :=
  (next s.1).product (Finset.univ.filter fun t => edge read f s.2 s.1 t = true)

def May (next : X → Finset X) (start : Finset X) (read : X → P → Bool) (f : Formula P) : Prop :=
  ∃ path : Nat → X, path 0 ∈ start ∧ (∀ n, path (n+1) ∈ next (path n)) ∧ Holds read path f 0

def Must (next : X → Finset X) (start : Finset X) (read : X → P → Bool) (f : Formula P) : Prop :=
  ∀ path : Nat → X, path 0 ∈ start → (∀ n, path (n+1) ∈ next (path n)) → Holds read path f 0

omit [DecidableEq X] in
/-- Projection of a single accepting product path, retaining any additional
condition on its source history. -/
theorem product_paths (next : X → Finset X) (start : Finset X) (read : X → P → Bool) (f : Formula P)
    (history : (Nat → X) → Prop) :
    (∃ pq : Nat → X × State f, pq 0 ∈ productStarts start f ∧
      (∀ n, pq (n+1) ∈ productNext next read f (pq n)) ∧
      (∀ j N, ∃ t ≥ N, accepting f j (pq t).2 = true) ∧ history (fun n => (pq n).1)) ↔
    ∃ path : Nat → X, path 0 ∈ start ∧ (∀ n, path (n+1) ∈ next (path n)) ∧ Holds read path f 0 ∧ history path := by
  constructor
  · rintro ⟨pq,initialPair,step,recurs,h⟩
    have starts : (pq 0).1 ∈ start ∧ initial f (pq 0).2 = true := by simpa [productStarts] using initialPair
    have each (n : Nat) : (pq (n+1)).1 ∈ next (pq n).1 ∧
        edge read f (pq n).2 (pq n).1 (pq (n+1)).2 = true := by simpa [productNext] using step n
    exact ⟨fun n => (pq n).1,starts.1,fun n => (each n).1,
      (tableau_correct (read := read) (w := fun n => (pq n).1) f).mp
        ⟨fun n => (pq n).2,starts.2,fun n => (each n).2,recurs⟩,h⟩
  · rintro ⟨path,starts,step,yes,h⟩
    obtain ⟨q,first,each,often⟩ := (tableau_correct (read := read) (w := path) f).mpr yes
    refine ⟨fun n => (path n,q n),?_,?_,often,h⟩
    · simpa [productStarts] using And.intro starts first
    · exact fun n => by simpa [productNext] using And.intro (step n) (each n)

variable [Fintype X]

def may (next : X → Finset X) (start : Finset X) (read : X → P → Bool) (f : Formula P) : Bool :=
  GeneralizedBuchi.check (productNext next read f) (productStarts start f) (fun j s => accepting f j s.2)

def must (next : X → Finset X) (start : Finset X) (read : X → P → Bool) (f : Formula P) : Bool :=
  !may next start read (.neg f)

theorem may_iff (next : X → Finset X) (start : Finset X) (read : X → P → Bool) (f : Formula P) :
    may next start read f = true ↔ May next start read f := by
  rw [may,GeneralizedBuchi.check_iff]
  simpa only [GeneralizedBuchi.Accepts, May, Finset.mem_coe, and_true] using
    product_paths next start read f (fun _ => True)

theorem must_iff (next : X → Finset X) (start : Finset X) (read : X → P → Bool) (f : Formula P) :
    must next start read f = true ↔ Must next start read f := by
  constructor
  · intro verdict path starts edges
    by_contra absent
    have counter := (may_iff next start read (.neg f)).mpr ⟨path,starts,edges,absent⟩
    simp [must,counter] at verdict
  · intro all
    cases h : may next start read (.neg f) with
    | false => simp [must,h]
    | true =>
      obtain ⟨path,starts,edges,violated⟩ := (may_iff next start read (.neg f)).mp h
      exact (violated (all path starts edges)).elim

/-- A terminal state repeats forever under this common reading. -/
def stutter (next : X → Finset X) (x : X) : Finset X := if (next x).Nonempty then next x else {x}

namespace Controls
private def fork (x : Fin 3) : Finset (Fin 3) := if x = 0 then {1,2} else {x}
private def reads (x : Fin 3) (p : Bool) := if p then decide (x = 2) else decide (x = 1)

/-- Independent branches reach opposite colours. They cannot supply a
single run on which both colours recur infinitely often. -/
example : GeneralizedBuchi.check fork {0} (fun p x => reads x p) = false := by decide
example : let both := fun x : Bool => if x then ({false} : Finset _) else {true}
    GeneralizedBuchi.check both {false} (fun p x : Bool => decide (x = p)) = true := by decide
example : GeneralizedBuchi.check (fun _ : Unit => ∅) {()} (fun i : Empty => i.elim) = false := by decide

end Controls
end Mettapedia.GSLT.Compilation.FiniteTemporalQueries
