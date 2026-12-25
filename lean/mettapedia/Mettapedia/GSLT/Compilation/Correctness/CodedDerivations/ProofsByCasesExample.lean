module

public import Mettapedia.GSLT.Compilation.Correctness.CodedDerivations.ProofTexts
public meta import Mettapedia.GSLT.Compilation.Correctness.CodedDerivations.ProofTexts
public import Mettapedia.GSLT.Compilation.Correctness.CodedDerivations.StoredProofs
public import Mettapedia.Tools.KernelReflexivity

/-!
# Proofs by cases and by induction: an example

Numbers are made from `zero` by `next`. Three judgments about them hold by five inferences.

* `even(zero)`. From `odd(n)` follows `even(next(n))`, and from `even(n)` follows `odd(next(n))`.
* `sum(zero, m, m)`. From `sum(n, m, k)` follows `sum(next(n), m, next(k))`.

Two clauses are proved here (`clauses_valid`).

* `EvenBefore`: from `even(next(next(n)))` follows `even(n)`. No inference leads from a larger number to a smaller one.
  The proof looks at the inferences by which the premise can hold.
* `SumNextSecond`: from `sum(n, m, k)` follows `sum(n, next(m), next(k))`. The proof is an induction.

`careless_fails`: that `even(n)` follows from `even(next(n))` is false.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.CodedDerivations.ProofsByCasesExample

open Mettapedia.GSLT.LanguageDef.SignatureIndexedABT.Scheme (fill)
open CodedWorlds (Valid)

/-! ## Numbers and judgments -/

/-- The sort of the numbers. -/
def number : SortCode := .former 0 []

/-- The operations are `zero` and `next`, and the judgments are `even`, `odd`, `sum` and `never`. -/
def arity : HeadCode → Option (List Arity × SortCode)
  | .operation 0 [] => some ([], number)
  | .operation 1 [] => some ([([], number)], number)
  | .judgment 0 [] | .judgment 1 [] | .judgment 3 [] => some ([([], number)], stated)
  | .judgment 2 [] => some ([([], number), ([], number), ([], number)], stated)
  | _ => none

/-- The unknown `n`. -/
def unknown (n : Nat) : SchemeTree := .node (.inr n) .nil
def zero : SchemeTree := .node (.inl (.operation 0 [])) .nil
def next (t : SchemeTree) : SchemeTree := .node (.inl (.operation 1 [])) (.cons 0 t .nil)
def even (t : SchemeTree) : SchemeTree := .node (.inl (.judgment 0 [])) (.cons 0 t .nil)
def odd (t : SchemeTree) : SchemeTree := .node (.inl (.judgment 1 [])) (.cons 0 t .nil)
def sum (a b c : SchemeTree) : SchemeTree :=
  .node (.inl (.judgment 2 [])) (.cons 0 a (.cons 0 b (.cons 0 c .nil)))
/-- A judgment that no inference concludes. -/
def never (t : SchemeTree) : SchemeTree := .node (.inl (.judgment 3 [])) (.cons 0 t .nil)

/-- A clause with some unknown numbers. -/
def clause (unknowns : Nat) (premises : List SchemeTree) (conclusion : SchemeTree) : InferenceCode :=
  ⟨0, List.replicate unknowns ([], number), premises.map plainPremise, conclusion⟩

/-- **The inferences by which the judgments hold.** -/
def meanings : List InferenceCode := [
  clause 0 [] (even zero),
  clause 1 [odd (unknown 0)] (even (next (unknown 0))),
  clause 1 [even (unknown 0)] (odd (next (unknown 0))),
  clause 1 [] (sum zero (unknown 0) (unknown 0)),
  clause 3 [sum (unknown 0) (unknown 1) (unknown 2)] (sum (next (unknown 0)) (unknown 1) (next (unknown 2)))]

/-- The inferences and the clauses that are proved. The last two are used for `careless_fails`. -/
def clauses : List InferenceCode := meanings ++ [
  clause 1 [even (next (next (unknown 0)))] (even (unknown 0)),
  clause 3 [sum (unknown 0) (unknown 1) (unknown 2)] (sum (unknown 0) (next (unknown 1)) (next (unknown 2))),
  clause 0 [] (even (next (next zero))),
  clause 0 [even (next zero)] (never zero)]

/-- What a proof may use: there is no logic, and the judgments hold by their inferences. -/
def reasoning : Reasoning where
  arity := arity
  kinds := ⟨fun _ => false, fun _ => true, fun _ => false, fun _ => false, fun _ => false, fun _ _ => false⟩
  logic := []
  layers := ⟨meanings, fun i => bif Nat.blt i 4 then 1 else 0, 1⟩
  text i := Nat.blt i 4
  fuel := 20

theorem reasoning_right : reasoning.Right where
  fits := by kernel_reflexivity
  apart _ own := (Bool.false_ne_true own).elim
  sorted _ none := (List.not_mem_nil none).elim
  consists _ none := (List.not_mem_nil none).elim
  textual := by kernel_reflexivity
  ranked i is := by
    change (bif Nat.blt i 4 then 1 else 0) ≠ 0
    rw [show Nat.blt i 4 = true from is]
    exact Nat.one_ne_zero

/-! ## The proofs -/

/-- **The proofs of the clauses**, as texts. In the second one, `#2` is the hypothesis of the induction. It is about any
three numbers for the unknowns of the clause, and here it does not depend on them. -/
def proofs : List (Nat × Reasoning.Proof) :=
  proofs% (ProofTexts.subject reasoning ["zero", "next"] ["even", "odd", "sum", "never"]
    ["EvenZero", "EvenNext", "OddNext", "SumZero", "SumNext", "EvenBefore", "SumNextSecond", "EvenTwo", "OneNever"]
    clauses) from ["
EvenBefore: (cases 0 (cases 1 #2))
SumNextSecond: (induction 0 SumZero (SumNext (#2 0= 0 1= 0 2= 0)))
EvenTwo: (EvenNext (OddNext EvenZero))
OneNever: (cases 0 (cases 1))
"]

theorem proofs_right : ∀ e ∈ proofs, reasoning.shows clauses id e = true :=
  List.all_eq_true.mp (by kernel_reflexivity : proofs.all (reasoning.shows clauses id) = true)

/-! ## A world -/

/-- One world without variables. -/
def world : CodedWorlds where
  arity := arity
  World := Unit
  context _ := []
  Later _ _ _ := True
  here _ := trivial
  after _ _ := trivial
  sorted _ _ _ none := nomatch none

/-- Without a logic nothing holds before the inferences. -/
def ground : Ground world arity reasoning.kinds [] where
  Holds _ _ := False
  kept _ _ no := no
  arity _ _ found := found
  valid _ none := (List.not_mem_nil none).elim
  State _ := False
  states no := no.elim
  owned _ _ _ _ no := no.elim
  inverted _ _ _ _ _ no := no.elim
  declared _ _ _ _ _ _ _ no := no.elim
  extended {w} _ _ _ _ qs hs sorts given := by
    match qs, hs with
    | [], [] => exact ⟨w, id, rfl, trivial, fun _ none => (List.not_mem_nil none).elim⟩
    | q :: _, _ => exact (Bool.false_ne_true (sorts q List.mem_cons_self)).elim
    | [], h :: _ => exact (Bool.false_ne_true (given h List.mem_cons_self).1).elim

/-- What holds by the inferences. -/
abbrev Holds : Unit → Tree → Prop := reasoning.layers.Holds (W := world) ground.Holds

/-- **All clauses are valid.** -/
theorem clauses_valid : ∀ c ∈ clauses, Valid (W := world) Holds c := by
  refine Reasoning.all_valid_of_entries (R := reasoning) ground reasoning_right (limit := id)
    (List.all_eq_true.mp (by kernel_reflexivity : clauses.all (·.sorted arity) = true)) (first := 5)
    (fun k c small there => ?_) (fun k _ => Nat.le_refl k) (by kernel_reflexivity) proofs_right
  refine Layers.valid reasoning_right.fits (?_ : c ∈ meanings)
  refine List.mem_of_getElem? (i := k) ?_
  rw [← there]
  exact (List.getElem?_append_left (l₁ := meanings) small).symm

/-! ## A clause that is not valid -/

/-- From `even(next(n))` would follow `even(n)`. -/
def careless : InferenceCode := clause 1 [even (next (unknown 0))] (even (unknown 0))

/-- The number 1. -/
def one : Tree := .node (.operation 1 []) (.cons 0 (.node (.operation 0 []) .nil) .nil)

theorem one_sorted : one.sorted arity [] number = true := by kernel_reflexivity

/-- **The careless clause is not valid**, so it has no proof. It fails for the number 1. -/
theorem careless_fails : ¬ Valid (W := world) Holds careless := by
  intro valid
  have kept : CodedWorlds.Kept (W := world) Holds := Layers.kept reasoning_right.fits ground.kept
  have none {us : List Arity} (is : us = []) (ρ : Nat → Tree) : world.Values us () ρ := by
    rintro n a there
    rw [is] at there
    exact nomatch there
  have two : Holds () (fill id (fun _ => one) 0 (even (next (unknown 0)))) :=
    clauses_valid (clause 0 [] (even (next (next zero)))) (by simp [clauses]) () (fun _ => one) (none rfl _)
      fun _ none => (List.not_mem_nil none).elim
  have first : Holds () (fill id (fun _ => one) 0 (even (unknown 0))) :=
    valid () (fun _ => one) (fun n a there => by
      obtain rfl : a = ([], number) := List.eq_of_mem_replicate (List.mem_of_getElem? there)
      exact one_sorted) fun p mem => by
        rw [List.mem_singleton.mp mem]
        exact (CodedWorlds.stands_plain (A := arity) (us := careless.unknowns) kept (by kernel_reflexivity)).mpr two
  have no : Holds () (fill id (fun _ => one) 0 (never zero)) :=
    clauses_valid (clause 0 [even (next zero)] (never zero)) (by simp [clauses]) () (fun _ => one) (none rfl _)
      fun p mem => by
        rw [List.mem_singleton.mp mem]
        exact (CodedWorlds.stands_plain (A := arity) (us := []) kept (by kernel_reflexivity)).mpr first
  obtain ⟨c, mem, concludes, _⟩ := ground.only_by_inference (L := reasoning.layers) reasoning_right.fits
    reasoning_right.apart (fun no => no) (i := 3) rfl (by decide) no
  have others : meanings.all (fun c => decide (judgmentOf c.conclusion ≠ some 3)) = true := by kernel_reflexivity
  exact of_decide_eq_true (List.all_eq_true.mp others c mem) concludes

end Mettapedia.GSLT.Compilation.Correctness.CodedDerivations.ProofsByCasesExample
