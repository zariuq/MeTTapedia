module

public import Mettapedia.GSLT.Compilation.Correctness.DerivedPrefixCriterion

/-!
# Testing an immediate predecessor

There is only one possible last source event, and the receiving
prefix, if present, fixes the entire remaining block. No search
among subsets of the receiving events is needed.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.AuthoredStages.Derived.Prefixes

open Mettapedia.OSLF.MeTTaIL Syntax ReferenceStep
open Structural (Event)
open Mettapedia.GSLT.Control (Focus)
open Live (word substitutes)

variable {A B C : Stage} {f : State A → State B} {g : State B → State C}

local instance : DecidableEq Event := eventEq

variable (f : State A → State B) (p : History A) (q : History B) (xs ys : List Event)

def lastRow : Option (Row f) := do
  let e ← (authentic p.block.val).getLast?
  let b ← blockAt (f e.val.start) (f e.val.finish) ((authentic q.block.val).drop ys.length)
  return ⟨e,b⟩

def appendable : Bool :=
  match lastRow f p q ys with
  | none => false
  | some r => decide (word p.block.val = xs ++ [r.input.val]) &&
      decide (word q.block.val = ys ++ word r.output.val)

theorem found (r : Row f)
    (a : word p.block.val = xs ++ [r.input.val])
    (b : word q.block.val = ys ++ word r.output.val) :
    lastRow f p q ys = some r := by
  have final : (authentic p.block.val).getLast? = some r.input := by
    change (authentic p.block.val).map Subtype.val = _ at a
    have mapped := congrArg List.getLast? a
    rw [List.getLast?_map] at mapped
    cases elem : (authentic p.block.val).getLast? with
    | none => simp [elem] at mapped
    | some e =>
      rw [elem,Option.map_some] at mapped
      have eq : e.val = r.input.val := by simpa using mapped
      exact congrArg some (Subtype.ext eq)
  have cut := (block_iff ((authentic q.block.val).drop ys.length) r.output).mpr (by
    rw [List.map_drop]
    change _ = (word q.block.val).drop ys.length
    rw [b,List.drop_left])
  unfold lastRow
  simp only [final,Option.bind_eq_bind,Option.bind_some,cut]
  rfl

theorem appendable_iff : appendable f p q xs ys = true ↔ Extends f p q xs ys := by
  constructor
  · intro test
    unfold appendable at test
    split at test
    · contradiction
    · rename_i r h
      simp only [Bool.and_eq_true,decide_eq_true_eq] at test
      exact ⟨r,test⟩
  · rintro ⟨r,a,b⟩
    rw [appendable,found f p q xs ys r a b]
    simp only [Bool.and_eq_true,decide_eq_true_eq]
    exact ⟨a,b⟩

variable (t : Table A B)

def rowTest (f : State A → State B) (t : Table A B) (p : History A) (q : History B) : Bool :=
  endpoints f p q &&
    (appendable f p q [] [] || t.any fun z =>
      appendable f p q (word z.1.block.val) (word z.2.block.val))

def verify (f : State A → State B) (t : Table A B) : Bool :=
  t.all fun z => rowTest f t z.1 z.2

theorem verify_iff :
    verify f t = true ↔ Local (fun a b => (a,b) ∈ t) f := by
  simp only [verify,List.all_eq_true,Prod.forall,rowTest,Bool.and_eq_true,
    Bool.or_eq_true,List.any_eq_true,Prod.exists,appendable_iff,Local]

theorem agrees :
    verify f t = true ↔ (uncovered f t).isEmpty = true := by
  rw [verify_iff,local_iff,decides]
  exact (realizable_iff ..).symm

end Mettapedia.GSLT.Compilation.Correctness.AuthoredStages.Derived.Prefixes
