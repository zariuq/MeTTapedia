module

public import Mettapedia.GSLT.Compilation.Correctness.CertifiedBoundedSemantics

/-!
# A fixed external relation with a bounded numerical test

Only literal triples of the declared numerals are accepted. Each
successful request returns exactly its submitted tuple. The provider
performs bounded evaluation at the third numeral.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.CertifiedStages.Inference.Bounded

open Mettapedia.OSLF.MeTTaIL Syntax PatternCode
open EngineCoded (parts_computable)
open EngineCoded.Schematic (pattern)
open EngineCoded.Schematic.Uniform.Conversion (decide_eq_computable)
open Mettapedia.Computability CodeComputable
open Nat.Partrec (Code)
open ScopedSearch.Parameter (accept)

def zero := Pattern.apply "Zero" []
def succ (t : Pattern) := Pattern.apply "Succ" [t]

def numeral : Nat → Pattern
  | 0 => zero
  | n+1 => succ (numeral n)

theorem numeral_scoped (n : Nat) : (numeral n).isWellScopedAt 0 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp [numeral,succ,Pattern.isWellScopedAt,Pattern.isWellScopedListAt,ih]

theorem numeral_computable : CodeComputable numeral := by
  have more : CodeComputable₂ fun (_ : Nat) t => succ t :=
    CodeComputable'.apply (const "Succ") (list_cons snd list_nil)
  refine (CodeComputable.iterate CodeComputable.id (const zero) more).of_eq ?_
  intro n
  induction n with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply',ih]; rfl

def count (xs : List Nat) := if xs.length = 0 then 0 else xs.getD 0 0 + 1

def height (p : Pattern) : Nat :=
  count ((parts p).attach.map fun x => height x.val)
termination_by patternCode p
decreasing_by exact patternCode_lt_of_mem_parts x.property

theorem height_eq (p : Pattern) : height p = count ((parts p).map height) := by
  rw [height]
  simp

theorem height_numeral (n : Nat) : height (numeral n) = n := by
  induction n with
  | zero => rw [height_eq]; rfl
  | succ n ih =>
    rw [height_eq]
    change height (numeral n) + 1 = _
    rw [ih]

theorem height_computable : CodeComputable height := by
  let nested := fun (_ : Nat) (p : Pattern) => (parts p).map fun t => (0,t)
  have reads : CodeComputable₂ nested :=
    list_map (image := fun _ p => (0,p)) (parts_computable.comp snd) (pair (const 0) snd)
  have total : CodeComputable count := by
    refine (CodeComputable.ite (nat_eq (list_length CodeComputable.id) (const 0)) (const 0)
      (nat_add (list_getD 0 CodeComputable.id (const 0)) (const 1))).of_eq ?_
    intro z
    simp only [count,decide_eq_true_eq]
  have recurse : CodeComputable₂ fun (_ : Nat) p => height p := by
    refine CodeComputable'.structural (calls := nested) (combine := fun _ _ => count) ?_ ?_ reads
      (total.comp (snd.comp snd))
    · intro k p
      simp only [nested,List.map_map]
      exact height_eq p
    · intro k p t h
      obtain ⟨x,occurs,rfl⟩ := List.mem_map.mp h
      exact patternCode_lt_of_mem_parts occurs
  exact recurse.comp (pair (const 0) CodeComputable.id)

def evaluate (p : Nat) (k : Nat) : Bool :=
  ((Denumerable.ofNat Code p.unpair.1).evaln k p.unpair.2).isSome

theorem evaluate_computable : CodeComputable₂ evaluate := by
  have split := Primrec.unpair.comp (Primrec.fst (α := Nat) (β := Nat))
  exact of_computable_test₂ (Primrec.option_isSome.comp
    (Code.primrec_evaln.comp
      ((Primrec.snd.pair ((Primrec.ofNat Code).comp (Primrec.fst.comp split))).pair
        (Primrec.snd.comp split)))).to_comp

def field (i : Nat) (p : Pattern) := height ((parts p).getD i zero)

theorem field_computable (i : Nat) : CodeComputable (field i) :=
  height_computable.comp (list_getD zero parts_computable (const i))

def accepts (p : Pattern) : Bool :=
  let c := field 0 p
  let x := field 1 p
  let k := field 2 p
  decide (p = triple (numeral c) (numeral x) (numeral k)) && evaluate (Nat.pair c x) k

theorem accepts_computable : CodeComputable accepts := by
  have c := field_computable 0
  have x := field_computable 1
  have k := field_computable 2
  have goal : CodeComputable fun p =>
      triple (numeral (field 0 p)) (numeral (field 1 p)) (numeral (field 2 p)) :=
    CodeComputable'.apply (const "Triple")
      (list_cons (numeral_computable.comp c) (list_cons (numeral_computable.comp x)
        (list_cons (numeral_computable.comp k) list_nil)))
  exact CodeComputable.and (decide_eq_computable pattern CodeComputable.id goal)
    (evaluate_computable.comp (pair ((of_computable₂ Primrec₂.natPair.to_comp).comp (pair c x)) k))

theorem tuples : CodeComputable₂ (accept accepts).tuples :=
  SchematicEnumeration.accept_tuples_computable accepts accepts_computable

theorem fields (c x : Nat) (t : Pattern) :
    accepts (triple (numeral c) (numeral x) t) ↔
      t = numeral (height t) ∧ ((Denumerable.ofNat Code c).evaln (height t) x).isSome := by
  unfold accepts
  change decide (triple (numeral c) (numeral x) t =
    triple (numeral (height (numeral c))) (numeral (height (numeral x))) (numeral (height t))) &&
    evaluate (Nat.pair (height (numeral c)) (height (numeral x))) (height t) ↔ _
  simp [height_numeral,triple,evaluate]

theorem valid (c x k : Nat) :
    Valid accepts (numeral c) (numeral x) (numeral k) ↔
      ((Denumerable.ofNat Code c).evaln k x).isSome := by
  simp only [Valid,closed,numeral_scoped,fields,height_numeral,true_and]

end Mettapedia.GSLT.Compilation.Correctness.CertifiedStages.Inference.Bounded
