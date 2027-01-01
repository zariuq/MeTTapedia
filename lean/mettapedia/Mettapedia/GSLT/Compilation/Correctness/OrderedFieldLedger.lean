module

public import Mettapedia.GSLT.Compilation.Correctness.OrderedPortLifting

/-!
# Emitting ordered comparison certificates for a whole port image

Every field, including a constant or merely reordered field,
gets exactly one comparison. When a field duplicates an input the
individual occurrences lie inside that field's derivation. The
resulting list verifies against the actual expanded endpoint tuples.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.AuthoredStages.Derived.Ordered.Native.Copying.Fields

open Mettapedia.OSLF.MeTTaIL Syntax Match ReferenceStep
open Engine (RelationEnv)

open TypedConversion (Query Passage Columns Conversion)
open TypedConversion renaming Tree → Receipt
open TypedOccurrences (Sites)
open Receipts (index)
open ConversionReads (Ports)

open Converting (Request Ready)

open Converting (Proof Ledger check)
open Control.OperatorTemplates (slots)
open ContextSubstitution (substitute lift_zero)

namespace Scheme

variable {E : RelationEnv} {L : LanguageDef.Source} {n : Nat}
    (xs ys : List Pattern) (proofs : Supply)

def fieldProof (p : Template n) := transport (slots xs) (slots ys) proofs 0 p.body

def ledgerAt (j : Nat) : List (Template n) → Ledger
  | [] => []
  | field :: fields => (j,fieldProof xs ys proofs field) :: ledgerAt (j+1) fields

def ledger (scheme : Scheme) := ledgerAt xs ys proofs 0 scheme.fields

def demands (scheme : Scheme) := scheme.fields.flatMap fun p => uses 0 p.body

theorem ledger_length (ps : List (Template n)) (j : Nat) :
    (ledgerAt xs ys proofs j ps).length = ps.length := by
  induction ps generalizing j <;> simp [ledgerAt, *]

theorem at_position {ps : List (Template n)} {field : Template n} {i : Nat}
    (j : Nat) (atI : ps[i]? = some field) :
    (ledgerAt xs ys proofs j ps)[i]? = some (j+i,fieldProof xs ys proofs field) := by
  induction ps generalizing j i with
  | nil => contradiction
  | cons p ps ih =>
    cases i with
    | zero => obtain rfl := Option.some.inj atI;rfl
    | succ i =>
      rw [ledgerAt,List.getElem?_cons_succ,ih _ (i := i) atI,show j+1+i = j+i.succ by omega]

theorem verifiedAt (ps : List (Template n)) (j : Nat)
    (ok : Supplied (slots xs) (slots ys) proofs E L (ps.flatMap (fun p => uses 0 p.body))) :
    check E L j (((Scheme.mk n ps).render xs).zip ((Scheme.mk n ps).render ys))
      (ledgerAt xs ys proofs j ps) := by
  induction ps generalizing j with
  | nil => rfl
  | cons p ps ih =>
    rw [List.flatMap_cons] at ok
    obtain ⟨head,tail⟩ := split _ _ _ ok
    have valid := transported _ _ _ p.body 0 head
    rw [lift_zero,lift_zero] at valid
    have later := ih (j+1) tail
    change check E L j ((substitute (slots xs) p.body,substitute (slots ys) p.body) ::
      (((Scheme.mk n ps).render xs).zip ((Scheme.mk n ps).render ys)))
      ((j,fieldProof xs ys proofs p) :: ledgerAt xs ys proofs (j+1) ps) = true
    simp only [check,fieldProof,ite_true,valid,later,Bool.and_self]

theorem verified (scheme : Scheme)
    (ok : Supplied (slots xs) (slots ys) proofs E L scheme.demands) :
    check E L 0 ((scheme.render xs).zip (scheme.render ys)) (scheme.ledger xs ys proofs) :=
  verifiedAt xs ys proofs scheme.fields 0 ok

#print axioms at_position
#print axioms verified

end Scheme
end Mettapedia.GSLT.Compilation.Correctness.AuthoredStages.Derived.Ordered.Native.Copying.Fields
