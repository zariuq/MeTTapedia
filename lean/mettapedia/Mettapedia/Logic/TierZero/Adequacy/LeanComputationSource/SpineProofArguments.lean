module

public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.SpineFields

/-!
# Reading constructor arguments of a proposition-valued record

The selected argument exists at its given ordinal. There is no need
to know how many arguments follow it. For each earlier field used by
the rest of the telescope, both the supplied value and the projection
are proofs of the same proposition. The resulting comparison keeps
the dependent telescope aligned at the next field.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource

open Mettapedia.Languages.Lean.Spec
open Revision (Theory)
open ProjectionWalk (Parameters)
open RecordEta (typeOf)
open Lean4Lean (VLevel)
open _root_.Lean (DefinitionSafety Name)

namespace TypedSpine

variable {t : Theory} {U i : Nat} {s : DefinitionSafety} {Γ : List LocalDecl} {x A : Expr}
    {xs : List Expr} {owner : Name} {ls : List VLevel}

open ProjectionWalk (Reads)
open TypedProjection (Row Allowed)
open Check (StructRec)

variable {r : StructRec} {ps is : List Expr} {v : Expr}

theorem field_supplied
    (row : Row t U s Γ owner r ls ps is)
    (agree : DeclaredDomains t U s Γ (.const r.ctorNm ls) (r.ctorTy.instL ls))
    (seen : Spine t U s Γ (typeOf r.ctorNm ls (ps ++ xs)))
    (inside : i < r.nF) (hit : (ps ++ xs)[r.nP+i]? = some v) :
    ∃ a b, Parameters (r.ctorTy.instL ls) ((ps ++ xs).take (r.nP+i)) (.forallE a b) ∧
      Revision.Derives t U s Γ v v a := by
  have fn := row.constructor
  rw [StructRec.ctorTy,Expr.instL_forallTel] at fn agree ⊢
  exact agree.supplied seen (by nofun) fn
    (by rw [List.length_map,row.length]; exact Nat.add_lt_add_left inside _) hit

theorem proof_value
    (row : Row t U s Γ owner r ls ps is) (grant : t.allow Features.projections owner)
    (guard : ¬ projStructNeverProp t.guard (r.lT.inst ls))
    (agree : DeclaredDomains t U s Γ (.const r.ctorNm ls) (r.ctorTy.instL ls))
    (seen : Spine t U s Γ ((typeOf r.ctorNm ls ps).appN xs))
    (obj : Revision.Derives t U s Γ ((typeOf r.ctorNm ls ps).appN xs)
      ((typeOf r.ctorNm ls ps).appN xs) (typeOf owner ls (ps ++ is)))
    (inside : i < r.nF) (hit : xs[i]? = some v)
    (selected : Reads (Allowed t U s Γ (r.lT.inst ls)) owner ((typeOf r.ctorNm ls ps).appN xs)
      ps i (r.ctorTy.instL ls) A) :
    Revision.Derives t U s Γ A A (.sort .zero) ∧ Revision.Derives t U s Γ v v A := by
  obtain ⟨C,head,steps⟩ := selected
  refine ⟨steps.authorized.proposition guard,?_⟩
  have whole : Spine t U s Γ (typeOf r.ctorNm ls (ps ++ xs)) := by
    rw [typeOf,Expr.appN_append]
    exact seen
  have front : Spine t U s Γ (typeOf r.ctorNm ls ps) := seen.initial
  have start := agree.walk (i := 0) front (by nofun) row.constructor head
  have pair := TypedProjection.apply_all row.constructor start
  have first : Aligned t U s Γ (.const r.ctorNm ls) (r.ctorTy.instL ls) (ps ++ xs) r.nP C := by
    rw [Aligned,← row.params,List.take_left]
    exact ⟨ps,C,head,head,pair,pair⟩
  have position : (ps ++ xs)[r.nP+i]? = some v := by
    rw [List.getElem?_append_right (by rw [row.params];omega),row.params,Nat.add_sub_cancel_left]
    exact hit
  obtain ⟨a,b,slot,typed⟩ := field_supplied row agree whole inside position
  refine Exists.elim (first.select steps ?_) fun _ reach => (reach.declared agree slot).cast typed
  intro j d b prior reach extend
  obtain ⟨length,_⟩ := List.getElem?_eq_some_iff.mp position
  have earlier : r.nP+j < (ps ++ xs).length := Nat.lt_trans (Nat.add_lt_add_left prior _) length
  have found : (ps ++ xs)[r.nP+j]? = some (ps ++ xs)[r.nP+j] := List.getElem?_eq_getElem earlier
  obtain ⟨_,_,atSlot,value⟩ := field_supplied row agree whole (Nat.lt_trans prior inside) found
  have change := reach.declared agree atSlot
  refine reach.further found atSlot change value ?_
  intro used
  have earlierField := extend used
  exact .proofIrrel (earlierField.authorized.proposition guard)
    (row.project grant (Nat.lt_trans prior inside) obj ⟨_,head,earlierField⟩) (change.cast value)

theorem proof_arguments {N : Type} {R : CoreReadback.Book N U}
    (row : Row R.theory U R.safety Γ owner r ls ps is)
    (grant : R.theory.allow Features.projections owner)
    (guard : ¬ projStructNeverProp R.theory.guard (r.lT.inst ls))
    (agree : DeclaredDomains R.theory U R.safety Γ (.const r.ctorNm ls) (r.ctorTy.instL ls))
    (seen : Spine R.theory U R.safety Γ x)
    (obj : Revision.Derives R.theory U R.safety Γ x x (typeOf owner ls (ps ++ is))) :
    ReadbackRecords.ProofArguments R Γ owner r ls ps x := by
  intro xs eq i v A inside hit selected
  subst x
  exact proof_value row grant guard agree seen obj inside hit selected

end TypedSpine
end Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource
