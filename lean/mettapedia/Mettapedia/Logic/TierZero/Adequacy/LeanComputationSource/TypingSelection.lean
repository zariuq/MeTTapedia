module

public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.TypingFields

/-!
# Recovering the receiver of a dependent projection

The field type is calculated at the left endpoint of the receiver
comparison. For a structural typing of the right endpoint, keep the
original receiver and the comparison to it. This permits replay of
the projection at either endpoint, including when a later field type
actually mentions an earlier projection.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource

open Mettapedia.Languages.Lean.Spec
open Revision (Theory Derives)
open _root_.Lean (Name DefinitionSafety)
open ProjectionWalk (Through earlier)

namespace TypeGeneration

variable {t : Theory} {U i : Nat} {s : DefinitionSafety} {Γ : List LocalDecl} {owner : Name}
    {S A x y : Expr}

inductive FieldAt (t : Theory) (U : Nat) (s : DefinitionSafety) (Γ : List LocalDecl)
    (owner : Name) (i : Nat) (e : Expr) : Expr → Expr → Prop
  | read {iu T np ni nn all ctor recFlag reflFlag risk cu ct nf unsafeFlag
      ls ps is A B ΔT lT v w} :
      t.allow Features.projections owner →
      t.visible.lookup owner = some (.inductInfo owner iu T np ni nn all [ctor] recFlag reflFlag risk) →
      t.visible.lookup ctor = some (.ctorInfo ctor cu ct owner 0 np nf unsafeFlag) →
      T.ArityForm iu (np + ni) ΔT lT →
      (T.arity? (np + ni) = none →
        Derives t U s Γ (T.instL ls) ((Expr.forallTel ΔT (.sort lT)).instL ls) (.sort v)) →
      (∃ ΔC C, ct = Expr.forallTel ΔC C ∧ ΔC.length = np + nf) →
      i < nf → List.length ps = np → List.length is = ni → List.length ls = iu →
      List.length ls = cu → (∀ l ∈ ls, l.WF U) → ct.LevelWF cu →
      Derives t U s Γ ((Expr.const owner ls).appN (ps ++ is))
        ((Expr.const owner ls).appN (ps ++ is)) (.sort (lT.inst ls)) →
      Through (earlier np (Tested t U s Γ (lT.inst ls))) 0 (ct.instL ls)
        (ps ++ (List.range i).map (fun j => Expr.proj owner j e)) (.forallE A B) →
      Derives t U s Γ A A (.sort w) → t.fieldGuard (lT.inst ls) w →
      FieldAt t U s Γ owner i e ((Expr.const owner ls).appN (ps ++ is)) A

def Selection (t : Theory) (U : Nat) (s : DefinitionSafety) (Γ : List LocalDecl)
    (owner : Name) (i : Nat) (x S A : Expr) :=
  ∃ e, FieldAt t U s Γ owner i e S A ∧ Derives t U s Γ e x S

theorem FieldAt.project (pick : FieldAt t U s Γ owner i x S A) (obj : Derives t U s Γ x y S) :
    Derives t U s Γ (.proj owner i x) (.proj owner i y) A := by
  cases pick with
  | @read _ _ n _ _ _ _ _ _ _ _ _ _ _ _ ps _ _ _ _ _ _ _
      grant name ctor arity converted shape inside np ni size levels wf scope kind walk typed guard =>
    obtain ⟨_,_,rfl,len⟩ := shape
    obtain ⟨ts,ds,bs,count,doms,bodies,start,head,next,prior,stop⟩ := walk.entries
    have length : (ps ++ (List.range i).map fun j => Expr.proj owner j x).length = n + i := by
      rw [List.length_append,List.length_map,List.length_range,np]
    rw [length] at count doms bodies stop head next prior
    refine .projDF grant name ctor arity converted len inside np ni size levels wf scope kind obj count
      doms bodies start (fun j => head j.val j.isLt) (fun j => next j.val j.isLt) ?_ stop typed guard
    intro j valid check dependent
    have allowed := prior j.val j.isLt
    rw [Nat.zero_add] at allowed
    exact allowed valid dependent check

theorem Selection.inactive (pick : Selection t U s Γ owner i x S A) (quiet : ProjectionFree.Inactive t) :
    False := by
  obtain ⟨_,observed,_⟩ := pick
  cases observed with
  | read grant name => exact quiet name grant

theorem Selection.formed (pick : Selection t U s Γ owner i x S A) :
    RevisionProducts.Formed t s U Γ A := by
  obtain ⟨_,observed,_⟩ := pick
  cases observed with
  | read _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ typed => exact ⟨_,typed⟩

theorem Selection.subject (pick : Selection t U s Γ owner i x S A) : Derives t U s Γ x x S := by
  obtain ⟨_,_,pair⟩ := pick
  exact pair.symm.trans pair

theorem Selection.congruent (pick : Selection t U s Γ owner i x S A)
    (terms : Derives t U s Γ x y S) : Derives t U s Γ (.proj owner i x) (.proj owner i y) A := by
  obtain ⟨_,observed,pair⟩ := pick
  exact (observed.project pair).symm.trans (observed.project (pair.trans terms))

end TypeGeneration
end Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource
