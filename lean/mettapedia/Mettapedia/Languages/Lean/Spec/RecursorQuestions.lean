module

public import Mettapedia.Languages.Lean.Spec.ConstructorOrder

/-!
# The two questions at the end of the method telescope

For a type, the recursor applied to the preceding arguments appears
on both sides. For a computation, the requested constructor fixes
the position of the method. The binders outside these two bodies
are the same.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.Lean.Spec.RecursorQuestions

open Expr InductDecl ConstructorOrder ConstructorEquation

def applied (d : InductDecl) (j n : Nat) : Expr :=
  (d.recConst j).appN (bvarsFrom 0 n)

theorem split (offset a b : Nat) :
    bvarsFrom offset (a+b) = bvarsFrom (offset+b) a ++ bvarsFrom offset b := by
  induction a with
  | zero => simp
  | succ a ih =>
    rw [show a+1+b = a+b+1 by omega,bvarsFrom_succ,ih,bvarsFrom_succ,List.cons_append,
      show offset+(a+b) = offset+b+a by omega]

theorem start (d : InductDecl) (j : Nat) : applied d j 0 = d.recConst j := rfl

theorem next (d : InductDecl) (j n : Nat) :
    RecursorProducts.fresh (applied d j n) = applied d j (n+1) := by
  rw [RecursorProducts.fresh,applied,applied,liftN_appN,RecursorProducts.shifted,
    FieldPrefix.newest_last,appN_append]
  rfl

theorem finish (d : InductDecl) (j : Nat) :
    applied d j (d.nparams + d.ntypes + d.nminors) = d.recHead 0 0 j := by
  rw [applied,split 0 _ d.nminors,split _ _ d.ntypes,recHead]

inductive Request
  | typeOf (j : Nat)
  | ruleOf (m : Nat) (s : Slot)

def Request.valid (d : InductDecl) : Request → Prop
  | .typeOf j => j < d.ntypes
  | .ruleOf m s => (table d)[m]? = some s

def result (d : InductDecl) : Request → Equation
  | .typeOf j => ⟨d.recUvars, d.recHead 0 0 j, d.recHead 0 0 j, RecursorProducts.major d j, false⟩
  | .ruleOf m s => remaining d m s.family s.ctor 0 s.ctor.fields

def answered (d : InductDecl) (r : Request) := close (outer d) (result d r)

theorem type_of (d : InductDecl) (j : Nat) :
    (answered d (.typeOf j)).type = d.recType j := by
  simp only [answered,close,outer,result,forallTel_append]
  exact RecursorProducts.recursor d j

theorem same_sides (d : InductDecl) (j : Nat) :
    (answered d (.typeOf j)).lhs = (answered d (.typeOf j)).rhs := by
  simp only [answered,close,result]

theorem rule_of {d : InductDecl} {m : Nat} {s : Slot} (found : (table d)[m]? = some s) :
    d.iotaRules[m]? = some (answered d (.ruleOf m s)) := by
  rw [ConstructorOrder.equation found,answered,result,close_rule]

theorem level_count (d : InductDecl) (r : Request) :
    (answered d r).uvars = d.recUvars := by
  cases r
  · simp only [answered,close,result]
  · rw [answered,result,close_rule]; rfl

theorem different_method {d : InductDecl} {m n : Nat} {s : Slot}
    (found : (table d)[m]? = some s) (other : n < d.nminors) (different : m ≠ n) :
    (answered d (.ruleOf m s)).rhs ≠ (d.iotaRule n s.family s.ctor).rhs := by
  have known := (List.getElem?_eq_some_iff.mp found).1
  rw [ConstructorOrder.length] at known
  rw [answered,result,close_rule]
  exact RecursorBinders.different_method known other different _ _


/-- Inserting the method telescope changes the positions outside the
indices. Each index can still refer to the ones preceding it. -/
theorem lift_products (is : List Expr) (e : Expr) (n k : Nat) :
    (forallTel is e).liftN n k =
      forallTel (liftTel n k is) (e.liftN n (k + is.length)) := by
  induction is generalizing k with
  | nil => rfl
  | cons i is ih =>
    rw [forallTel,liftN,liftTel,forallTel,ih,List.length_cons,show k+1+is.length = k+(is.length+1) by omega]

theorem lift_indices (d : InductDecl) (j : Nat) (u : Lean4Lean.VLevel) :
    (forallTel (RecursorProducts.indices d j) (.sort u)).liftN (above d) =
      forallTel (RecursorProducts.movedIndices d j) (.sort u) := by
  rw [lift_products]
  rfl


def ScopedAt (n : Nat) (q : Equation) :=
  q.lhs.ClosedN n ∧ q.rhs.ClosedN n ∧ q.type.ClosedN n

theorem body_scoped {d : InductDecl} (ok : d.Scoped) {r : Request} (valid : r.valid d) :
    ScopedAt (d.nparams + d.ntypes + d.nminors) (result d r) := by
  cases r with
  | ruleOf m s =>
    change (table d)[m]? = some s at valid
    have inside := (List.getElem?_eq_some_iff.mp valid).1
    rw [ConstructorOrder.length] at inside
    have slot := List.mem_of_getElem? (ConstructorOrder.located valid)
    rw [Nat.add_assoc]
    exact ConstructorEquation.in_scope ok slot inside
  | typeOf j =>
    have head : (d.recHead 0 0 j).ClosedN (d.nparams + d.ntypes + d.nminors) :=
      InductDecl.closedN_recHead (by omega)
    refine ⟨head,head,?_⟩
    have closed := ok.recType valid
    rw [← type_of,answered,close] at closed
    have inner := under_products _ _ _ closed
    rw [Nat.zero_add,number_outer,above,← Nat.add_assoc] at inner
    exact inner

theorem close_scoped {xs : List Expr} {n : Nat} {e : Equation}
    (tel : TelClosed n xs) (valid : ScopedAt (n+xs.length) e) :
    ScopedAt n (close xs e) :=
  ⟨tel.lamTel valid.1,tel.lamTel valid.2.1,tel.forallTel valid.2.2⟩

theorem after_motives {d : InductDecl} (ok : d.Scoped) {r : Request} (valid : r.valid d) :
    ScopedAt (d.nparams + d.ntypes) (close d.minors (result d r)) := by
  apply close_scoped ok.minors
  rw [minors_length]
  exact body_scoped ok valid

theorem after_parameters {d : InductDecl} (ok : d.Scoped) {r : Request} (valid : r.valid d) :
    ScopedAt d.nparams (close d.motives (close d.minors (result d r))) := by
  apply close_scoped ok.motives
  rw [motives_length]
  exact after_motives ok valid

theorem closed {d : InductDecl} (ok : d.Scoped) {r : Request} (valid : r.valid d) :
    ScopedAt 0 (answered d r) := by
  rw [answered,outer,← join,← join]
  have params : TelClosed 0 (d.params.map d.toRec) := ok.params.map InductDecl.closedN_toRec
  apply close_scoped params
  rw [List.length_map,Nat.zero_add]
  exact after_parameters ok valid

end Mettapedia.Languages.Lean.Spec.RecursorQuestions
