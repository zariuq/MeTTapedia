module

public import Mettapedia.Languages.Lean.Spec.FieldPrefix
public import Mettapedia.Languages.Lean.Spec.RecursorBinders

/-!
# Preparing the three terms of a constructor equation

The surrounding block introduces parameters, motives and methods.
The constructor then introduces a dependent list of fields. The
computation equation closes the two endpoints by abstraction and
their type by dependent products in precisely the same order.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.Lean.Spec.ConstructorEquation

open Expr InductDecl

def close (xs : List Expr) (e : Equation) : Equation :=
  { e with lhs := lamTel xs e.lhs, rhs := lamTel xs e.rhs, type := forallTel xs e.type }

theorem join (xs ys : List Expr) (e : Equation) :
    close xs (close ys e) = close (xs ++ ys) e := by
  simp only [close,lamTel_append,forallTel_append]

def outer (d : InductDecl) := d.params.map d.toRec ++ d.motives ++ d.minors
def above (d : InductDecl) := d.ntypes + d.nminors

def method (d : InductDecl) (m n : Nat) :=
  RecursorProducts.applied n (.bvar (d.nminors - 1 - m))

theorem method_step (d : InductDecl) (m n : Nat) :
    RecursorProducts.fresh (method d m n) = method d m (n+1) := by
  unfold method RecursorProducts.fresh RecursorProducts.applied
  rw [liftN_appN,RecursorProducts.shifted,liftN_liftN_merge _ _ _ _ _ (by decide) (by omega)]
  rw [FieldPrefix.newest_last,appN_append]
  rfl

def body (d : InductDecl) (m j : Nat) (c : Constructor) : Equation :=
  let n := c.fields.length
  let fields := FieldPrefix.constructor d j c (above d) n
  let indices := FieldPrefix.returns d c (above d)
  let motive := Expr.bvar (n + d.nminors + (d.ntypes - 1 - j))
  { uvars := d.recUvars
    lhs := .app (appN (d.recHead n 0 j) indices) fields
    rhs := appN (method d m n) (FieldPrefix.calls d c.fields)
    type := .app (appN motive indices) fields }

def remaining (d : InductDecl) (m j : Nat) (c : Constructor) (n : Nat) (fs : List Field) :=
  close (liftTel (above d) n (fs.map fun f => d.toRec f.type)) (body d m j c)

theorem at_end (d : InductDecl) (m j : Nat) (c : Constructor) (n : Nat) :
    remaining d m j c n [] = body d m j c := by
  simp [remaining,close]

theorem prepend (a : Expr) (xs : List Expr) (e : Equation) :
    close (a :: xs) e = close [a] (close xs e) :=
  (join [a] xs e).symm

theorem next (d : InductDecl) (m j : Nat) (c : Constructor) (n : Nat)
    (f : Field) (fs : List Field) :
    remaining d m j c n (f :: fs) =
      close [((d.toRec f.type).liftN (above d) n)] (remaining d m j c (n+1) fs) := by
  exact prepend _ _ _

theorem close_rule (d : InductDecl) (m j : Nat) (c : Constructor) :
    close (outer d) (remaining d m j c 0 c.fields) = d.iotaRule m j c := by
  rw [remaining,join]
  change close (d.ruleBinders c) (body d m j c) = _
  have actual : FieldPrefix.constructor d j c (above d) c.fields.length = d.ruleCtorApp j c := by
    unfold FieldPrefix.constructor above InductDecl.ruleCtorApp
    rw [show c.fields.length + (d.ntypes+d.nminors) = c.fields.length+d.nminors+d.ntypes by omega]
  simp only [body,close,actual,method]
  rw [FieldPrefix.method_call d j m c]
  rfl

theorem wrong_method {d : InductDecl} {m n : Nat} (i : m < d.nminors) (j : n < d.nminors)
    (different : m ≠ n) (k : Nat) (c : Constructor) :
    (remaining d m k c 0 c.fields).rhs ≠ (remaining d n k c 0 c.fields).rhs := by
  have wrong := RecursorBinders.different_method i j different k c
  rw [← close_rule,← close_rule] at wrong
  exact fun eq => wrong (congrArg (lamTel (outer d)) eq)


theorem number_outer (d : InductDecl) : (outer d).length = d.nparams + above d := by
  simp only [outer,List.length_append,List.length_map,motives_length,minors_length,Nat.add_assoc]
  rfl

theorem under_lambdas (xs : List Expr) (e : Expr) (n : Nat)
    (bound : (lamTel xs e).ClosedN n) : e.ClosedN (n + xs.length) := by
  induction xs generalizing n with
  | nil => exact bound
  | cons a xs ih =>
    rw [lamTel,ClosedN] at bound
    rw [List.length_cons,show n + (xs.length + 1) = n+1+xs.length by omega]
    exact ih _ bound.2

theorem under_products (xs : List Expr) (e : Expr) (n : Nat)
    (bound : (forallTel xs e).ClosedN n) : e.ClosedN (n + xs.length) := by
  induction xs generalizing n with
  | nil => exact bound
  | cons a xs ih =>
    rw [forallTel,ClosedN] at bound
    rw [List.length_cons,show n + (xs.length + 1) = n+1+xs.length by omega]
    exact ih _ bound.2

theorem in_scope {d : InductDecl} (valid : d.Scoped) {m j : Nat} {c : Constructor}
    (ctor : (j,c) ∈ d.ctors) (known : m < d.nminors) :
    let q := remaining d m j c 0 c.fields
    q.lhs.ClosedN (d.nparams + above d) ∧ q.rhs.ClosedN (d.nparams + above d) ∧
      q.type.ClosedN (d.nparams + above d) := by
  have ready := valid.iotaRule ctor known
  rw [← close_rule] at ready
  have shifted : 0 + (outer d).length = d.nparams + above d := by rw [Nat.zero_add,number_outer]
  rw [← shifted]
  exact ⟨under_lambdas _ _ _ ready.1,under_lambdas _ _ _ ready.2.1,under_products _ _ _ ready.2.2⟩

theorem arity (d : InductDecl) (m j : Nat) (c : Constructor) :
    (remaining d m j c 0 c.fields).uvars = d.recUvars ∧
    (remaining d m j c 0 c.fields).isUnsafe = false := by
  simp only [remaining,close,body,and_self]

end Mettapedia.Languages.Lean.Spec.ConstructorEquation
