module

public import Mettapedia.Languages.Lean.Spec.NestedSpellingRecordReadback

/-!
# Where an annotation may be consumed

A written function type in an argument prefix remains intact. Its
inner domain is visited separately when making a recursive hypothesis
or call. Removing a wrapper before reading a domain can change the
result even when the ordinary erased expressions are equal.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.Lean.Spec.Nested.Spelling.Record

open _root_.Lean (Name BinderInfo)

namespace Comparison

variable {m n : Option (Name × BinderInfo)} {c d : Option Name}
    {A B v w a b : Term} {f g : Bool} {x y : List (Name × Datum)}

theorem pi : (Term.forallE m A a).alpha = (Term.forallE n B b).alpha ↔
    A.alpha = B.alpha ∧ a.alpha = b.alpha := by
  simp [Term.alpha,Term.compareAs,retainLabel]

theorem lambda : (Term.lam m A a).alpha = (Term.lam n B b).alpha ↔
    A.alpha = B.alpha ∧ a.alpha = b.alpha := by
  simp [Term.alpha,Term.compareAs,retainLabel]

theorem letE : (Term.letE c f A v a).alpha = (Term.letE d g B w b).alpha ↔
    f = g ∧ A.alpha = B.alpha ∧ v.alpha = w.alpha ∧ a.alpha = b.alpha := by
  simp [Term.alpha,Term.compareAs,retainLabel]

theorem metadata : (Term.mdata x a).alpha = (Term.mdata y b).alpha ↔
    x = y ∧ a.alpha = b.alpha := by
  simp [Term.alpha,Term.compareAs]

theorem let_bit (n : Name) (A v b : Term) :
    (Term.letE (some n) true A v b).erase = (Term.letE none false A v b).erase ∧
    (Term.letE (some n) true A v b).alpha ≠ (Term.letE none false A v b).alpha :=
  ⟨rfl,fun equal => Bool.false_ne_true (letE.mp equal).1.symm⟩

end Comparison

namespace Annotation

def mark (n : Name) (t : Term) := Term.app (.const n [.succ .zero]) t
def both (t : Term) := mark ``outParam (mark ``semiOutParam t)
def token (n : Name) := Term.const n []
def function (n : Name) (B : Term) := Term.forallE none (mark ``outParam (token n)) B

theorem under_node (A : Term) : (Term.mdata [] (both A)).consume = .mdata [] (both A) := rfl
theorem inside (A : Term) : (both (.mdata [] A)).consume = .mdata [] A := rfl
theorem field (n : Name) (B : Term) : (both (function n B)).consume = function n B := rfl

theorem early_erasure (n : Name) :
    let a := Term.mdata [] (both (token n))
    let b := both (.mdata [] (token n))
    a.erase = b.erase ∧ a.consume.erase ≠ b.consume.erase ∧
      a.consume.erase ≠ a.erase.consumeTypeAnnotations := by
  exact ⟨rfl,nofun,nofun⟩

def firstDomain : Term → Option Term
  | .forallE _ A _ | .lam _ A _ => some A
  | _ => none

/-- An annotation on the domain of the function itself is retained
when the function becomes a field. -/
theorem as_field (p : Plan) (n : Name) (B : Term) :
    (p.localTypes [both (function n B)]).map firstDomain =
      [some (mark ``outParam (token n))] := rfl

/-- Both uses of the opened domain introduce a fresh local binder.
Copying the unconsumed parent domain there gives the wrong type or
the wrong lambda domain. -/
theorem recursive_domain (p : Plan) (j : Nat) (c : Constructor) (r : RecursiveField)
    (n : Name) (input : p.sites.hypotheses j c.name r.1 = [mark ``outParam (token n)])
    (call : Bool) :
    firstDomain (p.recursive j c call r) = some (token n) ∧
    firstDomain (p.recursive j c call r) ≠ some (mark ``outParam (token n)) := by
  unfold Plan.recursive
  rw [input]
  cases call <;> exact ⟨rfl,nofun⟩

theorem still_wrapped {d : InductDecl} {stored : Nat → List Term}
    {j : Nat} {C : Container} (copy : d.containerOf j = some C) {a : Term}
    (saved : stored j = [both a]) (ctor : Option Name) :
    applied d stored j 0 ctor [] =
      .app (.const (ctor.getD C.name) C.levels) (both a) := by
  have keep : (both a).liftN 0 = both a :=
    Term.ext (by rw [Term.erase_lift,Expr.liftN_zero]) (Term.marks_lift ..)
  simp only [applied,copy,saved,List.map_cons,List.map_nil,List.append_nil,Term.appN,keep]

theorem erased_prefix {d : InductDecl} {stored : Nat → List Term}
    {j : Nat} {C : Container} (copy : d.containerOf j = some C)
    (n : Name) (B : Term) (saved : stored j = [both (function n B)]) (ctor : Option Name) :
    (applied d stored j 0 ctor []).alpha ≠
      (Term.app (.const (ctor.getD C.name) C.levels) (function n B)).alpha := by
  rw [still_wrapped copy saved]
  nofun

end Annotation
end Mettapedia.Languages.Lean.Spec.Nested.Spelling.Record
