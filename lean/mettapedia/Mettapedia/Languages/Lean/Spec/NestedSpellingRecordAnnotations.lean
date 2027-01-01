module

public import Mettapedia.Languages.Lean.Spec.NestedSpellingRecordTel

/-!
# Annotations on a local domain

Constructing a local binder consumes kernel parameter annotations at
the head. It leaves annotations in the saved container prefix and
inside the binder's domain alone. Metadata can stop the operation.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.Lean.Spec.Nested.Spelling.Term

def consume : Term → Term
  | .app (.app (.const n ls) a) b =>
    if Expr.annotationArity n = 2 then consume a else .app (.app (.const n ls) a) b
  | .app (.const n ls) a =>
    if Expr.annotationArity n = 1 then consume a else .app (.const n ls) a
  | t => t

theorem compare_consume (v : Revision) (t : Term) :
    t.consume.compareAs v = (t.compareAs v).consume := by
  induction t using consume.induct
  case case1 n ls a b yes ih | case3 n ls a yes ih =>
    simp only [consume,yes,ite_true,compareAs,ih]
  case case2 n ls a b no | case4 n ls a no =>
    simp only [consume,no,ite_false,compareAs]
  case case5 t h g =>
    cases t <;> try rfl
    case app f a =>
      cases f <;> try rfl
      · exact (g _ _ _ rfl).elim
      case app k x =>
        cases k <;> try rfl
        exact (h _ _ _ _ rfl).elim

/-- The extra annotations visible after erasure account exactly for
the possible second peeling. -/
theorem consume_twice (t : Term) :
    t.consume.erase.consumeTypeAnnotations = t.erase.consumeTypeAnnotations := by
  induction t using consume.induct
  case case1 n ls a b yes ih | case3 n ls a yes ih =>
    rw [consume,ite_eq_left yes,ih]
    simp only [erase,Expr.consumeTypeAnnotations,yes,ite_true]
  case case2 n ls a b no | case4 n ls a no => rw [consume,ite_eq_right no]
  case case5 t h g => rw [consume.eq_3 t h g]

theorem consume_agrees (t : Term) :
    t.consume.erase = t.erase.consumeTypeAnnotations ↔
      t.consume.erase = t.consume.erase.consumeTypeAnnotations := by
  rw [consume_twice]

end Mettapedia.Languages.Lean.Spec.Nested.Spelling.Term
