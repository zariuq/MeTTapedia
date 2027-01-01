module

public import Mettapedia.Languages.Lean.Spec.RecursorQuestions
public import Mettapedia.Languages.Lean.Spec.ExpressionComparison

/-!
# Comparing recursor types and computation rules at their input rows

For a type, expose parameters, motives, methods, indices and the major
argument. For a rule, expose the common prefix and then the constructor
fields. A method is selected by its position across all families. Its
arguments are the fields followed by the recursive calls.

A shortcut proves agreement with a particular constructed expression.
Formation, positivity, constructor order and permission to compute remain
separate premises of admission. Only a positive comparison may skip the
ordinary test. This also preserves the specific reason for any refusal.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.Lean.Spec.RecursorComparison

open Expr ConstructorEquation ConstructorOrder RecursorQuestions
open ExpressionComparison Mettapedia.Machines.SyntaxView

variable {X : Type}

/-- The method telescope precedes the indices. The final zero denotes
the major argument, distinct from every index. -/
def signature (d : InductDecl) (j : Nat) : Piece X :=
  let indices := RecursorProducts.movedIndices d j
  let n := indices.length
  let family := (RecursorProducts.base d j).liftN (d.ntypes + d.nminors)
  let major := RecursorProducts.applied n family
  let motive := Expr.bvar (1 + n + (d.nminors + (d.ntypes - 1 - j)))
  .products (outer d) (.products indices (.products [major]
    (.arguments motive (.bvar 0 :: (bvarsFrom 1 n).reverse))))

/-- Keep the method application in last-argument-first order. A field
under its own telescope contributes one function-valued hypothesis. -/
def rule (d : InductDecl) (m : Nat) (s : Slot) : Piece X :=
  let fields := s.ctor.fields
  let domains := liftTel (above d) 0 (fields.map fun f => d.toRec f.type)
  let fn := Expr.bvar (d.nminors - 1 - m + fields.length)
  let args := (FieldPrefix.calls d fields).reverse ++ (bvarsFrom 0 fields.length).reverse
  .functions (outer d) (.functions domains (.arguments fn args))

variable (a : Access ExpressionView.Layer Expr X)

theorem read_signature (d : InductDecl) (j : Nat) :
    read a (signature d j) = d.recType j := by
  rw [← type_of]
  simp only [signature, ExpressionComparison.read, answered, result, close, RecursorProducts.major,
    RecursorProducts.products, RecursorProducts.Target.body, RecursorProducts.final_application,
    List.reverse_cons, List.reverse_reverse, appN_append]
  rfl

theorem read_rule (d : InductDecl) (m : Nat) (s : Slot) :
    read a (rule d m s) = (answered d (.ruleOf m s)).rhs := by
  simp only [rule, ExpressionComparison.read, answered, result, remaining, close, body, method,
    RecursorProducts.applied, liftN_bvar, Nat.not_lt_zero, ite_false,
    List.reverse_append, List.reverse_reverse, appN_append]

variable {n : Nat} (rows : Rows ExpressionView.Layer n) (i : Fin n) (limit : Nat)

def agrees (p : Piece (Fin n)) :=
  (machine rows).agrees limit (.input i) p

theorem type_positive {d : InductDecl} {j : Nat}
    (pass : agrees rows i limit (signature d j) = true) :
    rows.decode ExpressionView.build i = d.recType j :=
  (probe rows pass).trans (read_signature _ _ _)

theorem rule_positive {d : InductDecl} {m : Nat} {s : Slot}
    (found : (table d)[m]? = some s)
    (pass : agrees rows i limit (rule d m s) = true) :
    ∃ eqn, d.iotaRules[m]? = some eqn ∧ rows.decode ExpressionView.build i = eqn.rhs :=
  ⟨_, rule_of found, (probe rows pass).trans (read_rule _ _ _ _)⟩

theorem rule_at_another_method {d : InductDecl} {m k : Nat} {s : Slot}
    (found : (table d)[m]? = some s) (inside : k < d.nminors) (different : m ≠ k)
    (wrong : rows.decode ExpressionView.build i = (d.iotaRule k s.family s.ctor).rhs) :
    agrees rows i limit (rule d m s) = false := by
  apply Bool.eq_false_iff.mpr
  intro pass
  have eq := (probe rows pass).trans (read_rule _ _ _ _)
  exact different_method found inside different (eq.symm.trans wrong)

/-- A miss can be caused by a resource bound. Keep the ordinary verdict,
including the information carried in a failure, in that case. -/
def decideWith {α : Type} (success : α) (ordinary : Expr → Expr → α)
    (p : Piece (Fin n)) : α :=
  if agrees rows i limit p then success
  else ordinary (rows.decode ExpressionView.build i) (read (rows.access ExpressionView.build) p)

theorem preserve {α : Type} (success : α) (ordinary : Expr → Expr → α)
    (equal : ∀ t, ordinary t t = success) (p : Piece (Fin n)) :
    decideWith rows i limit success ordinary p =
      ordinary (rows.decode ExpressionView.build i) (read (rows.access ExpressionView.build) p) := by
  rw [decideWith]
  split
  · next pass => rw [probe rows pass, equal]
  · rfl

theorem type_decision {α : Type} (success : α) (ordinary : Expr → Expr → α)
    (equal : ∀ t, ordinary t t = success) (d : InductDecl) (j : Nat) :
    decideWith rows i limit success ordinary (signature d j) =
      ordinary (rows.decode ExpressionView.build i) (d.recType j) := by
  rw [preserve rows i limit success ordinary equal, read_signature]

theorem rule_decision {α : Type} (success : α) (ordinary : Expr → Expr → α)
    (equal : ∀ t, ordinary t t = success) {d : InductDecl} {m : Nat} {s : Slot}
    (found : (table d)[m]? = some s) :
    ∃ eqn, d.iotaRules[m]? = some eqn ∧
      decideWith rows i limit success ordinary (rule d m s) =
        ordinary (rows.decode ExpressionView.build i) eqn.rhs := by
  refine ⟨_, rule_of found, ?_⟩
  rw [preserve rows i limit success ordinary equal, read_rule]

end Mettapedia.Languages.Lean.Spec.RecursorComparison
