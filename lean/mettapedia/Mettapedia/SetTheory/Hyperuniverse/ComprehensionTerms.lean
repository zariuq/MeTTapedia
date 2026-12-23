module

public import Mettapedia.SetTheory.Hyperuniverse.PositiveTests

/-!
# Closed material expressions with positive unary comprehension

Parameters of a comprehension may themselves have been constructed
by earlier comprehensions. They remain constant in the new argument.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.SetTheory.Hyperuniverse.PositiveTests

inductive Expression where
  | empty
  | pair (x y : Expression)
  | union (x : Expression)
  | collect (q : Query Expression)

mutual
noncomputable def value : Expression → N
  | .empty => emptySet
  | .pair x y => (pairing_holds (value x) (value y)).choose
  | .union x => (union_holds (value x)).choose
  | .collect q => setOfFormula (meaning q)
termination_by structural e => e

noncomputable def meaning : Query Expression → Pos 1
  | .all => .varEq 0 0
  | .self => .varMem 0 0
  | .equal p => .eqParam 0 (value p)
  | .inside p => .memParam 0 (value p)
  | .contains p => .paramMem (value p) 0
  | .both a b => .conj (meaning a) (meaning b)
  | .either a b => .disj (meaning a) (meaning b)
termination_by structural q => q
end

theorem meaning_eq (q : Query Expression) : meaning q = formula value q := by
  induction q <;> simp_all [meaning,formula]

theorem pair_iff (x y : Expression) (z : N) :
    member z (value (.pair x y)) ↔ z = value x ∨ z = value y := by
  rw [value]
  exact (pairing_holds (value x) (value y)).choose_spec z

theorem union_iff (x : Expression) (z : N) :
    member z (value (.union x)) ↔ ∃ y, member y (value x) ∧ member z y := by
  rw [value]
  exact (union_holds (value x)).choose_spec z

theorem collect_iff (q : Query Expression) (z : N) :
    member z (value (.collect q)) ↔ realize (formula value q) (fun _ => z) := by
  rw [value,meaning_eq,member_setOfFormula]

theorem collect_tests (q : Query Expression) (z : N) :
    member z (value (.collect q)) ↔ ∀ n, test value n z q := by
  rw [value,meaning_eq,all_tests]

/-- The extension is characterized by the four membership laws.
No choice of a particular compact-set construction occurs in them. -/
structure Interprets (f : Expression → N) : Prop where
  empty : ∀ z, ¬ member z (f .empty)
  pair : ∀ x y z, member z (f (.pair x y)) ↔ z = f x ∨ z = f y
  union : ∀ x z, member z (f (.union x)) ↔ ∃ y, member y (f x) ∧ member z y
  collect : ∀ q z, member z (f (.collect q)) ↔ realize (formula f q) (fun _ => z)

theorem interprets : Interprets value :=
  ⟨by rw [value]; exact member_empty, pair_iff, union_iff, collect_iff⟩

theorem Interprets.unique {f : Expression → N} (h : Interprets f) : f = value := by
  funext t
  induction t using Expression.rec (motive_2 := fun q => formula f q = formula value q) with
  | empty => exact member_ext _ _ fun z => iff_of_false (h.empty z) (interprets.empty z)
  | pair a b ha hb => exact member_ext _ _ fun z => by rw [h.pair,pair_iff,ha,hb]
  | union a ha => exact member_ext _ _ fun z => by rw [h.union,union_iff,ha]
  | collect q hq => exact member_ext _ _ fun z => by rw [h.collect,collect_iff,hq]
  | all | self => rfl
  | equal a ha | inside a ha | contains a ha => simp [formula,ha]
  | both _ _ ha hb | either _ _ ha hb => simp [formula,ha,hb]

theorem uniquely_interpreted : ∃! f, Interprets f :=
  ⟨value,interprets,fun _ h => h.unique⟩

theorem universal : value (.collect .all) = univSet := by
  apply member_ext
  intro z
  simp [collect_iff,formula,realize,member_univ]

theorem universal_member : member (value (.collect .all)) (value (.collect .all)) := by
  rw [universal]; exact member_univ_self

theorem no_russell : ¬ ∃ p, ∀ z, member z (value p) ↔ ¬ member z z := by
  rintro ⟨p,h⟩
  exact iff_not_self (h (value p))

theorem same_value_different_expression :
    let a := Expression.collect .all
    let b := Expression.collect (.both .all .all)
    a ≠ b ∧ value a = value b := by
  dsimp only
  constructor
  · intro eq
    cases eq
  apply member_ext
  intro z
  simp [collect_iff,formula,realize]

end Mettapedia.SetTheory.Hyperuniverse.PositiveTests
