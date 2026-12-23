module

public import Mettapedia.GSLT.LanguageDef.ModuleSource.FamilySyntax

/-! # Decidable equality of authored family expressions and their rows

Expressions contain lists of expressions. The comparison descends through
both constructors, preserving binder names and the order of every field.
-/

@[expose] public section
set_option autoImplicit false

namespace Mettapedia.GSLT.LanguageDef.ModuleSource.FamilySyntax
mutual

def rowValueEq (a b : Value) : Decidable (a = b) := by
  cases a <;> cases b <;> try exact isFalse Value.noConfusion
  all_goals try exact isTrue rfl
  all_goals
    simp only [Value.ref.injEq,Value.text.injEq,Value.nat.injEq,Value.port.injEq,
      Value.tuple.injEq,Value.node.injEq,Value.term.injEq,
      Value.abs.injEq,Value.each.injEq]
    first
    | infer_instance
    | exact rowValuesEq _ _
    | exact @instDecidableAnd _ _ (decEq _ _) (rowValuesEq _ _)
    | exact @instDecidableAnd _ _ (decEq _ _) (rowValueEq _ _)
termination_by structural a

def rowValuesEq : (a b : List Value) → Decidable (a = b)
  | [], [] => isTrue rfl
  | _::_, [] | [], _::_ => isFalse (fun h => nomatch h)
  | x::xs, y::ys =>
    let _ := rowValueEq x y
    let _ := rowValuesEq xs ys
    decidable_of_iff (x = y ∧ xs = ys) (by simp only [List.cons.injEq])
termination_by structural a _ => a

end

instance : DecidableEq Value := rowValueEq
deriving instance DecidableEq for Row
end Mettapedia.GSLT.LanguageDef.ModuleSource.FamilySyntax
