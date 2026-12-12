module

public import Mettapedia.GSLT.Control.FocusSortQualification
public import Mettapedia.GSLT.Control.DispatchControls

/-! # A sort can rule out a concrete ambiguity witness -/

@[expose] public section

set_option autoImplicit false
namespace Mettapedia.GSLT.Control.AuthoredEvaluation.Focus.SortControls
open DispatchControls (Op view signature Term a b)
open Declaration (FieldContext)

def tags : Declaration view := ⟨[.tagA,.tagB], fun _ => []⟩
def onlyA : Declaration view := ⟨[.tagA], fun _ => []⟩
def both : List FieldContext := [⟨0,[]⟩,⟨1,[]⟩]

private theorem regular : Regular both := by simp [Regular,both]
private theorem fields : settledSlots signature tags .pair = [0,1] := by decide
private theorem qualified : classify (specialize (settledSlots signature tags .pair) both) = .sequential [] := by decide

/-- The two clauses overlap on arbitrary pending bits. Each well-sorted
pair contains two tags, every tag has a value head, and the parent remains
a nonvalue. Therefore every actual pair reaches its root immediately. -/
theorem tag_pairs_ready (args : List Term) (well : ConformsArgs signature (signature.arguments .pair) args) :
    offers both (tags.pendingAt args) = [] :=
  sorted_word (d := tags) well qualified regular

theorem uniform_overlap : classify both = .overlap 0 1 := by decide
theorem pair_root_is_nonvalue (x y : Term) : tags.isValue (.node .pair [x,y]) = false := rfl
theorem concrete_tags : ConformsArgs signature (signature.arguments .pair) [a,b] :=
  .cons (.mk (c := Op.tagA) rfl (by decide) .nil) (.cons (.mk (c := Op.tagB) rfl (by decide) .nil) .nil)

/-- Under a weaker declaration, the same source datatype admits a pair
of pending fields. No slot is then statically settled. -/
theorem two_pending_tags : ConformsArgs signature (signature.arguments .pair) [b,b] ∧
    settledSlots signature onlyA .pair = [] ∧ offers both (onlyA.pendingAt [b,b]) = [0,1] := by
  refine ⟨.cons (.mk (c := Op.tagB) rfl (by decide) .nil) (.cons (.mk (c := Op.tagB) rfl (by decide) .nil) .nil),?_,?_⟩ <;> decide

/-- If just the first operand is known to have returned, a lone
Value/hole clause implements demand for the second operand. -/
theorem one_known_field :
    classify [⟨1,[0]⟩] = .uncovered [] ∧ classify (specialize [0] [⟨1,[0]⟩]) = .sequential [1] ∧
    offers [⟨1,[0]⟩] (onlyA.pendingAt [a,b]) = [1] ∧ offers [⟨1,[0]⟩] (onlyA.pendingAt [b,b]) = [] := by decide

end Mettapedia.GSLT.Control.AuthoredEvaluation.Focus.SortControls
