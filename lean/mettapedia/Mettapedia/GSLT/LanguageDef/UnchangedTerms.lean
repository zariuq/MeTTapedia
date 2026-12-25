module

public import Mettapedia.GSLT.LanguageDef.ParametricSignature
public import Mettapedia.GSLT.LanguageDef.ABTHeadMapping

/-!
# A change that keeps every operation keeps every term

Terms are changed by changing their operations. If each operation stays what it is, then so does each term
(`mapHeads_same`). This is so for the operations of a signature with sort parameters, if every parameter stands for
itself (`Constructor.Operator.change_param`).
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.LanguageDef.SignatureIndexedABT
variable {A : Type} {f : A → A}

mutual
theorem mapHeads_same (same : ∀ a, f a = a) : ∀ t : Term A, mapHeads f t = t
  | .idx _ => rfl
  | .node a fields => by rw [mapHeads, same a, mapFieldHeads_same same fields]

theorem mapFieldHeads_same (same : ∀ a, f a = a) : ∀ fields : Fields A, mapFieldHeads f fields = fields
  | .nil => rfl
  | .cons n t rest => by rw [mapFieldHeads, mapHeads_same same t, mapFieldHeads_same same rest]
end

end Mettapedia.GSLT.LanguageDef.SignatureIndexedABT

namespace Mettapedia.GSLT.LanguageDef.Parametric
variable {H : Sorts} {V : Type}

/-- With the parameters themselves for the parameters, an operation stays what it is. -/
theorem Constructor.Operator.change_param {cs : Schemes H Constructor} (o : Constructor.Operator cs V) :
    o.change Ty.param = o := by
  cases o <;> simp only [Constructor.Operator.change, Occurrence.subst_id, Ty.subst_id]

end Mettapedia.GSLT.LanguageDef.Parametric
