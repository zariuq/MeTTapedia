module

public import Mettapedia.Logic.TierZero.Adequacy.HOLNativeTermGraphScopeCheck
public import Mettapedia.Logic.TierZero.Adequacy.HOLNativeTermGraphNamedCheck

/-! # Joint cold admission of the addressed HOL syntax banks -/

@[expose] public section

namespace Mettapedia.Logic.TierZero.Adequacy.HOLNativeTermGraph
open Mettapedia.Languages.OpenTheory

def admitSyntax (g : Graph) : Option (Array Summary) := do
  let summaries ← checkTerms g
  guard (checkNamed g && checkUses g summaries)
  return summaries

theorem admitSyntax_iff (g : Graph) (summaries : Array Summary) :
    admitSyntax g = some summaries ↔
      checkTerms g = some summaries ∧ checkNamed g = true ∧ checkUses g summaries = true := by
  constructor
  · intro ok
    obtain ⟨s,checked,left⟩ := Option.bind_eq_some_iff.mp ok
    obtain ⟨_,guards,done⟩ := Option.bind_eq_some_iff.mp left
    cases Option.some.inj done
    exact ⟨checked,by simpa [guard] using guards⟩
  · rintro ⟨terms,named,scopes⟩
    simp [admitSyntax,terms,named,scopes]

/-- Alpha equality of actual closed roots depends only on the symbols used in
the checked graph. The receiver can use a common fallback for unrelated IDs. -/
theorem admitted_alpha (ok : admitSyntax g = some summaries)
    (operators : Id → TypeOp) (ops : FaithfulOn (UsedOp g) operators) (κ : Id → Const)
    (constants : FaithfulOn (UsedConst g) κ) (τ : Id → Ty) (model : TypeModel g operators τ)
    (arrow : operators g.ops.fnOp = TypeOp.function)
    (a : TermAt τ κ g i t) (b : TermAt τ κ g j u) (ci : closedB g i = true)
    (cj : closedB g j = true) : i = j ↔ t = u := by
  have check := ((admitSyntax_iff ..).mp ok).1
  obtain ⟨clean,ord,_,_⟩ := checkTerms_spec check
  obtain ⟨_,ri,_⟩ := (Option.any_eq_true _ _).mp ci
  obtain ⟨_,rj,_⟩ := (Option.any_eq_true _ _).mp cj
  obtain ⟨_,l,_⟩ := checkTerms_closed check ri ci operators τ κ model arrow
  obtain ⟨_,r,_⟩ := checkTerms_closed check rj cj operators τ κ model arrow
  constructor
  · rintro rfl; exact a.unique b
  · intro eq
    exact l.canonical_id_of_used clean (model.injective_on_used clean ord ops) constants r
      ((l.raw.unique a).trans (eq.trans (b.unique r.raw)))

end Mettapedia.Logic.TierZero.Adequacy.HOLNativeTermGraph
