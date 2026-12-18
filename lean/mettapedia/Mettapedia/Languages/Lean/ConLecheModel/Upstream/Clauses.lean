module

public import Mettapedia.Languages.Lean.ConLecheModel.Upstream.Eval

/-!
# Universe parameters and the constants of a stream

A con-leche model satisfies one clause per constant of the stream it was built for
(`ConLeche.ModelOf`), read at the values of the constant's universe parameters, named by
position (`paramNames`): the helpers here count those names, evaluate a constant at its own
universe parameters (`eval_const_params`), and say which constants con-leche's clauses speak of
for a list of declarations (`Covered`). The clauses themselves are read in the specification's
set semantics by `Upstream.SpecReading`.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.Lean.ConLecheModel.Upstream

open Lean4Lean
open ConLeche ConLeche.SetTheory ConLeche.SetModel
open Mettapedia.Languages.Lean.Spec
open Mettapedia.Languages.Lean.ConLecheModel

universe u

variable {V : Type u} [SetTheory V]

/-! ## The clauses -/

theorem paramNames_length (n : Nat) : (paramNames n).length = n := by simp [paramNames]

theorem params_eval {n : Nat} {ns : List Nat} (hn : ns.length = n) :
    (VLevel.params n).map (VLevel.eval ns) = ns := by
  apply List.ext_getElem
  · simp [hn]
  · intro i h1 h2
    simp [VLevel.params, VLevel.eval, List.getD, h2]

theorem paramNamesAt_length (k n : Nat) : (paramNamesAt k n).length = n := by
  simp [paramNamesAt]

/-- A constant at its own universe parameters denotes its value at the parameters' values. -/
theorem eval_const_params (M : VModel V) {n : Lean.Name} {U : Nat} {ns : List Nat}
    (hns : ns.length = U) : M.eval ns [] (.const n (VLevel.params U)) = M.const n ns := by
  simp [VModel.eval, params_eval hns]

/-! ## The constants of a stream -/

/-- The constants con-leche's clauses speak of, for the declarations `ds`. -/
abbrev Covered (ds : List Check.Decl) (c : ConLeche.ConstantInfo) : Prop :=
  c ∈ ConLeche.constantsOf (ds.flatMap decl)

theorem covered_of_decl {ds : List Check.Decl} {d : Check.Decl} (hd : d ∈ ds)
    {D : ConLeche.Declaration} (hD : D ∈ decl d) {c : ConLeche.ConstantInfo}
    (hc : c ∈ D.constants) : Covered ds c := by
  simp only [Covered, ConLeche.constantsOf, List.mem_flatMap]
  exact ⟨D, ⟨d, hd, hD⟩, hc⟩

end Mettapedia.Languages.Lean.ConLecheModel.Upstream
