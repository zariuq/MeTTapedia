import Mettapedia.Logic.TierZero.Adequacy.HOLNativeTermGraphNamed

/-! # The environment of an open shared HOL body

A named body may be shared physically. Its canonical reading at a particular
occurrence depends precisely on the nearest binder of each *free typed*
variable of the body, not on all names in the stack or its depth alone. -/
namespace Mettapedia.Languages.OpenTheory.SourceTerm
set_option autoImplicit false

/-- Typed names whose binding is left to the environment outside this syntax.
Constants (including their provenance) are opaque to source term substitution. -/
def consults (v : SourceVar) : SourceTerm → Prop
  | .var n t => v = ⟨n,t⟩
  | .const _ _ => False
  | .app f a => consults v f ∨ consults v a
  | .abs n t b => v ≠ ⟨n,t⟩ ∧ consults v b

private theorem next_index (v b : SourceVar) (l r : List SourceVar) :
    boundIndex v (b::l) = boundIndex v (b::r) ↔ (v ≠ b → boundIndex v l = boundIndex v r) := by
  by_cases same : v = b
  · simp [boundIndex,sourceVarSame_eq_true_iff,same]
  · cases hl : boundIndex v l <;> cases hr : boundIndex v r <;>
      simp [boundIndex,sourceVarSame_eq_true_iff,same,hl,hr]

/-- Necessary as well as sufficient. Irrelevant outer binders may differ;
the same names in a different order need not suffice. -/
theorem resolve_exact (s : SourceTerm) (l r : List SourceVar) :
    s.toDB l = s.toDB r ↔ ∀ v, s.consults v → boundIndex v l = boundIndex v r := by
  cases s with
  | «const» c t => simp [toDB,consults]
  | var n t =>
    simp only [toDB,consults,forall_eq]
    cases boundIndex ⟨n,t⟩ l <;> cases boundIndex ⟨n,t⟩ r <;> simp
  | app f a =>
    simp only [toDB,DBTerm.app.injEq,resolve_exact f,resolve_exact a,consults]
    exact ⟨fun ⟨hf,ha⟩ v hit => hit.elim (hf v) (ha v),
      fun h => ⟨fun v hv => h v (.inl hv),fun v hv => h v (.inr hv)⟩⟩
  | abs n t b =>
    simp only [toDB,DBTerm.abs.injEq,true_and,resolve_exact b,consults,next_index]
    exact ⟨fun h v ⟨neq,hit⟩ => h v hit neq,fun h v hit neq => h v ⟨neq,hit⟩⟩
termination_by sizeOf s

namespace StackControls
private def ty := Ty.var (Name.global "A")
private def x : SourceVar := ⟨Name.global "x",ty⟩
private def y : SourceVar := ⟨Name.global "y",ty⟩
private def z : SourceVar := ⟨Name.global "z",ty⟩
private def f : SourceVar := ⟨Name.global "f",ty⟩
private def variableTerm (v : SourceVar) : SourceTerm := .var v.name v.ty
private def body := SourceTerm.app (.app (variableTerm f) (variableTerm x)) (variableTerm y)

/-- Same body, same multiset of stack entries, opposite argument bindings. -/
theorem permuting_stack_changes_meaning :
    ([x,y] : List SourceVar).Perm [y,x] ∧
    body.toDB [x,y] = .app (.app (.free f) (.bound 0)) (.bound 1) ∧
    body.toDB [y,x] = .app (.app (.free f) (.bound 1)) (.bound 0) := by
  refine ⟨List.Perm.swap _ _ _,?_⟩
  simp [body,variableTerm,toDB,boundIndex,sourceVarSame_eq_true_iff,x,y,f,Name.global]

/-- The body below the nearest x also mentions y: shadowing the outer y
changes that occurrence from bound to free, even at the same depth. -/
theorem shadowing_changes_free_use :
    body.toDB [x,x] = .app (.app (.free f) (.bound 0)) (.free y) ∧
    body.toDB [x,y] = .app (.app (.free f) (.bound 0)) (.bound 1) ∧
    (variableTerm z).toDB [x,x] = (variableTerm z).toDB [x,y] := by
  simp [body,variableTerm,toDB,boundIndex,sourceVarSame_eq_true_iff,x,y,z,f,Name.global]

end StackControls
end Mettapedia.Languages.OpenTheory.SourceTerm
