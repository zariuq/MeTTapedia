module

public import Mettapedia.Languages.Lean.Spec.Versions.Quotient
public import Mettapedia.Languages.Lean.Spec.EnvironmentViews

/-!
# The opacity change as a change of what can be read

The earlier delta rule may see a theorem proof. The revised rule reads
only the statement. A change to this observation need not change the
typed judgment on the common theory. The equivalence below uses the
earlier environment theorem with its full admission and projection
hypotheses. It does not equate distinct quotient or inductive rules.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.Lean.Spec.Revision

open _root_.Lean (Name DefinitionSafety)
open Lean4Lean

/-- The environment offered to reduction, separate from the history
used to check declarations and authorize assumptions. -/
def visible : Revision → Env → Env
  | .v436,E => E
  | .v438,E => E.hideProofs

def unfoldAt (v : Revision) (E : Env) (U : Nat) (safety : DefinitionSafety)
    (name : Name) (levels : List VLevel) :=
  Check.deltaJ (v.visible E) U safety name levels

variable {E E' : Env} {n m : Name} {ls : List VLevel} {U u : Nat}
    {ty proof rhs x y : Expr} {safety : DefinitionSafety} {ext : Bool}
    {pg : ProjGuardPolicy} {policy : AxiomPolicy} {eqs eqs' : Equation → Prop}
    {Γ : List LocalDecl} {v w : Revision}

/-- The new delta rule can return a body only from an actual definition
in the checked environment. -/
theorem unfolded_definition
    (read : unfoldAt .v438 E U safety n ls = some (rhs,ty)) :
    ∃ name arity type value mode, E.lookup n = some (.defnInfo name arity type value mode) ∧
      rhs = value.instL ls ∧ ty = type.instL ls := by
  unfold unfoldAt visible Check.deltaJ at read
  cases h : E.lookup n with
  | none => simp [Env.hideProofs,h] at read
  | some ci =>
    rw [Env.lookup_hideProofs h] at read
    cases ci <;> try contradiction
    case defnInfo name arity type value mode =>
      refine ⟨name,arity,type,value,mode,rfl,?_⟩
      simp only [ConstInfo.hideProof,ConstInfo.deltaValue?] at read
      have keep : ∀ {P : Prop} [Decidable P] {x y : Expr × Expr},
          (if P then some x else none) = some y → x = y := by
        intro P dec x y h
        split at h
        · exact Option.some.inj h
        · contradiction
      have eq := keep read
      cases eq
      exact ⟨rfl,rfl⟩

theorem theorem_hidden (found : E.lookup n = some (.thmInfo m u ty proof)) :
    unfoldAt .v438 E U safety n ls = none := by
  unfold unfoldAt visible Check.deltaJ
  rw [Env.lookup_hideProofs found]
  rfl

theorem other_unchanged
    (notThm : ∀ m u ty proof, E.lookup n ≠ some (.thmInfo m u ty proof)) :
    unfoldAt .v438 E U safety n ls = unfoldAt .v436 E U safety n ls := by
  unfold unfoldAt visible Check.deltaJ
  cases h : E.lookup n with
  | none => simp [Env.hideProofs,h]
  | some ci =>
    rw [Env.lookup_hideProofs h]
    cases ci with
    | thmInfo => exact (notThm _ _ _ _ h).elim
    | _ => rfl

/-- The revision selected for delta makes no difference to *typing*
a constant. It can affect the search for a body. -/
theorem constant_unchanged (v : Revision) (us : List VLevel) :
    Check.constJ (v.visible E) U safety n ls us = Check.constJ E U safety n ls us := by
  cases v with
  | v436 => rfl
  | v438 =>
    unfold visible Check.constJ
    cases h : E.lookup n with
    | none => simp [Env.hideProofs,h]
    | some ci =>
      rw [Env.lookup_hideProofs h]
      cases ci <;> rfl

theorem visible_iff (v : Revision)
    (stable : ∀ us, ext = true → ProjGuardStable pg us)
    (admitted : TypedEnvExt ext pg policy (Env.empty, fun _ => False) (E, eqs)) :
    TypedDefEq ext pg (v.visible E) eqs U safety Γ x y ty ↔
      TypedDefEq ext pg E eqs U safety Γ x y ty := by
  cases v with
  | v436 => exact Iff.rfl
  | v438 => exact typedDefEq_hideProofs_iff stable admitted

/-- A successful delta observation can be transported as an equality
even when the second observation has no delta step. -/
theorem transport_delta
    (stable : ∀ us, ext = true → ProjGuardStable pg us)
    (admitted : TypedEnvExt ext pg policy (Env.empty, fun _ => False) (E, eqs))
    (read : unfoldAt v E U safety n ls = some (rhs,ty)) :
    TypedDefEq ext pg (w.visible E) eqs U safety Γ (.const n ls) rhs ty :=
  (visible_iff w stable admitted).mpr
    ((visible_iff v stable admitted).mp (Check.deltaJ_sound read))

/-- Transport successful conversion evidence under an edit. It suffices
that all earlier statements and non-theorem bodies remain accessible,
together with earlier equations. No comparison of proof bodies is needed. -/
theorem reuse
    (stable : ∀ us, ext = true → ProjGuardStable pg us)
    (admitted : TypedEnvExt ext pg policy (Env.empty, fun _ => False) (E, eqs))
    (visibleGrowth : E.hideProofs.View E'.hideProofs)
    (laws : ∀ df, eqs df → eqs' df)
    (fact : TypedDefEq ext pg (v.visible E) eqs U safety Γ x y ty) :
    TypedDefEq ext pg (w.visible E') eqs' U safety Γ x y ty := by
  have hidden := (typedDefEq_hideProofs_iff stable admitted).mpr ((visible_iff v stable admitted).mp fact)
  have again := hidden.ofView visibleGrowth laws
  cases w with
  | v436 => exact again.ofView E'.hideProofs_view fun _ h => h
  | v438 => exact again

end Mettapedia.Languages.Lean.Spec.Revision
