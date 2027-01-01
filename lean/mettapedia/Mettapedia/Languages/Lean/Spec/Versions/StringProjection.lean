module

public import Mettapedia.Languages.Lean.Spec.Versions.StringShape

/-!
# Projection, evidence transport and constructor comparison

The first projection is the actual payload. The second projection may be
transported along an equality of byte arrays. It is never evaluated by
the literal rule. Rebuilding the whole value requires a separate eta
permission.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.Lean.Spec.Revision.Text.Shape

open Lean4Lean Bytes Check

variable {t : Theory} {Γ : List LocalDecl} {d : Shape} {k : Constructors}
    {x y e f : Expr} {p q : Option Expr} {g : Condition}

local notation "J" => Derives t 0 _root_.Lean.DefinitionSafety.safe Γ

private theorem guard (ok : Installed t d) (level : VLevel) :
    t.fieldGuard ((VLevel.succ .zero).inst []) level := by
  rw [Theory.fieldGuard,ok.revision]
  intro ρ h
  cases h

theorem Installed.first (ok : Installed t d) (allowed : t.allow Features.projections stringName)
    (typed : J e f typeOf) : J (field e) (field f) bytes := by
  refine .projLiteral (ΓT := []) (ΔC := fields d.condition) (lT := .succ .zero)
    (ls := []) (params := []) (indices := []) (BC := typeOf)
    (fieldLvl := .succ .zero) (rTys := [.forallE bytes (result d.condition)])
    (stepDoms := []) (stepBodies := []) (finalBody := result d.condition)
    allowed ok.family ok.constructor rfl (by simp) (by cases d.condition <;> simp [fields]) rfl rfl rfl rfl
    (fun _ m => nomatch m) (fields_scoped d.condition) ok.type typed rfl rfl rfl ?_
    (fun p => Fin.elim0 p) (fun p => Fin.elim0 p) (fun p => Fin.elim0 p) rfl
    (Core.lift (constJ_sound ok.byteType)) (guard ok _)
  rcases d.condition with _ | (_ | _) <;> rfl

theorem Installed.evidence (ok : Installed t d) (allowed : t.allow Features.projections stringName)
    (hasProof : d.condition = some g) (typed : J e e typeOf) :
    J (Text.evidence e) (Text.evidence e) (g.test (field e)) := by
  have declared := ok.declared g (Option.mem_def.mpr hasProof)
  have built := ok.constructor
  unfold builder at built
  rw [hasProof] at built
  refine .projLiteral (ΓT := []) (nF := 2) (ΔC := fields (some g)) (lT := .succ .zero)
    (ls := []) (params := []) (indices := []) (BC := typeOf)
    (fieldLvl := .zero)
    (rTys := [.forallE bytes (result (some g)),.forallE (g.test (field e)) typeOf])
    (stepDoms := [bytes]) (stepBodies := [result (some g)]) (finalBody := typeOf)
    allowed ok.family built rfl rfl (by decide) rfl rfl rfl rfl
    (fun _ m => nomatch m) (fields_scoped _) ok.type typed rfl rfl rfl ?_
    ?_ ?_ ?_ rfl (Condition.map declared (ok.first allowed typed)) (guard ok _)
  · cases g <;> rfl
  · intro j
    rw [show j = 0 by apply Fin.ext; omega]
    rfl
  · intro j
    rw [show j = 0 by apply Fin.ext; omega]
    exact congrArg some (instantiated g (field e)).symm
  · intro _ _ bad
    exact False.elim (bad (by
      rw [Theory.guard,ok.revision]
      exact fun z => nomatch VLevel.equiv_def.mp z []))

theorem Installed.retain (ok : Installed t d) (allowed : t.allow Features.projections stringName)
    (hasProof : d.condition = some g) (typed : J e e typeOf) (data : J (field e) y bytes) :
    J (Text.evidence e) (Text.evidence e) (g.test y) :=
  .defeqDF (Condition.map (ok.declared g (Option.mem_def.mpr hasProof)) data)
    (ok.evidence allowed hasProof typed)

/-- Reading the first field does not require either eta permission,
nor does it require a projection from ByteArray. -/
theorem Installed.payload (ok : Installed t d) (allowed : t.allow Features.projections stringName)
    (data : J x x bytes) (proof : ProofAt t Γ x d.condition p p) :
    J (field (d.wrap x p)) x bytes := by
  have typed := ok.construct data proof
  have projection := ok.first allowed typed
  obtain ⟨name,condition⟩ := d
  cases condition with
  | none =>
    cases proof
    refine .projBeta (nF := 1) (ΔC := [bytes]) (ls := []) (BC := typeOf) (args := [x])
      (aTys := [.forallE bytes typeOf,typeOf]) (aDoms := [bytes]) (aBodies := [typeOf])
      allowed ok.family ok.constructor rfl rfl (by decide) rfl rfl rfl rfl rfl rfl
      ?_ ?_ ?_ projection data
    · intro j
      rw [show j = 0 by apply Fin.ext; omega]
      rfl
    · intro j
      rw [show j = 0 by apply Fin.ext; omega]
      rfl
    · intro j
      rw [show j = 0 by apply Fin.ext; omega]
      exact data
  | some g =>
    cases proof with
    | @typed _ h _ witness =>
      have either : ∀ j : Fin 2, j = 0 ∨ j = 1 := by decide
      refine .projBeta (nF := 2) (ΔC := fields (some g)) (ls := []) (BC := typeOf) (args := [x,h])
        (aTys := [.forallE bytes (result (some g)),.forallE (g.test x) typeOf,typeOf])
        (aDoms := [bytes,g.test x]) (aBodies := [result (some g),typeOf])
        allowed ok.family ok.constructor rfl rfl (by decide) rfl rfl rfl rfl rfl ?_
        ?_ ?_ ?_ projection data
      · cases g <;> rfl
      · intro j
        rcases either j with rfl | rfl <;> rfl
      · intro j
        rcases either j with rfl | rfl
        · exact congrArg some (instantiated g x).symm
        · rfl
      · intro j
        rcases either j with rfl | rfl
        · exact data
        · exact witness

theorem Installed.proofs (ok : Installed t d) (equal : J x y bytes)
    (left : ProofAt t Γ x d.condition p p) (right : ProofAt t Γ y d.condition q q) :
    ProofAt t Γ x d.condition p q := by
  obtain ⟨name,condition⟩ := d
  cases condition with
  | none => cases left; cases right; exact .plain
  | some g =>
    cases left with
    | typed first =>
      cases right with
      | typed second =>
        have same := g.map (ok.declared g rfl) equal
        exact .typed (.proofIrrel (.trans same (.symm same)) first (.defeqDF (.symm same) second))

theorem Installed.original (ok : Installed t d)
    (allowed : t.allow Features.projections stringName) (typed : J e e typeOf) :
    ProofAt t Γ (field e) d.condition (d.proofField e) (d.proofField e) := by
  unfold proofField
  cases choice : d.condition with
  | none => exact .plain
  | some g => exact .typed (ok.evidence allowed choice typed)

private theorem assemble (ok : Installed t d) (eta : t.allow Features.eta stringName)
    (typed : J e e typeOf) (data : J (field e) y bytes)
    (proof : ProofAt t Γ (field e) d.condition (d.proofField e) p) :
    J e (d.wrap y p) typeOf := by
  have compared := ok.construct data proof
  refine .trans ?_ compared
  obtain ⟨name,condition⟩ := d
  have wrapped := Derives.trans compared (Derives.symm compared)
  cases condition <;>
    exact .structEta (ΔC := fields _) (BC := typeOf)
      (ls := []) (params := []) eta ok.family ok.constructor rfl rfl rfl typed wrapped

/-- Reconstruct the major term with its original proof projection.
This derivation does not compare the spelling of two proofs. -/
theorem Installed.open_major (ok : Installed t d)
    (allowed : t.allow Features.projections stringName) (eta : t.allow Features.eta stringName)
    (typed : J e e typeOf) (data : J (field e) y bytes) :
    J e (d.wrap y (d.proofField e)) typeOf :=
  assemble ok eta typed data (ok.original allowed typed)

theorem Installed.compare (ok : Installed t d)
    (allowed : t.allow Features.projections stringName) (eta : t.allow Features.eta stringName)
    (typed : J e e typeOf) (data : J (field e) y bytes)
    (proof : ProofAt t Γ y d.condition p p) :
    J e (d.wrap y p) typeOf :=
  assemble ok eta typed data (ok.proofs data (ok.original allowed typed) proof)

end Mettapedia.Languages.Lean.Spec.Revision.Text.Shape
