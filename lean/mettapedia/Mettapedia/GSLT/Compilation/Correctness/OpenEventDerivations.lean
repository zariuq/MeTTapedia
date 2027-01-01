module

public import Mettapedia.GSLT.Compilation.Correctness.DerivedEventPaths
public import Mettapedia.OSLF.MeTTaIL.EngineCoded.Schematic.Uniform.Conversion

/-!
# Rule images with ordered local assumptions

Use the native claims for a conditional step, including the frame, the
intermediate assignments and the actual witnesses. A rule scheme may
use a caller at a specified index, or one line of the equational
derivation calculus. The local computation at a line tests only that
line. Its subgoals still have to be derived.

The parameter type can restrict substitutions, for instance by a
typing judgement or a match at a selected occurrence. The same choice
specializes all branches. A successful cut yields the given witness
in the compiled program, without treating conversions as firings.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.AuthoredStages.Derived

open Mettapedia.OSLF.MeTTaIL Syntax ReferenceStep Match
open EngineCoded.Schematic.Uniform.Conversion (Claim Label rules dataOf derivable_iff)
open Mettapedia.Computability (Derivable)
open ContextSubstitution (Assignment WellScopedAssignment substitute lift)
open Structural (Event)

variable {D : Type} {E : Engine.RelationEnv} {L : LanguageDef.Source}
  {Γ : List (D → Claim)}

inductive Open (E : Engine.RelationEnv) (L : LanguageDef.Source) (Γ : List (D → Claim)) :
    (D → Claim) → Prop
  | caller (i : Fin Γ.length) : Open E L Γ (Γ.get i)
  | infer {q : D → Claim} (label : D → Label) (children : List (D → Claim)) :
      (∀ σ, rules E (dataOf L) (q σ) (label σ) = some (children.map (· σ))) →
      (∀ i : Fin children.length, Open E L Γ (children.get i)) →
      Open E L Γ q

namespace Open

variable {q : D → Claim}

/-- The exact tree of hypotheses may itself be proved under a new caller. -/
theorem cut {Δ : List (D → Claim)} (proof : Open E L Γ q)
    (supply : ∀ i : Fin Γ.length, Open E L Δ (Γ.get i)) : Open E L Δ q := by
  induction proof with
  | caller i => exact supply i
  | infer lbl children checked _ ih => exact .infer lbl children checked ih

/-- Substitution and discharge work for repeated equal hypotheses at
different positions. The ordered child list is checked before erasure. -/
theorem specialize (proof : Open E L Γ q) (σ : D)
    (supply : ∀ i : Fin Γ.length, (Γ.get i σ).Holds E L) :
    Derivable (rules E (dataOf L)) (q σ) := by
  induction proof with
  | caller i => exact (derivable_iff _ _ _).mpr (supply i)
  | infer lbl children checked _ ih =>
    refine .rule (checked σ) ?_
    intro c member
    obtain ⟨f,mem,rfl⟩ := List.mem_map.mp member
    obtain ⟨i,rfl⟩ := List.mem_iff_get.mp mem
    exact ih i

theorem holds (proof : Open E L Γ q) (σ : D)
    (supply : ∀ i : Fin Γ.length, (Γ.get i σ).Holds E L) :
    (q σ).Holds E L :=
  (derivable_iff _ _ _).mp (proof.specialize σ supply)

theorem refl (p : D → Pattern) : Open E L Γ (fun σ => .conv (p σ) (p σ)) := by
  exact .infer (fun _ => .refl) [] (fun _ => by simp [rules]) (fun i => Fin.elim0 i)

/-- The guard on the parent recovers the written rule by index,
checks its actual match and computes its reduct. -/
theorem rule (x y : D → Pattern) (w : D → Witness) (final : D → Bindings)
    (ps : D → Claim)
    (table : ∀ σ, rules E (dataOf L) (.step (x σ) (w σ) (y σ)) (.rule (final σ)) =
      some [ps σ])
    (args : Open E L Γ ps) :
    Open E L Γ (fun σ => .step (x σ) (w σ) (y σ)) := by
  refine .infer (fun σ => .rule (final σ)) [ps] table ?_
  intro i
  match i with
  | ⟨0,_⟩ => exact args

theorem nil (s : D → Frame) (b : D → Bindings) :
    Open E L Γ (fun σ => .premises (s σ) (b σ) [] [] (b σ)) := by
  exact .infer (fun _ => .nil) [] (fun _ => by
    simp [rules,EngineCoded.Schematic.Uniform.Conversion.premisesNil]) (fun i => Fin.elim0 i)

theorem cons (s : D → Frame) (b m z : D → Bindings)
    (p : D → Premise) (ps : D → List Premise) (w : D → Witness) (ws : D → List Witness)
    (first : Open E L Γ (fun σ => .premise (s σ) (b σ) (p σ) (w σ) (m σ)))
    (more : Open E L Γ (fun σ => .premises (Inputs.schematic.next (s σ)) (m σ)
      (ps σ) (ws σ) (z σ))) :
    Open E L Γ (fun σ => .premises (s σ) (b σ) (p σ :: ps σ) (w σ :: ws σ) (z σ)) := by
  refine .infer (fun σ => .cons (m σ))
    [fun σ => .premise (s σ) (b σ) (p σ) (w σ) (m σ),
     fun σ => .premises (Inputs.schematic.next (s σ)) (m σ) (ps σ) (ws σ) (z σ)]
    (fun _ => rfl) ?_
  intro i
  match i with
  | ⟨0,_⟩ => exact first
  | ⟨1,_⟩ => exact more

/-- Supply precisely the request at this frame. Three conversions
belong to this premise. None contributes a committed step. -/
theorem premise (q : D → Claim) (ask redex out candidate shown : D → Pattern) (w : D → Witness)
    (site : ∀ σ, rules E (dataOf L) (q σ) (.premiseStep (redex σ) (out σ) (shown σ)) =
      some [.conv (ask σ) (redex σ), .step (redex σ) (w σ) (out σ),
        .conv (out σ) (candidate σ), .conv (candidate σ) (shown σ)])
    (before : Open E L Γ (fun σ => .conv (ask σ) (redex σ)))
    (step : Open E L Γ (fun σ => .step (redex σ) (w σ) (out σ)))
    (after : Open E L Γ (fun σ => .conv (out σ) (candidate σ)))
    (present : Open E L Γ (fun σ => .conv (candidate σ) (shown σ))) :
    Open E L Γ q := by
  refine .infer (fun σ => .premiseStep (redex σ) (out σ) (shown σ))
    [fun σ => .conv (ask σ) (redex σ), fun σ => .step (redex σ) (w σ) (out σ),
     fun σ => .conv (out σ) (candidate σ), fun σ => .conv (candidate σ) (shown σ)] site ?_
  intro i
  match i with
  | ⟨0,_⟩ => exact before
  | ⟨1,_⟩ => exact step
  | ⟨2,_⟩ => exact after
  | ⟨3,_⟩ => exact present

theorem program {A : Stage} (reading : A.reading = .equational)
    {x y : D → Pattern} {w : D → Witness}
    (proof : Open A.provider A.definition Γ (fun σ => .step (x σ) (w σ) (y σ))) (σ : D)
    (supply : ∀ i : Fin Γ.length, (Γ.get i σ).Holds A.provider A.definition) :
    Event.program A (root (x σ) (w σ) (y σ)) := by
  have step : Event.declared A (x σ) (w σ) (y σ) := by
    unfold Event.declared
    rw [reading]
    exact proof.holds σ supply
  exact (Event.check_iff _ _).mpr ⟨rfl,.root step,rfl⟩

end Open

/-- A receiving assignment supplies the ambient context. A premise's
extra binders are locally fixed, including in its caller hypotheses. -/
abbrev Context (n m : Nat) := {σ : Assignment // WellScopedAssignment n m σ}

def under {n m : Nat} (d : Nat) (t : Pattern) (σ : Context n m) :=
  substitute (lift d σ.val) t

theorem local_binders {n m : Nat} (d : Nat) (σ : Context n m) {t : Pattern}
    (scope : t.isWellScopedAt (n+d)) :
    (under d t σ).isWellScopedAt (m+d) ∧
    (∀ i < d, under d (.bvar i) σ = .bvar i) ∧
    (∀ i, under d (.bvar (d+i)) σ = Substitution.liftBVars 0 d (σ.val i)) := by
  refine ⟨ContextSubstitution.substitute_wellScoped (σ.property.lift d) scope,?_,?_⟩
  · intro i lt
    simp [under,substitute,lift,lt]
  · intro i
    simp [under,substitute,lift]

#print axioms Open.specialize
#print axioms Open.program
#print axioms local_binders

end Mettapedia.GSLT.Compilation.Correctness.AuthoredStages.Derived
