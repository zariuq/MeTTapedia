module

public import Mettapedia.Languages.Lean.Spec.Infer
public import Mettapedia.Languages.Lean.Spec.Versions.RevisionConversion

/-!
# Reading syntactically inferred types in either revision

The signature visible to conversion determines the supplied constant
types. The historical string rule is available only in the earlier
revision. Natural literals continue to depend on the displayed Nat
record and the derivation for their constructor form. No restriction
on previous declarations or on projection permissions is needed.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource

open Mettapedia.Languages.Lean.Spec
open Revision (Theory Derives)
open _root_.Lean (DefinitionSafety)

namespace RevisedInference

def available (v : Revision) : Expr → Bool
  | .lit (.strVal _) => v == .v436
  | .app f x | .lam f x | .forallE f x => available v f && available v x
  | .letE A x b => available v A && available v x && available v b
  | .proj _ _ x => available v x
  | _ => true

theorem earlier (x : Expr) : available .v436 x = true := by
  induction x with
  | lit l => cases l <;> rfl
  | _ => simp_all [available]

theorem numeral (v : Revision) (n : Nat) : available v (natLitToConstructor n) = true := by
  cases n <;> rfl

variable {t : Theory} {U k : Nat} {s : DefinitionSafety} {Γ : List LocalDecl} {x A : Expr}

theorem sound (seen : available t.revision x = true)
    (answer : infer true t.visible U s k Γ x = some A) : Derives t U s Γ x x A := by
  induction k generalizing Γ x A with
  | zero => cases answer
  | succ k ih =>
    cases x with
    | bvar => exact .bvar (localTy?_sound answer)
    | sort l =>
      simp only [infer] at answer
      split at answer
      · next level => cases answer; exact .sortDF level level rfl
      · cases answer
    | const c ls =>
      simp only [infer] at answer
      split at answer
      · next ci hit =>
        split at answer
        · next permit =>
          cases answer
          exact .constDF hit permit.1 permit.2.1 permit.2.2.1 permit.2.2.1 permit.2.2.2 (forall₂_equiv_refl ls)
        · cases answer
      · cases answer
    | app f x =>
      obtain ⟨left,right⟩ := Bool.and_eq_true_iff.mp seen
      simp only [infer] at answer
      split at answer
      · next a b fn =>
        split at answer
        · next arg => cases answer; exact .appDF (ih left fn) (ih right arg)
        · cases answer
      · cases answer
    | lam a b =>
      obtain ⟨left,right⟩ := Bool.and_eq_true_iff.mp seen
      simp only [infer] at answer
      split at answer
      · next u domain =>
        obtain ⟨_,body,rfl⟩ := Option.map_eq_some_iff.mp answer
        exact .lamDF (ih left domain) (ih right body)
      · cases answer
    | forallE a b =>
      obtain ⟨left,right⟩ := Bool.and_eq_true_iff.mp seen
      simp only [infer] at answer
      split at answer
      · next u v domain body =>
        cases answer
        exact .forallEDF (ih left domain) (ih right body)
      · cases answer
    | letE a x b =>
      simp only [available,Bool.and_eq_true] at seen
      simp only [infer,ite_true] at answer
      split at answer
      · next u domain =>
        split at answer
        · next value =>
          obtain ⟨_,body,rfl⟩ := Option.map_eq_some_iff.mp answer
          exact .letDF (ih seen.1.1 domain) (ih seen.1.2 value) (ih seen.2 body)
        · cases answer
      · cases answer
    | lit l =>
      cases l with
      | natVal n =>
        simp only [infer] at answer
        split at answer
        · next ci lookup =>
          split at answer
          · next ok =>
            cases answer
            have head := lookup.trans (congrArg some (ConstInfo.isNatInductB_iff.mp ok.2.1))
            have step := Derives.natLitDF head (ih (numeral _ n) ok.2.2)
            exact .trans step (.symm step)
          · cases answer
        · cases answer
      | strVal v =>
        have old : t.revision = .v436 := by simpa [available] using seen
        simp only [infer] at answer
        split at answer
        · next ci lookup =>
          split at answer
          · next ok =>
            cases answer
            have written : available t.revision (strLitToConstructor v) = true := by
              rw [old]; exact earlier _
            have step := Derives.strLitDF old ⟨ci,lookup,ok.2.1⟩ (ih written ok.2.2)
            exact .trans step (.symm step)
          · cases answer
        · cases answer
    | proj => cases answer

end RevisedInference
end Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource
