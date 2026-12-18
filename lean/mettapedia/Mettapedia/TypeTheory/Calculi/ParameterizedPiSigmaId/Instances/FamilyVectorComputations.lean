module

public import Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Instances.FamilyVectorsEliminatorExamples
public import Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.TypedEquality.Normalization.Fundamental

/-!
# Typed vector computation schemas

The open equations identify the parameter and length of a call with
those of its constructor. Check both endpoints once, then specialize
the equations at arbitrary typed substitutions. Untyped root reduction
alone also permits calls with different indices. It is not a certificate
of a coherent specialization.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation
namespace TypedEquality
namespace Normalization
namespace VectorComputations

open FamilyVectors FamilyVectorsEliminator FamilyVectorsEliminatorExamples FamilyExamples

theorem included : RulesSub rules rulesElim :=
  ⟨id, id, id, id, id, id, fun step => False.elim step⟩

abbrev call {n : ℕ} (a p mn mc len t : Tm Tower.Head n) :=
  appSpine (.const vecElim) [a,p,mn,mc,len,t]

abbrev goal {n : ℕ} (p len t : Tm Tower.Head n) := Tm.app (.app p len) t

abbrev nilValue : Tm Tower.Head 4 := .app (.const vnil) (.var 3)
abbrev nilL := call (.var 3) (.var 2) (.var 1) (.var 0) (.const zero) nilValue
abbrev nilT := goal (.var 2) (.const zero) nilValue

set_option maxHeartbeats 800000 in
theorem empty : Equal rulesElim C4 nilL (.var 1) nilT := by
  apply Derivable.root (VecIota.vnil _ _ _ _ _ _)
  · apply Derivable.mono included
    have e : Typed rules C4 (.const vecElim) (liftClosed (FamilyVectorsEliminator.elimType u0 u0)) := vecElim_typed
    have a := Derivable.appElim e (.var 3)
    have b := Derivable.appElim a (.var 2)
    have c := Derivable.appElim b (.var 1)
    have d := Derivable.appElim c (.var 0)
    have f := Derivable.appElim d zero_typed
    exact Derivable.appElim f (.appElim vnil_typed (.var 3))
  · exact .var 1

/-- A, P, mn, mc, m, x : A, xs : vec A m. -/
abbrev fields : Ctx Tower.Head 7 :=
  .snoc (.snoc C5 (.var 4)) (.app (.app (.const vec) (.var 5)) (.var 1))

abbrev consValue : Tm Tower.Head 7 :=
  appSpine (.const vcons) [.var 6,.var 2,.var 1,.var 0]
abbrev size : Tm Tower.Head 7 := .app (.const succ) (.var 2)
abbrev consL := call (.var 6) (.var 5) (.var 4) (.var 3) size consValue
abbrev consT := goal (.var 5) size consValue
abbrev recursive : Tm Tower.Head 7 := call (.var 6) (.var 5) (.var 4) (.var 3) (.var 2) (.var 0)
abbrev consR : Tm Tower.Head 7 := appSpine (.var 3) [.var 2,.var 1,.var 0,recursive]

set_option maxHeartbeats 900000 in
theorem consValue_typed : Typed rules fields consValue
    (.app (.app (.const vec) (.var 6)) size) := by
  have v1 := Derivable.appElim (vcons_typed (Γ := fields)) (.var 6)
  have v2 := Derivable.appElim v1 (.var 2)
  have v3 := Derivable.appElim v2 (.var 1)
  exact .appElim v3 (.var 0)

set_option maxHeartbeats 1800000 in
theorem extension : Equal rulesElim fields consL consR consT := by
  have a := Derivable.appElim (vecElim_typed (Γ := fields)) (.var 6)
  have b := Derivable.appElim a (.var 5)
  have c := Derivable.appElim b (.var 4)
  have d := Derivable.appElim c (.var 3)
  apply Derivable.root (VecIota.vcons _ _ _ _ _ _ _ _ _)
  · apply Derivable.mono included
    have hs : Typed rules fields size (.const FamilyExpressions.num) :=
      .appElim succ_typed (.var 2)
    have ext := Derivable.appElim d hs
    exact .appElim ext consValue_typed
  · apply Derivable.mono included
    have recCall := Derivable.appElim (Derivable.appElim d (.var 2)) (.var 0)
    have mc : Typed rules fields (.var 3) (Ctx.lookup fields 3) := .var 3
    have field1 := Derivable.appElim mc (.var 2)
    have field2 := Derivable.appElim field1 (.var 1)
    have field3 := Derivable.appElim field2 (.var 0)
    exact .appElim field3 recCall

/-- The selected terms of an open checked computation schema. -/
structure Schema (n : ℕ) (Γ : Ctx Tower.Head n) where
  left : Tm Tower.Head n
  right : Tm Tower.Head n
  type : Tm Tower.Head n
  directs : VecIota left right
  typed : Equal rulesElim Γ left right type

def nilSchema : Schema 4 C4 := ⟨nilL, .var 1, nilT, .vnil _ _ _ _ _ _, empty⟩
def consSchema : Schema 7 fields := ⟨consL, consR, consT, .vcons _ _ _ _ _ _ _ _ _, extension⟩

theorem Schema.instantiate {n m : ℕ} {Γ : Ctx Tower.Head n} {Δ : Ctx Tower.Head m}
    (schema : Schema n Γ) {σ : Sub Tower.Head n m} (ok : SubstMor rulesElim Γ Δ σ) :
    WhStep rulesElim roles (subst σ schema.left) (subst σ schema.right) ∧
    Equal rulesElim Δ (subst σ schema.left) (subst σ schema.right) (subst σ schema.type) :=
  ⟨.root (schema.directs.subst σ), schema.typed.substitute ok⟩

/-- If the machine discovers a step (rather than being handed its target),
a checked matching substitution suffices to certify the actual reduct. -/
theorem Schema.check {n m : ℕ} {Γ : Ctx Tower.Head n} {Δ : Ctx Tower.Head m}
    (schema : Schema n Γ) {σ : Sub Tower.Head n m} (ok : SubstMor rulesElim Γ Δ σ)
    {r : Tm Tower.Head m} (found : VecIota (subst σ schema.left) r) :
    Equal rulesElim Δ (subst σ schema.left) r (subst σ schema.type) := by
  rw [vecIota_deterministic found (schema.directs.subst σ)]
  exact (schema.instantiate ok).2

abbrev wrong := call (.var 3) (.var 2) (.var 1) (.var 0)
  (.app (.const succ) (.const zero)) nilValue

/-- Neither a fresh open equation nor a choice of substitution for the
existing equations can silently change the constructor's length. -/
theorem raw_not_instance :
    WhStep rulesElim roles wrong (.var 1) ∧
    (∀ σ : Sub Tower.Head 4 4, subst σ nilSchema.left ≠ wrong) ∧
    (∀ σ : Sub Tower.Head 7 4, subst σ consSchema.left ≠ wrong) := by
  refine ⟨.root (VecIota.vnil _ _ _ _ _ _), ?_, ?_⟩
  · intro σ h
    have hh := (Tm.app.inj (Tm.app.inj h).1).2
    cases hh
  · intro σ h
    have hh := (Tm.app.inj (Tm.app.inj h).2).1
    cases hh

end VectorComputations
end Normalization
end TypedEquality
end Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation
