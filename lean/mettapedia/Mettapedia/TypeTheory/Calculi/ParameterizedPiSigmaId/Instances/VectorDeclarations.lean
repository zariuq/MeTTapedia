module

public import Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Instances.VectorPreservation
import all Init.Prelude

/-!
# Formed declarations and open computations of the vector signature

Construct formation-sensitive typings for the constants, their
constructor methods and the eliminator, and apply subject reduction
in populated contexts. Conversion in this presentation does not use eta.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation.TypedEquality.Normalization.VectorRealization

open FamilyVectors FamilyVectorsEliminator FamilyVectorsEliminatorExamples
open FormationSensitive
open VectorComputations (call goal)
open FamilyExamples (u0)

namespace FormedVector

variable {n : ℕ} {Γ : Ctx Tower.Head n}

abbrev U : Term n := .head u0
abbrev N : Term n := .const num
abbrev Z : Term n := .const zero
abbrev S (k : Term n) := Tm.app (.const succ) k

abbrev HasSort (Γ : Ctx Tower.Head n) (A : Term n) :=
  ∃ u, rulesElim.isUniverse u ∧ Derives Γ A (.head u)

theorem small {A : Term n} (typed : Derives Γ A U) : HasSort Γ A :=
  ⟨_, .sort _, typed⟩

theorem univ : HasSort Γ U :=
  ⟨_,.sort _,.headType (.sort _)⟩

theorem piOf {A : Term n} {B : Term (n+1)} (a : HasSort Γ A)
    (b : HasSort (.snoc Γ A) B) : HasSort Γ (.pi A B) := by
  obtain ⟨_,u,f⟩ := a
  obtain ⟨_,v,g⟩ := b
  obtain ⟨_,join⟩ := levelsElim.join_exists u v
  exact ⟨_,regular.join_target join,.piForm f u g v join⟩

theorem number : Derives Γ N U := .const (type := .head u0) rfl (.headType (.sort _)) (.sort _)
theorem origin : Derives Γ Z N := .const (type := N) rfl number (.sort _)

theorem successor {k : Term n} (ht : Derives Γ k N) : Derives Γ (S k) N := by
  obtain ⟨_,u,f⟩ := piOf (Γ := .nil) (small number) (small number)
  have step : Derives Γ (.const succ) (.pi N N) := .const (type := .pi N N) rfl f u
  exact .appElim step ht

theorem vectorAt {A k : Term n} (a : Derives Γ A U) (len : Derives Γ k N) :
    Derives Γ (vector A k) U := by
  obtain ⟨_,u,f⟩ := piOf (Γ := .nil) univ (piOf (small number) univ)
  have v : Derives Γ (.const vec) (.pi U (.pi N U)) :=
    .const (type := .pi U (.pi N U)) rfl f u
  have vA : Derives Γ (.app (.const vec) A) (.pi N U) := .appElim v a
  exact .appElim vA len

theorem nilAt {A : Term n} (a : Derives Γ A U) : Derives Γ (nilOf A) (vector A Z) := by
  obtain ⟨_,u,f⟩ := piOf (Γ := .nil) univ (small (vectorAt (.var 0) origin))
  have v : Derives Γ (.const vnil) (liftClosed nilType) := .const rfl f u
  exact .appElim v a

theorem consFormed : HasSort .nil vconsType := by
  let C := Ctx.snoc (.snoc C1 N) (.var 1)
  have tail : Derives C (vector (.var 2) (.var 1)) U := vectorAt (.var 2) (.var 1)
  have result : Derives consCtx consResult U := vectorAt (.var 3) (successor (.var 2))
  exact piOf univ (piOf (small number)
    (piOf (small (Γ := .snoc C1 N) (A := .var 1) (.var 1))
      (piOf (small tail) (small result))))

theorem applyExact {m : ℕ} {f arg : Term n} {A : Term m} {B : Term (m+1)}
    {σ : Sub Tower.Head m n} (func : Derives Γ f (subst σ (.pi A B)))
    (argument : Derives Γ arg (subst σ A)) :
    Derives Γ (.app f arg) (subst (consSub arg σ) B) := by
  rw [subst_consSub]
  exact .appElim func argument

theorem consAt {A k x xs : Term n} (a : Derives Γ A U)
    (len : Derives Γ k N) (item : Derives Γ x A) (tail : Derives Γ xs (vector A k)) :
    Derives Γ (consOf A k x xs) (vector A (S k)) := by
  obtain ⟨_,u,f⟩ := consFormed
  have v : Derives Γ (.const vcons) (subst (Fin.elim0 : Sub Tower.Head 0 n) vconsType) := by
    rw [TelescopeAbstraction.subst_empty]
    exact .const rfl f u
  exact applyExact (applyExact (applyExact (applyExact v a) len) item) tail

abbrev mot (A : Term n) : Term n := .pi N (.pi (vector (rename wk A) (.var 0)) U)

theorem atMotive {A k v P : Term n} (p : Derives Γ P (mot A))
    (size : Derives Γ k N) (value : Derives Γ v (vector A k)) :
    Derives Γ (goal P k v) U := by
  have apply := Typing.appElim p size
  have inst : inst0 k (.pi (vector (rename wk A) (.var 0)) U) = .pi (vector A k) U := by
    simp [inst0,vector,U,subst]
    exact inst0_rename_wk k A
  rw [inst] at apply
  exact .appElim apply value

theorem motiveFormed : HasSort C1 (FamilyVectorsEliminator.motiveType u0) := by
  have v : Derives (.snoc C1 N) (vector (.var 1) (.var 0)) U := vectorAt (.var 1) (.var 0)
  exact piOf (small number) (piOf (small v) univ)

theorem baseFormed : HasSort C2 nilMethodType := by
  have p : Derives C2 (.var 0) (mot (.var 1)) := .var 0
  exact small (atMotive p origin (nilAt (.var 1)))

theorem stepFormed : HasSort C3 consMethodType := by
  have xs : Derives D2 (vector (.var 4) (.var 1)) U := vectorAt (.var 4) (.var 1)
  have p : Derives D3 (.var 4) (mot (.var 5)) := .var 4
  have prior := atMotive p (.var 2) (.var 0)
  have h : Derives D4 (.var 5) (mot (.var 6)) := .var 5
  have result := atMotive h (successor (.var 3))
    (consAt (.var 6) (.var 3) (.var 2) (.var 1))
  exact piOf (small number) (piOf (small (Γ := D1) (A := .var 3) (.var 3))
    (piOf (small xs) (piOf (small prior) (small result))))

theorem recFormed : HasSort .nil recType := by
  have v : Derives C5 (vector (.var 4) (.var 0)) U := vectorAt (.var 4) (.var 0)
  have p : Derives C6 (.var 4) (mot (.var 5)) := .var 4
  have out := atMotive p (.var 1) (.var 0)
  exact piOf univ (piOf motiveFormed (piOf baseFormed (piOf stepFormed
    (piOf (small number) (piOf (small v) (small out))))))

theorem eliminator : Derives Γ (.const vecElim)
    (subst (Fin.elim0 : Sub Tower.Head 0 n) recType) := by
  obtain ⟨_,u,f⟩ := recFormed
  rw [TelescopeAbstraction.subst_empty]
  exact .const rfl f u

theorem call_typed {A P z h k v : Term n}
    (env : FormationSensitive.CtxMor rulesElim C6 Γ (inputs A P z h k v)) :
    Derives Γ (call A P z h k v) (goal P k v) := by
  obtain ⟨_,u,f⟩ := recFormed
  exact (DeclarationSpine.applyTelescope C6 result (inputs A P z h k v)
    (.constant (name := vecElim) rfl f u) env).typing

theorem snoc {A : Term n} (ctx : Formed Γ) (ft : HasSort Γ A) : Formed (.snoc Γ A) := by
  obtain ⟨_,u,f⟩ := ft
  exact .snoc ctx f u

theorem context4 : Formed C4 :=
  snoc (snoc (snoc (snoc .nil univ) motiveFormed) baseFormed) stepFormed

theorem fields_context : Formed VectorComputations.fields :=
  snoc (snoc (snoc context4 (small number)) (small (A := .var 4) (.var 4)))
    (small (vectorAt (.var 5) (.var 1)))

theorem call_from_parts {A P z h k v : Term n}
    (a : Derives Γ A U) (p : Derives Γ P (mot A))
    (base : Derives Γ z (goal P Z (nilOf A)))
    (method : Derives Γ h (subst (consSub z (consSub P (consSub A Fin.elim0))) consMethodType))
    (length : Derives Γ k N) (arg : Derives Γ v (vector A k)) :
    Derives Γ (call A P z h k v) (goal P k v) := by
  apply call_typed
  exact FormationSensitive.CtxMor.extend
    (FormationSensitive.CtxMor.extend (FormationSensitive.CtxMor.extend
      (FormationSensitive.CtxMor.extend (FormationSensitive.CtxMor.extend
        (FormationSensitive.CtxMor.extend (fun i => Fin.elim0 i) a) p) base) method)
      length) arg

open VectorComputations

theorem nil_source : FormationSensitive.Judgment rulesElim C4 nilL nilT :=
  ⟨context4,call_from_parts (.var 3) (.var 2) (.var 1) (.var 0) origin (nilAt (.var 3))⟩

theorem cons_source : FormationSensitive.Judgment rulesElim fields consL consT :=
  ⟨fields_context,call_from_parts (.var 6) (.var 5) (.var 4) (.var 3) (successor (.var 2))
    (consAt (.var 6) (.var 2) (.var 1) (.var 0))⟩

theorem open_step : FormationSensitive.Judgment rulesElim fields consR consT :=
  preserves cons_source (.single (.root consSchema.directs))

theorem open_empty : FormationSensitive.Judgment rulesElim C4 (.var 1) nilT :=
  preserves nil_source (.single (.root nilSchema.directs))

theorem wrong_index {T : Term 4} : ¬ Derives C4 wrong T := by
  intro typed
  have E := principalConst (Γ := C4) (name := vecElim) (type := recType) rfl
  have h := ((((((E.feedAt (.var 3)).feedAt (.var 2)).feedAt (.var 1)).feedAt (.var 0)).feedAt
    (S Z)).feedAt nilValue) typed.toRaw
  have scr : Checks C4 nilValue (vector (.var 3) (S Z)) := h.1.2
  have eq := Equations.package.eq_of_normal (Equations.lit_normal 0)
    (Equations.lit_normal 1) (nil_alignment scr).2
  cases eq

end FormedVector

end Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation.TypedEquality.Normalization.VectorRealization
