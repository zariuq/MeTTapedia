module

public import Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.TypedEquality.PathAction

/-!
# Explicit action through dependent type constructors

A path from the source need not itself have the target type. The
translation witnesses a change of term, not an equality of types.
Its premises refer to the ambient typed equality, not untyped reduction.
-/

@[expose] public section
set_option autoImplicit false

namespace Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation.TypedEquality.Normalization.ExplicitTransport

open Mettapedia.TypeTheory.UniverseLevel
open PathAction

variable {H L : Type} [LevelOrder L] {n : Nat}

/-- The action of an open adapter on identity evidence. The second
endpoint of the motive is the adapter applied to the bound variable,
not either of the original endpoints. -/
def imageFamily (B x : Tm H n) (f : Tm H (n+1)) : Tm H (n+2) :=
  .id (rename wk (rename wk B))
    (rename wk (rename wk (inst0 x f))) (rename wk f)

def image (J : DeclName) (A B : Tm H n) (f : Tm H (n+1)) (x y p : Tm H n) : Tm H n :=
  based J A x (imageFamily B x f) (.refl (inst0 x f)) y p

theorem image_open (B x y p : Tm H n) (f : Tm H (n+1)) :
    openAt (imageFamily B x f) y p = .id B (inst0 x f) (inst0 y f) := by
  simp only [openAt, imageFamily, subst, subst_consSub_rename_wk, subst_ids]
  rfl

theorem image_typed {n : Nat} {S : Setting H L} {J : DeclName} {Γ : Ctx H n}
    {x y p A B : Tm H n} {f : Tm H (n+1)} {v w : H}
    (decl : DeclaresEliminator S J v w)
    (carrier : Typed S.R Γ A (.head v)) (target : Typed S.R Γ B (.head w))
    (map : Typed S.R (.snoc Γ A) f (rename wk B))
    (a : Typed S.R Γ x A) (b : Typed S.R Γ y A) (path : Typed S.R Γ p (.id A x y)) :
    Typed S.R Γ (image J A B f x y p) (.id B (inst0 x f) (inst0 y f)) := by
  have mapped := map.instantiate a
  rw [inst0_rename_wk] at mapped
  have family : Typed S.R (.snoc (.snoc Γ A) (paths A x)) (imageFamily B x f) (.head w) :=
    .idForm target.weaken.weaken decl.hv mapped.weaken.weaken map.weaken
  have start : Typed S.R Γ (.refl (inst0 x f)) (openAt (imageFamily B x f) x (.refl x)) := by
    rw [image_open]
    exact .reflIntro mapped
  have result := based_typed decl carrier a family start b path
  rw [image_open] at result
  exact result

theorem image_subst {n m : Nat} (J : DeclName) (A B : Tm H n)
    (f : Tm H (n+1)) (x y p : Tm H n) (θ : Sub H n m) :
    subst θ (image J A B f x y p) =
      image J (subst θ A) (subst θ B) (subst (liftSub θ) f)
        (subst θ x) (subst θ y) (subst θ p) := by
  simp only [image, based, imageFamily, subst_appSpine, List.map_cons, List.map_nil,
    subst, subst_inst0, subst_liftSub_wk]

/-- A scoped adapter from a source term and its type to a target
term and its type. In the sum rule the two fibres can be different
even when their open bodies are identical. -/
inductive Adapts (S : Setting H L) (J : DeclName) :
    {n : Nat} → Ctx H n → Tm H n → Tm H n → Tm H n → Tm H n → Prop where
  | keep {n Γ} {t A B : Tm H n} : Below S.R Γ A B → Adapts S J Γ t A t B
  | onPaths {n Γ u v} {A B x y p : Tm H n} {f : Tm H (n+1)} :
      DeclaresEliminator S J u v →
      Typed S.R Γ A (.head u) → Typed S.R Γ B (.head v) →
      Typed S.R (.snoc Γ A) f (rename wk B) →
      Typed S.R Γ x A → Typed S.R Γ y A →
      Adapts S J Γ p (.id A x y) (image J A B f x y p) (.id B (inst0 x f) (inst0 y f))
  | result {n Γ u v} {A D f : Tm H n} {B C t : Tm H (n+1)} :
      Equal S.R Γ D A (.head v) → S.R.isUniverse v →
      Typed S.R Γ (.pi D C) (.head u) → S.R.isUniverse u →
      Adapts S J (.snoc Γ D) (.app (rename wk f) (.var 0)) B t C →
      Adapts S J Γ f (.pi A B) (.lam t) (.pi D C)
  | fields {n Γ u} {A D p x y : Tm H n} {B C : Tm H (n+1)} :
      Typed S.R Γ (.sigma D C) (.head u) → S.R.isUniverse u →
      Adapts S J Γ (.fst p) A x D →
      Adapts S J Γ (.snd p) (inst0 (.fst p) B) y (inst0 x C) →
      Adapts S J Γ p (.sigma A B) (.pair x y) (.sigma D C)
  | chain {n Γ} {A B C t u v : Tm H n} :
      Adapts S J Γ t A u B → Adapts S J Γ u B v C → Adapts S J Γ t A v C

variable {m : Nat} {S : Setting H L} {J : DeclName} {Γ : Ctx H n}
  {t u A B : Tm H n}

private theorem under_fresh (P : Tm H (n+1)) :
    inst0 (.var 0) (rename (liftRen wk) P) = P := by
  unfold inst0
  rw [subst_rename]
  refine (subst_ext (fun i => ?_) P).trans (subst_ids P)
  exact Fin.cases rfl (fun _ => rfl) i

/-- No identity variance or equality reflection is required on the
target side, including under nested functions and dependent pairs. -/
theorem Adapts.typed (h : Adapts S J Γ t A u B) (src : Typed S.R Γ t A) :
    Typed S.R Γ u B := by
  induction h with
  | keep sub => exact .sub src sub
  | onPaths d a b map x y => exact image_typed d a b map x y src
  | chain _ _ l r => exact r (l src)
  | fields ty hi _ _ left right =>
    exact .pairIntro ty hi (left (.fstElim src)) (right (.sndElim src))
  | @result n Γ _ _ A D f B _ _ eq hv ty hi _ ih =>
    have fn : Typed S.R (.snoc Γ D) (rename wk f) (.pi (rename wk A) (rename (liftRen wk) B)) :=
      src.weaken
    have arg : Typed S.R (.snoc Γ D) (.var 0) (rename wk A) :=
      .conv (.var 0) eq.weaken hv
    have app := Derivable.appElim fn arg
    rw [under_fresh] at app
    exact .lamIntro ty hi (ih app)

/-- Reindex the entire adapter. In particular open holes can be
filled later without changing how binders and path actions interact. -/
theorem Adapts.substitute {Δ : Ctx H m} {θ : Sub H n m}
    (h : Adapts S J Γ t A u B) (ok : SubstMor S.R Γ Δ θ) :
    Adapts S J Δ (subst θ t) (subst θ A) (subst θ u) (subst θ B) := by
  induction h generalizing m with
  | keep sub => exact .keep (Derivable.substitutes sub ok)
  | onPaths d a b map x y =>
    have moved := map.substitute (ok.lift _)
    rw [subst_liftSub_wk] at moved
    rw [image_subst]
    simp only [subst, subst_inst0]
    exact .onPaths d (a.substitute ok) (b.substitute ok) moved (x.substitute ok) (y.substitute ok)
  | chain _ _ l r => exact .chain (l ok) (r ok)
  | fields ty hi _ _ left right =>
    have adapted := right ok
    rw [subst_inst0, subst_inst0] at adapted
    exact .fields (ty.substitute ok) hi (left ok) adapted
  | @result n Γ _ _ A D f B _ _ eq hv ty hi _ ih =>
    have adapted := ih (ok.lift D)
    simp only [subst, subst_liftSub_wk, liftSub_zero] at adapted
    exact .result (eq.substitute ok) hv (ty.substitute ok) hi adapted

/-- A reusable adapter has one input in addition to the ambient
context. This is stronger than obtaining a term separately at each
closed argument: the same open term works after any well-typed edit. -/
def Template (S : Setting H L) (J : DeclName) (Γ : Ctx H n)
    (A B : Tm H n) (body : Tm H (n+1)) : Prop :=
  Adapts S J (.snoc Γ A) (.var 0) (rename wk A) body (rename wk B)

variable {body : Tm H (n+1)}

theorem Template.reindex {Δ : Ctx H m} {θ : Sub H n m}
    (h : Template S J Γ A B body) (ok : SubstMor S.R Γ Δ θ) :
    Template S J Δ (subst θ A) (subst θ B) (subst (liftSub θ) body) := by
  unfold Template at *
  simpa only [subst, liftSub_zero, subst_liftSub_wk] using h.substitute (ok.lift A)

theorem Template.apply (h : Template S J Γ A B body) (src : Typed S.R Γ t A) :
    Adapts S J Γ t A (inst0 t body) B := by
  unfold Template at h
  have act := h.substitute (SubstMor.single src)
  change Adapts S J Γ t (inst0 t (rename wk A)) (inst0 t body) (inst0 t (rename wk B)) at act
  rwa [inst0_rename_wk, inst0_rename_wk] at act

theorem Template.compose {C : Tm H n} {next : Tm H (n+1)}
    (first : Template S J Γ A B body) (second : Template S J Γ B C next) :
    Template S J Γ A C (subst (consSub body (renSub wk)) next) := by
  have source : Typed S.R (.snoc Γ A) (.var 0) (rename wk A) := .var 0
  have output := Adapts.typed first source
  have weakening : SubstMor S.R Γ (.snoc Γ A) (renSub wk) := by
    intro i
    rw [subst_renSub]
    exact .var i.succ
  have arg : Typed S.R (.snoc Γ A) body (subst (renSub wk) B) := by
    rw [subst_renSub]
    exact output
  have use := Adapts.substitute second (SubstMor.cons weakening arg)
  simp only [subst, consSub_zero, subst_consSub_rename_wk, subst_renSub] at use
  exact .chain first use

/-- Reindex the target family over a translated first projection. -/
def fibre (first family : Tm H (n+1)) : Tm H (n+1) :=
  subst (consSub first (renSub wk)) family

theorem fibre_at (first family : Tm H (n+1)) (x : Tm H n) :
    inst0 x (fibre first family) = inst0 (inst0 x first) family := by
  unfold fibre inst0
  rw [subst_comp]
  apply subst_ext
  intro i
  exact Fin.cases rfl (fun _ => rfl) i

variable {D : Tm H n} {P Q : Tm H (n+1)} {v w : H}

def onPair (p : Tm H n) (first : Tm H (n+1)) (second : Tm H (n+2)) : Tm H n :=
  .pair (inst0 (.fst p) first) (inst0 (.snd p) (subst (liftSub (subst0 (.fst p))) second))

theorem Template.pair {second : Tm H (n+2)}
    (target : Typed S.R Γ (.sigma D Q) (.head v)) (hv : S.R.isUniverse v)
    (left : Template S J Γ A D body)
    (right : Template S J (.snoc Γ A) P (fibre body Q) second)
    (src : Typed S.R Γ t (.sigma A P)) :
    Adapts S J Γ t (.sigma A P) (onPair t body second) (.sigma D Q) := by
  have a := Derivable.fstElim src
  have b := right.reindex (SubstMor.single a)
  change Template S J Γ (inst0 (.fst t) P) (inst0 (.fst t) (fibre body Q)) _ at b
  rw [fibre_at] at b
  exact .fields target hv (left.apply a) (b.apply (.sndElim src))

theorem Template.result {next : Tm H (n+2)}
    (dom : Equal S.R Γ D A (.head w)) (hw : S.R.isUniverse w)
    (target : Typed S.R Γ (.pi D Q) (.head v)) (hv : S.R.isUniverse v)
    (cod : Template S J (.snoc Γ D) P Q next) (src : Typed S.R Γ t (.pi A P)) :
    Adapts S J Γ t (.pi A P)
      (.lam (inst0 (.app (rename wk t) (.var 0)) next)) (.pi D Q) := by
  have fn : Typed S.R (.snoc Γ D) (rename wk t) (.pi (rename wk A) (rename (liftRen wk) P)) :=
    src.weaken
  have arg : Typed S.R (.snoc Γ D) (.var 0) (rename wk A) :=
    .conv (.var 0) dom.weaken hw
  have app := Derivable.appElim fn arg
  rw [under_fresh] at app
  exact .result dom hw target hv (cod.apply app)

/-- The same construction iterates at higher identities. -/
theorem Template.onPaths {x y : Tm H n}
    (map : Template S J Γ A B body) (decl : DeclaresEliminator S J v w)
    (fromTy : Typed S.R Γ A (.head v)) (toTy : Typed S.R Γ B (.head w))
    (a : Typed S.R Γ x A) (b : Typed S.R Γ y A) :
    Template S J Γ (.id A x y) (.id B (inst0 x body) (inst0 y body))
      (image J (rename wk A) (rename wk B) (rename (liftRen wk) body)
        (rename wk x) (rename wk y) (.var 0)) := by
  let T := Tm.id A x y
  have weakening : SubstMor S.R Γ (.snoc Γ T) (renSub wk) := by
    intro i
    rw [subst_renSub]
    exact .var i.succ
  have moved := map.reindex weakening
  simp only [subst_renSub, liftSub_renSub] at moved
  unfold Template
  simp only [rename, rename_inst0]
  exact .onPaths decl fromTy.weaken toTy.weaken (Adapts.typed moved (.var 0)) a.weaken b.weaken

/-- An inclusion acts on proofs by the special case where the
underlying value is unchanged. -/
theorem path_template {x y : Tm H n}
    (decl : DeclaresEliminator S J v w)
    (fromTy : Typed S.R Γ A (.head v)) (toTy : Typed S.R Γ B (.head w))
    (le : Below S.R Γ A B) (a : Typed S.R Γ x A) (b : Typed S.R Γ y A) :
    Template S J Γ (.id A x y) (.id B x y)
      (liftPath J (rename wk A) (rename wk B) (rename wk x) (rename wk y) (.var 0)) := by
  have map : Template S J Γ A B (.var 0) := .keep (Derivable.renames le (CtxRen.wk Γ _))
  exact map.onPaths decl fromTy toTy a b

end Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation.TypedEquality.Normalization.ExplicitTransport
