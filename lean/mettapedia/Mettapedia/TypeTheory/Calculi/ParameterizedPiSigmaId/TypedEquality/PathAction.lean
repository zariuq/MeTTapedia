module

public import Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.TypedEquality.Normalization.Eliminator
public import Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.TypedEquality.BetaApplication

/-!
# Identity evidence at a larger carrier

Subsuming a term, rechecking an introduction, and constructing an
action on paths are different operations. We derive the action from
the declared based eliminator, without adding an identity subtyping
rule. The source and target need not be universes themselves.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation.TypedEquality.Normalization.PathAction

open Mettapedia.TypeTheory.UniverseLevel

variable {H L : Type} [LevelOrder L] {S : Setting H L} {n m : Nat}
    {Γ : Ctx H n} {A B x y x' y' p : Tm H n}

/-- A variable keeps the identity type under which it was bound,
up to conversion of its carrier and both endpoints. -/
theorem reuse_iff (facts : FormFacts S.R S.roles) (good : CtxFormed S.R Γ) {i : Fin n}
    (entry : Γ.lookup i = .id A x y) :
    Typed S.R Γ (.var i) (.id B x' y') ↔
      TypeEq S.R Γ A B ∧ Equal S.R Γ x x' A ∧ Equal S.R Γ y y' A := by
  constructor
  · intro reuse
    have le : TypeLe S.R Γ (Γ.lookup i) (.id B x' y') := Typed.generation reuse
    rw [entry] at le
    exact TypeEq.id_injective facts (TypeLe.id_eq facts le (Typed.isType reuse good) good) good
  · rintro ⟨⟨_,hu,carrier⟩,left,right⟩
    have typed : Typed S.R Γ (.var i) (.id A x y) := entry ▸ (Derivable.var i)
    exact .conv typed (.idCong carrier hu left right) hu

/-- Reflexivity can instead be introduced directly at the target. -/
theorem recheck {R : Rules H} (step : Below R Γ A B) (value : Typed R Γ x A) :
    Typed R Γ (.refl x) (.id B x x) :=
  .reflIntro (.sub value step)

def motive (B x : Tm H n) : Tm H n :=
  .lam (.lam (.id (rename wk (rename wk B)) (rename wk (rename wk x)) (.var 1)))

def liftPath (J : DeclName) (A B x y p : Tm H n) : Tm H n :=
  appSpine (.const J) [A,x,motive B x,.refl x,y,p]

theorem different_levels (facts : FormFacts S.R S.roles) (good : CtxFormed S.R Γ)
    {i : Fin n} {u v : H} (entry : Γ.lookup i = .id (.head u) x y)
    (diff : S.levels.level u ≠ S.levels.level v) :
    ¬ Typed S.R Γ (.var i) (.id (.head v) x' y') := by
  intro useAt
  have eq := ((reuse_iff facts good entry).mp useAt).1
  exact diff (HeadSame.level S.levels (TypeEq.head_injective facts eq good)).2

abbrev paths (A x : Tm H n) : Tm H (n+1) :=
  .id (rename wk A) (rename wk x) (.var 0)

def openAt (C : Tm H (n+2)) (y p : Tm H n) : Tm H n :=
  subst (consSub p (consSub y ids)) C

variable {J : DeclName} {u v : H}

/-- Check under an endpoint and a path. The result gives both
formation and beta at every endpoint together with its own path. -/
theorem motive_at (decl : DeclaresEliminator S J u v)
    (carrier : Typed S.R Γ A (.head u)) (base : Typed S.R Γ x A)
    {C : Tm H (n+2)}
    (family : Typed S.R (.snoc (.snoc Γ A) (paths A x)) C (.head v)) :
    Typed S.R Γ (.lam (.lam C)) (motiveType A x v) ∧
    ∀ z q, Typed S.R Γ z A → Typed S.R Γ q (.id A x z) →
      Equal S.R Γ (.app (.app (.lam (.lam C)) z) q) (openAt C z q) (.head v) := by
  have path : Typed S.R (.snoc Γ A) (paths A x) (.head u) :=
    .idForm carrier.weaken decl.hu base.weaken (.var 0)
  obtain ⟨_,hv,sorted⟩ := IsType.head_of_universe (S := S)
    (Γ := .snoc (.snoc Γ A) (paths A x)) decl.hv
  obtain ⟨_,inner⟩ := S.levels.join_exists decl.hu hv
  have h₁ := (S.levels.join_level inner).1
  have T₁ := Derivable.piForm path decl.hu sorted hv inner
  obtain ⟨_,outer⟩ := S.levels.join_exists decl.hu h₁
  have h₂ := (S.levels.join_level outer).1
  have T₂ := Derivable.piForm carrier decl.hu T₁ h₁ outer
  refine ⟨.lamIntro T₂ h₂ (.lamIntro T₁ h₁ family),?_⟩
  intro z q tz tq
  have atZ : inst0 z (paths A x) = .id A x z := by
    change Tm.id (inst0 z (rename wk A)) (inst0 z (rename wk x)) z = _
    rw [inst0_rename_wk,inst0_rename_wk]
  exact betaPi_two T₂ h₂ T₁ h₁ family tz (atZ.symm ▸ tq)

def based (J : DeclName) (A x : Tm H n) (C : Tm H (n+2)) (z y p : Tm H n) : Tm H n :=
  appSpine (.const J) [A,x,.lam (.lam C),z,y,p]

theorem based_typed (decl : DeclaresEliminator S J u v)
    (carrier : Typed S.R Γ A (.head u)) (base : Typed S.R Γ x A)
    {C : Tm H (n+2)} {z : Tm H n}
    (family : Typed S.R (.snoc (.snoc Γ A) (paths A x)) C (.head v))
    (start : Typed S.R Γ z (openAt C x (.refl x)))
    (endpoint : Typed S.R Γ y A) (path : Typed S.R Γ p (.id A x y)) :
    Typed S.R Γ (based J A x C z y p) (openAt C y p) := by
  obtain ⟨P,act⟩ := motive_at decl carrier base family
  have method := Derivable.conv start (.symm (act x _ base (.reflIntro base))) decl.hv
  have empty : SubstMor S.R .nil Γ (fun i => Fin.elim0 i) := fun i => i.elim0
  have input : SubstMor S.R (elimTelescope u v) Γ
      (elimArgs A x (.lam (.lam C)) z y p) :=
    SubstMor.cons (SubstMor.cons (SubstMor.cons (SubstMor.cons (SubstMor.cons
      (SubstMor.cons empty carrier) base) P) method) endpoint) path
  exact .conv (decl.typed_app input) (act y p endpoint path) decl.hv

def target (B x : Tm H n) : Tm H (n+2) :=
  .id (rename wk (rename wk B)) (rename wk (rename wk x)) (.var 1)

theorem opens (B x y p : Tm H n) : openAt (target B x) y p = .id B x y := by
  simp only [openAt,target,subst,subst_consSub_rename_wk,subst_ids]
  rfl

/-- The action on a path of a cumulative inclusion is a derived term,
not a new conversion axiom. -/
theorem lift_typed (decl : DeclaresEliminator S J u v)
    (source : Typed S.R Γ A (.head u)) (dest : Typed S.R Γ B (.head v))
    (le : Below S.R Γ A B) (base : Typed S.R Γ x A) (endpoint : Typed S.R Γ y A)
    (path : Typed S.R Γ p (.id A x y)) :
    Typed S.R Γ (liftPath J A B x y p) (.id B x y) := by
  have ty : Typed S.R (.snoc (.snoc Γ A) (paths A x)) (target B x) (.head v) := by
    have rhs : Typed S.R (.snoc Γ A) (.var 0) (rename wk B) :=
      .sub (.var 0) (Derivable.renames le (CtxRen.wk Γ A))
    exact .idForm dest.weaken.weaken decl.hv (Typed.weaken (Typed.weaken
      (Derivable.sub base le))) rhs.weaken
  have start : Typed S.R Γ (.refl x) (openAt (target B x) x (.refl x)) := by
    rw [opens]
    exact recheck le base
  have result := based_typed decl source base ty start endpoint path
  rw [opens] at result
  exact result

/-- The transformation is natural in its context, including when
the substituted proof exposes a reflexivity redex. -/
theorem lift_subst (J : DeclName) (A B x y p : Tm H n) (σ : Sub H n m) :
    subst σ (liftPath J A B x y p) =
      liftPath J (subst σ A) (subst σ B) (subst σ x) (subst σ y) (subst σ p) := by
  simp only [liftPath,motive,subst_appSpine,List.map_cons,List.map_nil,
    subst,subst_liftSub_wk]
  rfl

theorem at_refl (decl : DeclaresEliminator S J u v) (A B x : Tm H n) :
    S.R.computation.step (liftPath J A B x x (.refl x)) (.refl x) :=
  decl.rule

theorem at_variable (decl : DeclaresEliminator S J u v) (A B x y : Tm H n) (i : Fin n) :
    Neutral S.roles (liftPath J A B x y (.var i)) ∧
      Whnf S.R S.roles (liftPath J A B x y (.var i)) := by
  have stuck : Neutral S.roles (liftPath J A B x y (.var i)) :=
    Neutral.stuck_single (before := [A,x,motive B x,.refl x,y]) (after := [])
      decl.role rfl (.var i)
  exact ⟨stuck,stuck.whnf S.shape⟩

/-- A route records the intermediate carriers. Each step must
permit all elements of its source, not just the two endpoints. -/
inductive Chain (R : Rules H) (Γ : Ctx H n) (u : H) :
    Tm H n → List (Tm H n) → Tm H n → Prop where
  | nil {A : Tm H n} : Typed R Γ A (.head u) → Chain R Γ u A [] A
  | step {A B C : Tm H n} {rest : List (Tm H n)} : Typed R Γ A (.head u) → Below R Γ A B →
      Chain R Γ u B rest C → Chain R Γ u A (B::rest) C

def along (J : DeclName) : Tm H n → List (Tm H n) → Tm H n → Tm H n → Tm H n → Tm H n
  | _,[],_,_,p => p
  | A,B::rest,x,y,p => along J B rest x y (liftPath J A B x y p)

variable {R : Rules H} {steps : List (Tm H n)}

theorem Chain.source (h : Chain R Γ u A steps B) : Typed R Γ A (.head u) := by
  cases h <;> assumption

theorem Chain.dest (h : Chain R Γ u A steps B) : Typed R Γ B (.head u) := by
  induction h <;> assumption

theorem Chain.element (h : Chain R Γ u A steps B) (tx : Typed R Γ x A) : Typed R Γ x B := by
  induction h with
  | nil => exact tx
  | step _ le _ ih => exact ih (.sub tx le)

theorem Chain.change {Δ : Ctx H m} {θ : Sub H n m}
    (h : Chain R Γ u A steps B) (typed : SubstMor R Γ Δ θ) :
    Chain R Δ u (subst θ A) (steps.map (subst θ)) (subst θ B) := by
  induction h with
  | nil t => exact .nil (t.substitute typed)
  | step t le _ ih => exact .step (t.substitute typed) (Derivable.substitutes le typed) ih

theorem along_subst (J : DeclName) (A x y p : Tm H n) (xs : List (Tm H n)) (θ : Sub H n m) :
    subst θ (along J A xs x y p) =
      along J (subst θ A) (xs.map (subst θ)) (subst θ x) (subst θ y) (subst θ p) := by
  induction xs generalizing A p <;> simp_all [along,lift_subst]

theorem Chain.action (decl : DeclaresEliminator S J u u)
    (h : Chain S.R Γ u A steps B) (tx : Typed S.R Γ x A) (ty : Typed S.R Γ y A)
    (tp : Typed S.R Γ p (.id A x y)) :
    Typed S.R Γ (along J A steps x y p) (.id B x y) := by
  induction h generalizing p with
  | nil => exact tp
  | step t le tail ih =>
    exact ih (.sub tx le) (.sub ty le) (lift_typed decl t tail.source le tx ty tp)

theorem Chain.weaken (h : Chain R Γ u A steps B) (D : Tm H n) :
    Chain R (.snoc Γ D) u (rename wk A) (steps.map (rename wk)) (rename wk B) := by
  induction h with
  | nil t => exact .nil t.weaken
  | step t le _ ih => exact .step t.weaken (Derivable.renames le (CtxRen.wk Γ D)) ih

/-- All routes compute to reflexivity on reflexive input. -/
theorem along_refl (decl : DeclaresEliminator S J u v) (A x : Tm H n)
    (steps : List (Tm H n)) (red : Reduces S.R p (.refl x)) :
    Reduces S.R (along J A steps x x p) (.refl x) := by
  induction steps generalizing A p with
  | nil => exact red
  | cons B rest ih =>
    apply ih
    have last : Reduces S.R (liftPath J A B x x p) (liftPath J A B x x (.refl x)) :=
      red.lift (fun q => liftPath J A B x x q) (fun _ _ h => .congAppArg h)
    exact last.tail (.root (at_refl decl A B x))

def under (J : DeclName) (A x : Tm H n) (xs : List (Tm H n)) : Tm H (n+2) :=
  along J (rename wk (rename wk A)) ((xs.map (rename wk)).map (rename wk))
    (rename wk (rename wk x)) (.var 1) (.var 0)

theorem under_open (J : DeclName) (A x y p : Tm H n) (xs : List (Tm H n)) :
    openAt (under J A x xs) y p = along J A xs x y p := by
  simp only [openAt,under,along_subst,subst_consSub_rename_wk,subst_ids,
    List.map_map,Function.comp_def,subst]
  simp [consSub]
  rfl

theorem under_typed (decl : DeclaresEliminator S J u u)
    (h : Chain S.R Γ u A steps B) (tx : Typed S.R Γ x A) :
    Typed S.R (.snoc (.snoc Γ A) (paths A x)) (under J A x steps) (target B x) := by
  have move := (h.weaken A).weaken (paths A x)
  exact move.action decl tx.weaken.weaken (.var 1) (.var 0)

def comparison (J : DeclName) (A B x : Tm H n)
    (xs ys : List (Tm H n)) : Tm H (n+2) :=
  .id (target B x) (under J A x xs) (under J A x ys)

theorem comparison_open (J : DeclName) (A B x y p : Tm H n) (xs ys : List (Tm H n)) :
    openAt (comparison J A B x xs ys) y p =
      .id (.id B x y) (along J A xs x y p) (along J A ys x y p) := by
  change Tm.id (openAt (target B x) y p) (openAt (under J A x xs) y p)
    (openAt (under J A x ys) y p) = _
  rw [opens,under_open,under_open]

/-- Parallel routes over cumulative inclusions agree propositionally.
The witness compares the two programs on the *same* input proof.
The statement does not compare arbitrary proofs of the same identity. -/
theorem coherent (decl : DeclaresEliminator S J u u) (facts : FormFacts S.R S.roles)
    (roots : RootPreserving S.R) (heads : HeadPreserving S.R)
    (good : CtxFormed S.R Γ) {xs ys : List (Tm H n)}
    (left : Chain S.R Γ u A xs B) (right : Chain S.R Γ u A ys B)
    (tx : Typed S.R Γ x A) (ty : Typed S.R Γ y A) (tp : Typed S.R Γ p (.id A x y)) :
    Typed S.R Γ (based J A x (comparison J A B x xs ys) (.refl (.refl x)) y p)
      (.id (.id B x y) (along J A xs x y p) (along J A ys x y p)) := by
  let Δ := Ctx.snoc (.snoc Γ A) (paths A x)
  have shape : Typed S.R Δ (target B x) (.head u) := by
    have e := (left.weaken A).element (x := .var 0) (.var 0)
    exact .idForm left.dest.weaken.weaken decl.hu (left.element tx).weaken.weaken e.weaken
  have family : Typed S.R Δ (comparison J A B x xs ys) (.head u) :=
    .idForm shape decl.hu (under_typed decl left tx) (under_typed decl right tx)
  have eq {rs} (h : Chain S.R Γ u A rs B) :
      Equal S.R Γ (along J A rs x x (.refl x)) (.refl x) (.id B x x) :=
    (Reduces.preserve (S := S) facts roots heads good (along_refl decl A x rs .refl)
      (h.action decl tx tx (.reflIntro tx))).2
  have start : Typed S.R Γ (.refl (.refl x))
      (openAt (comparison J A B x xs ys) x (.refl x)) := by
    rw [comparison_open]
    have atB := left.element tx
    have idB := Derivable.idForm left.dest decl.hu atB atB
    exact .conv (.reflIntro (.reflIntro atB))
      (.idCong (.refl idB) decl.hu (eq left).symm (eq right).symm) decl.hu
  have result := based_typed decl left.source tx family start ty tp
  rw [comparison_open] at result
  exact result

end Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation.TypedEquality.Normalization.PathAction
