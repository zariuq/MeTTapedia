module

public import Mettapedia.Languages.Lean.Spec.Versions.FamilyPermissions
public import Mettapedia.Languages.Lean.Spec.Versions.Unique

/-!
# Typed conversion with revision-specific permissions

A conversion rule must account for the permissions it uses. This applies
recursively to its premises. Checking only the head symbols of a proposed
equality would miss the computation hidden in a conversion of types.

The common terms already include native projections. Revised literal observations are
separate from the earlier character-list reduction. A theory contains the signatures and
the origins of its equations. For a revised signature only qualified
recursor equations and the quotient equation may compute. Structure eta
has its own rule using native projections.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.Lean.Spec.Revision

open Lean4Lean
open _root_.Lean (Name DefinitionSafety)

/-- Keep the source of a computation rule. For a recursor the relevant
family is the inductive head of the actual major domain. -/
inductive Origin
  | legacy
  | quotient
  | recursor (family : Name)

structure Theory where
  revision : Revision
  earlierGuard : ProjGuardPolicy
  env : Env
  index : Layout.Permissions
  registered : Origin → Equation → Prop

namespace Theory

def visible (t : Theory) := t.revision.visible t.env

def guard (t : Theory) := match t.revision with
  | .v436 => t.earlierGuard
  | .v438 => ProjGuardPolicy.semEqZero

def allow (t : Theory) (feature : Features → Bool) (n : Name) : Bool :=
  t.revision == .v436 || (t.index n).any feature

def fieldGuard (t : Theory) (s f : VLevel) : Prop :=
  match t.revision with
  | .v436 => projFieldAllowed t.earlierGuard s f
  | .v438 => FieldGuard.Pointwise s f

theorem field_sound {t : Theory} {s f : VLevel} (h : t.fieldGuard s f) :
    projFieldAllowed t.guard s f := by
  unfold fieldGuard at h
  unfold guard
  generalize t.revision = v at h ⊢
  cases v with
  | v436 => exact h
  | v438 => exact FieldGuard.Pointwise.semantic h

def enabled (t : Theory) (df : Equation) : Origin → Prop
  | .legacy => t.revision = .v436
  | .quotient => t.revision = .v438 ∧ t.revision.Installed t.env ∧ df = quotEqn
  | .recursor n => t.revision = .v438 ∧ t.allow Features.large n

def equations (t : Theory) (df : Equation) : Prop :=
  ∃ o, t.registered o df ∧ t.enabled df o

def legacy (pg : ProjGuardPolicy) (E : Env) (eqs : Equation → Prop) : Theory :=
  ⟨.v436,pg,E,fun _ => none,fun o df => o = .legacy ∧ eqs df⟩

theorem legacy_equations (pg : ProjGuardPolicy) (E : Env) (eqs : Equation → Prop) :
    (legacy pg E eqs).equations = eqs := by
  funext df
  exact propext ⟨fun ⟨_,r,_⟩ => r.2,fun h => ⟨.legacy,⟨rfl,h⟩,rfl⟩⟩

theorem revised_allow {t : Theory} (newer : t.revision = .v438) (feat : Features → Bool) (n : Name) :
    t.allow feat n = true ↔ ∃ a, t.index n = some a ∧ feat a = true := by
  simp [allow,newer,Option.any_eq_true]

end Theory

/-- Conversion and typing under one fixed signature and revision.
The core rules are those of `TypedDefEq`. Delta observes the revision's
view and extra computation requires a registered and enabled law. -/
inductive Derives (t : Theory) (U : Nat) (safety : DefinitionSafety) :
    List LocalDecl → Expr → Expr → Expr → Prop where
  | bvar {Γ i A} :
      LocalTyLookup Γ i A →
      Derives t U safety Γ (.bvar i) (.bvar i) A
  | symm {Γ e₁ e₂ A} :
      Derives t U safety Γ e₁ e₂ A →
      Derives t U safety Γ e₂ e₁ A
  | trans {Γ e₁ e₂ e₃ A} :
      Derives t U safety Γ e₁ e₂ A →
      Derives t U safety Γ e₂ e₃ A →
      Derives t U safety Γ e₁ e₃ A
  | sortDF {Γ l l'} :
      l.WF U → l'.WF U → l ≈ l' →
      Derives t U safety Γ (.sort l) (.sort l') (.sort (.succ l))
  | constDF {Γ c ci ls ls'} :
      t.visible.lookup c = some ci →
      constAllowed safety ci →
      ci.type.LevelWF ci.uvars →
      (∀ l ∈ ls, l.WF U) →
      (∀ l ∈ ls', l.WF U) →
      ls.length = ci.uvars →
      List.Forall₂ (· ≈ ·) ls ls' →
      Derives t U safety Γ (.const c ls) (.const c ls') (ci.type.instL ls)
  | appDF {Γ f f' a a' A B} :
      Derives t U safety Γ f f' (.forallE A B) →
      Derives t U safety Γ a a' A →
      Derives t U safety Γ (.app f a) (.app f' a') (B.inst a)
  | lamDF {Γ A A' u body body' B} :
      Derives t U safety Γ A A' (.sort u) →
      Derives t U safety (.cdecl A :: Γ) body body' B →
      Derives t U safety Γ (.lam A body) (.lam A' body') (.forallE A B)
  | forallEDF {Γ A A' u body body' v} :
      Derives t U safety Γ A A' (.sort u) →
      Derives t U safety (.cdecl A :: Γ) body body' (.sort v) →
      Derives t U safety Γ (.forallE A body) (.forallE A' body') (.sort (.imax u v))
  | defeqDF {Γ A B u e₁ e₂} :
      Derives t U safety Γ A B (.sort u) →
      Derives t U safety Γ e₁ e₂ A →
      Derives t U safety Γ e₁ e₂ B
  | beta {Γ A e e' B} :
      Derives t U safety (.cdecl A :: Γ) e e B →
      Derives t U safety Γ e' e' A →
      Derives t U safety Γ (.app (.lam A e) e') (e.inst e') (B.inst e')
  | eta {Γ A B e} :
      Derives t U safety Γ e e (.forallE A B) →
      Derives t U safety Γ (.lam A (.app e.lift (.bvar 0))) e (.forallE A B)
  | proofIrrel {Γ p h h'} :
      Derives t U safety Γ p p (.sort .zero) →
      Derives t U safety Γ h h p →
      Derives t U safety Γ h' h' p →
      Derives t U safety Γ h h' p
  | delta {Γ c ci val ls} :
      t.visible.lookup c = some ci →
      constAllowed safety ci →
      ci.deltaValue? = some val →
      ci.type.LevelWF ci.uvars →
      val.LevelWF ci.uvars →
      (∀ l ∈ ls, l.WF U) →
      ls.length = ci.uvars →
      Derives t U safety Γ (.const c ls) (val.instL ls) (ci.type.instL ls)
  | extra {Γ df ls} :
      t.equations df →
      eqAllowed safety df →
      df.lhs.LevelWF df.uvars →
      df.rhs.LevelWF df.uvars →
      df.type.LevelWF df.uvars →
      (∀ l ∈ ls, l.WF U) →
      ls.length = df.uvars →
      Derives t U safety Γ (df.lhs.instL ls) (df.rhs.instL ls) (df.type.instL ls)
  | bvarZeta {Γ i val ty} :
      LocalValLookup Γ i val ty →
      Derives t U safety Γ (.bvar i) val ty
  | letDF {Γ A A' u v v' b b' B} :
      Derives t U safety Γ A A' (.sort u) →
      Derives t U safety Γ v v' A →
      Derives t U safety (.ldecl A v :: Γ) b b' B →
      Derives t U safety Γ (.letE A v b) (.letE A' v' b') (B.inst v)
  | zeta {Γ A v b B} :
      Derives t U safety Γ v v A →
      Derives t U safety (.ldecl A v :: Γ) b b B →
      Derives t U safety Γ (.letE A v b) (b.inst v) (B.inst v)
  | natLitDF {Γ n} :
      t.visible.lookup natName = some natInductInfo →
      Derives t U safety Γ (natLitToConstructor n) (natLitToConstructor n)
        (.const natName []) →
      Derives t U safety Γ (.lit (.natVal n)) (natLitToConstructor n)
        (.const natName [])
  | strLitDF {Γ s} :
      t.revision = .v436 →
      (∃ ci, t.visible.lookup stringName = some ci ∧ constAllowed safety ci) →
      Derives t U safety Γ (strLitToConstructor s) (strLitToConstructor s)
        (.const stringName []) →
      Derives t U safety Γ (.lit (.strVal s)) (strLitToConstructor s)
        (.const stringName [])
  | projDF {Γ tn indU T nP nI nN allNms isRec isRefl uInd ctorNm ctorU nF uCtor
            i ls params indices s₁ s₂ fieldLvl fieldTy}
      {ΓT ΔC : List Expr} {lT vT : VLevel} {BC : Expr}
      {rTys stepDoms stepBodies : List Expr} {finalBody : Expr} :
      t.allow Features.projections tn →
      t.visible.lookup tn =
        some (.inductInfo tn indU T nP nI nN allNms [ctorNm] isRec isRefl uInd) →
      t.visible.lookup ctorNm = some (.ctorInfo ctorNm ctorU (Expr.forallTel ΔC BC) tn 0 nP nF uCtor) →
      T.ArityForm indU (nP + nI) ΓT lT →
      (T.arity? (nP + nI) = none →
        Derives t U safety Γ (T.instL ls) ((Expr.forallTel ΓT (.sort lT)).instL ls) (.sort vT)) →
      ΔC.length = nP + nF →
      i < nF →
      params.length = nP →
      indices.length = nI →
      ls.length = indU →
      ls.length = ctorU →
      (∀ l ∈ ls, l.WF U) →
      (Expr.forallTel ΔC BC).LevelWF ctorU →
      Derives t U safety Γ
        ((Expr.const tn ls).appN (params ++ indices))
        ((Expr.const tn ls).appN (params ++ indices))
        (.sort (lT.inst ls)) →
      Derives t U safety Γ s₁ s₂ ((Expr.const tn ls).appN (params ++ indices)) →
      rTys.length = nP + i + 1 →
      stepDoms.length = nP + i →
      stepBodies.length = nP + i →
      rTys[0]? = some ((Expr.forallTel ΔC BC).instL ls) →
      (∀ k : Fin (nP + i),
        rTys[k.val]? = some (.forallE (stepDoms.getD k.val (.sort .zero))
          (stepBodies.getD k.val (.sort .zero)))) →
      (∀ k : Fin (nP + i),
        rTys[k.val + 1]? = some ((stepBodies.getD k.val (.sort .zero)).inst
          ((params ++ (List.range i).map (fun j => Expr.proj tn j s₁)).getD k.val
            (.sort .zero)))) →
      (∀ k : Fin (nP + i),
        nP ≤ k.val → ¬ projStructNeverProp t.guard (lT.inst ls) →
        (stepBodies.getD k.val (.sort .zero)).hasLooseBVar 0 = true →
        Derives t U safety Γ
          (stepDoms.getD k.val (.sort .zero)) (stepDoms.getD k.val (.sort .zero)) (.sort .zero)) →
      rTys[nP + i]? = some (.forallE fieldTy finalBody) →
      Derives t U safety Γ fieldTy fieldTy (.sort fieldLvl) →
      t.fieldGuard (lT.inst ls) fieldLvl →
      Derives t U safety Γ (.proj tn i s₁) (.proj tn i s₂) fieldTy
  | projBeta {Γ tn indU T nP nI nN allNms isRec isRefl uInd ctorNm ctorU nF uCtor
              i ls args fieldTy val}
      {ΔC : List Expr} {BC : Expr} {aTys aDoms aBodies : List Expr} :
      t.allow Features.projections tn →
      t.visible.lookup tn =
        some (.inductInfo tn indU T nP nI nN allNms [ctorNm] isRec isRefl uInd) →
      t.visible.lookup ctorNm = some (.ctorInfo ctorNm ctorU (Expr.forallTel ΔC BC) tn 0 nP nF uCtor) →
      ΔC.length = nP + nF →
      ls.length = ctorU →
      i < nF →
      args.length = nP + nF →
      args[nP + i]? = some val →
      aTys.length = nP + nF + 1 →
      aDoms.length = nP + nF →
      aBodies.length = nP + nF →
      aTys[0]? = some ((Expr.forallTel ΔC BC).instL ls) →
      (∀ k : Fin (nP + nF),
        aTys[k.val]? = some (.forallE (aDoms.getD k.val (.sort .zero))
          (aBodies.getD k.val (.sort .zero)))) →
      (∀ k : Fin (nP + nF),
        aTys[k.val + 1]? = some ((aBodies.getD k.val (.sort .zero)).inst
          (args.getD k.val (.sort .zero)))) →
      (∀ k : Fin (nP + nF),
        Derives t U safety Γ
          (args.getD k.val (.sort .zero)) (args.getD k.val (.sort .zero))
          (aDoms.getD k.val (.sort .zero))) →
      Derives t U safety Γ
        (.proj tn i ((Expr.const ctorNm ls).appN args))
        (.proj tn i ((Expr.const ctorNm ls).appN args))
        fieldTy →
      Derives t U safety Γ val val fieldTy →
      Derives t U safety Γ (.proj tn i ((Expr.const ctorNm ls).appN args)) val fieldTy
  | structEta {Γ tn indU T nP nN allNms isRefl uInd ctorNm ctorU nF uCtor ls params e}
      {ΔC : List Expr} {BC : Expr} :
      t.allow Features.eta tn →
      t.visible.lookup tn =
        some (.inductInfo tn indU T nP 0 nN allNms [ctorNm] false isRefl uInd) →
      t.visible.lookup ctorNm = some (.ctorInfo ctorNm ctorU (Expr.forallTel ΔC BC) tn 0 nP nF uCtor) →
      ΔC.length = nP + nF →
      ls.length = indU →
      params.length = nP →
      Derives t U safety Γ e e ((Expr.const tn ls).appN params) →
      Derives t U safety Γ
        ((Expr.const ctorNm ls).appN
          (params ++ (List.range nF).map (fun j => Expr.proj tn j e)))
        ((Expr.const ctorNm ls).appN
          (params ++ (List.range nF).map (fun j => Expr.proj tn j e)))
        ((Expr.const tn ls).appN params) →
      Derives t U safety Γ e
        ((Expr.const ctorNm ls).appN
          (params ++ (List.range nF).map (fun j => Expr.proj tn j e)))
        ((Expr.const tn ls).appN params)
  | unique {Γ A x y} :
      t.revision = .v438 →
      Derives t U safety Γ x x A →
      Derives t U safety Γ y y A →
      Derives t U safety (GenericPair.context Γ A) (.bvar 1) (.bvar 0) (A.liftN 2) →
      Derives t U safety Γ x y A

/-- **Projection typing where the type former's declared type is written as a telescope over a
sort**: the form of `Derives.projDF` in which nothing is asked of that type. -/
theorem Derives.projLiteral {t : Theory} {U : Nat} {safety : DefinitionSafety} {Γ : List LocalDecl}
    {tn : Name} {indU nP nI nN : Nat} {allNms : List Name} {isRec isRefl uInd : Bool}
    {ctorNm : Name} {ctorU nF : Nat} {uCtor : Bool} {i : Nat} {ls : List VLevel}
    {params indices : List Expr} {s₁ s₂ : Expr} {fieldLvl : VLevel} {fieldTy : Expr}
    {ΓT ΔC : List Expr} {lT : VLevel} {BC : Expr} {rTys stepDoms stepBodies : List Expr}
    {finalBody : Expr}
    (grant : t.allow Features.projections tn)
    (hl : t.visible.lookup tn = some (.inductInfo tn indU (Expr.forallTel ΓT (.sort lT)) nP nI nN
      allNms [ctorNm] isRec isRefl uInd))
    (hlc : t.visible.lookup ctorNm =
      some (.ctorInfo ctorNm ctorU (Expr.forallTel ΔC BC) tn 0 nP nF uCtor))
    (hΓT : ΓT.length = nP + nI) (hΔC : ΔC.length = nP + nF) (hi : i < nF)
    (hparams : params.length = nP) (hindices : indices.length = nI)
    (hls1 : ls.length = indU) (hls2 : ls.length = ctorU) (hlsScope : ∀ l ∈ ls, l.WF U)
    (hctorScope : (Expr.forallTel ΔC BC).LevelWF ctorU)
    (hsort : Derives t U safety Γ ((Expr.const tn ls).appN (params ++ indices))
      ((Expr.const tn ls).appN (params ++ indices)) (.sort (lT.inst ls)))
    (hs : Derives t U safety Γ s₁ s₂ ((Expr.const tn ls).appN (params ++ indices)))
    (hrl : rTys.length = nP + i + 1) (hdl : stepDoms.length = nP + i)
    (hbl : stepBodies.length = nP + i)
    (hr0 : rTys[0]? = some ((Expr.forallTel ΔC BC).instL ls))
    (hsteps : ∀ k : Fin (nP + i),
      rTys[k.val]? = some (.forallE (stepDoms.getD k.val (.sort .zero))
        (stepBodies.getD k.val (.sort .zero))))
    (hnext : ∀ k : Fin (nP + i),
      rTys[k.val + 1]? = some ((stepBodies.getD k.val (.sort .zero)).inst
        ((params ++ (List.range i).map (fun j => Expr.proj tn j s₁)).getD k.val (.sort .zero))))
    (hdep : ∀ k : Fin (nP + i),
      nP ≤ k.val → ¬ projStructNeverProp t.guard (lT.inst ls) →
      (stepBodies.getD k.val (.sort .zero)).hasLooseBVar 0 = true →
      Derives t U safety Γ (stepDoms.getD k.val (.sort .zero)) (stepDoms.getD k.val (.sort .zero))
        (.sort .zero))
    (hfin : rTys[nP + i]? = some (.forallE fieldTy finalBody))
    (hfield : Derives t U safety Γ fieldTy fieldTy (.sort fieldLvl))
    (hallowed : t.fieldGuard (lT.inst ls) fieldLvl) :
    Derives t U safety Γ (.proj tn i s₁) (.proj tn i s₂) fieldTy :=
  .projDF (vT := .zero) grant hl hlc (.literal hΓT)
    (fun h => nomatch (Expr.arity?_literal hΓT).symm.trans h)
    hΔC hi hparams hindices hls1 hls2 hlsScope hctorScope hsort hs hrl hdl hbl hr0 hsteps hnext hdep
    hfin hfield hallowed

namespace Derives

variable {t : Theory} {U : Nat} {s : DefinitionSafety} {Γ : List LocalDecl}
    {x y T : Expr} {pg : ProjGuardPolicy} {E : Env} {eqs : Equation → Prop}

/-- Forgetting permissions gives a typed judgment over the *selected*
records and equations. The universe of quotients and the recursor types
in those records are not changed by forgetting. -/
theorem forget (closed : t.revision = .v438 → EnvClosed t.visible t.equations)
    (proof : Derives t U s Γ x y T) :
    TypedDefEq true t.guard t.visible t.equations U s Γ x y T := by
  induction proof with
  | bvar h => exact .bvar h
  | symm _ ih => exact .symm ih
  | trans _ _ ih1 ih2 => exact .trans ih1 ih2
  | sortDF h1 h2 h3 => exact .sortDF h1 h2 h3
  | constDF h1 h2 h3 h4 h5 h6 h7 => exact .constDF h1 h2 h3 h4 h5 h6 h7
  | appDF _ _ ihf iha => exact .appDF ihf iha
  | lamDF _ _ ihA ihb => exact .lamDF ihA ihb
  | forallEDF _ _ ihA ihB => exact .forallEDF ihA ihB
  | defeqDF _ _ ihAB ihe => exact .defeqDF ihAB ihe
  | beta _ _ ihe iha => exact .beta ihe iha
  | eta _ ihe => exact .eta ihe
  | proofIrrel _ _ _ ihp ih1 ih2 => exact .proofIrrel ihp ih1 ih2
  | delta h1 h2 h3 h4 h5 h6 h7 => exact .delta h1 h2 h3 h4 h5 h6 h7
  | extra h1 h2 h3 h4 h5 h6 h7 => exact .extra h1 h2 h3 h4 h5 h6 h7
  | bvarZeta h2 => exact .bvarZeta rfl h2
  | letDF _ _ _ ihA ihv ihb => exact .letDF rfl ihA ihv ihb
  | zeta _ _ ihv ihb => exact .zeta rfl ihv ihb
  | natLitDF hn _ ih => exact .natLitDF rfl hn ih
  | strLitDF _ hs _ ih => exact .strLitDF rfl hs ih
  | projDF _ hl hlc hΓT _ hΔC hi hparams hindices hls1 hls2 hlsScope hctorScope _ _
      hrTys hstepDoms hstepBodies hr0 hsteps hrnext _ hfinal _ hallowed
      ihT ihsort ihs ihdep ihfield =>
    exact .projDF rfl hl hlc hΓT ihT hΔC hi hparams hindices hls1 hls2 hlsScope hctorScope
      ihsort ihs hrTys hstepDoms hstepBodies hr0 hsteps hrnext ihdep hfinal ihfield
      (Theory.field_sound hallowed)
  | projBeta _ hl hlc hΔC hls hi hargs hval haTys haDoms haBodies ha0 hasteps hanext
      _ _ _ ihargs ih1 ih2 =>
    exact .projBeta rfl hl hlc hΔC hls hi hargs hval haTys haDoms haBodies ha0 hasteps
      hanext ihargs ih1 ih2
  | structEta _ hl hlc hΔC hls hparams _ _ ihe ihs =>
    exact .structEta rfl hl hlc hΔC hls hparams ihe ihs
  | unique rev _ _ _ lhs rhs generic =>
    exact GenericPair.specialize (closed rev) generic lhs rhs

theorem ofEarlier (proof : TypedDefEq true pg E eqs U s Γ x y T) :
    Derives (.legacy pg E eqs) U s Γ x y T := by
  induction proof with
  | bvar h => exact .bvar h
  | symm _ ih => exact .symm ih
  | trans _ _ ih1 ih2 => exact .trans ih1 ih2
  | sortDF h1 h2 h3 => exact .sortDF h1 h2 h3
  | constDF h1 h2 h3 h4 h5 h6 h7 => exact .constDF h1 h2 h3 h4 h5 h6 h7
  | appDF _ _ ihf iha => exact .appDF ihf iha
  | lamDF _ _ ihA ihb => exact .lamDF ihA ihb
  | forallEDF _ _ ihA ihB => exact .forallEDF ihA ihB
  | defeqDF _ _ ihAB ihe => exact .defeqDF ihAB ihe
  | beta _ _ ihe iha => exact .beta ihe iha
  | eta _ ihe => exact .eta ihe
  | proofIrrel _ _ _ ihp ih1 ih2 => exact .proofIrrel ihp ih1 ih2
  | delta h1 h2 h3 h4 h5 h6 h7 => exact .delta h1 h2 h3 h4 h5 h6 h7
  | extra h1 h2 h3 h4 h5 h6 h7 => exact .extra ⟨.legacy,⟨rfl,h1⟩,rfl⟩ h2 h3 h4 h5 h6 h7
  | bvarZeta _ h2 => exact .bvarZeta h2
  | letDF _ _ _ _ ihA ihv ihb => exact .letDF ihA ihv ihb
  | zeta _ _ _ ihv ihb => exact .zeta ihv ihb
  | natLitDF _ hn _ ih => exact .natLitDF hn ih
  | strLitDF _ hs _ ih => exact .strLitDF rfl hs ih
  | projDF _ hl hlc hΓT _ hΔC hi hparams hindices hls1 hls2 hlsScope hctorScope _ _
      hrTys hstepDoms hstepBodies hr0 hsteps hrnext _ hfinal _ hallowed
      ihT ihsort ihs ihdep ihfield =>
    exact .projDF rfl hl hlc hΓT ihT hΔC hi hparams hindices hls1 hls2 hlsScope hctorScope
      ihsort ihs hrTys hstepDoms hstepBodies hr0 hsteps hrnext ihdep hfinal ihfield
      hallowed
  | projBeta _ hl hlc hΔC hls hi hargs hval haTys haDoms haBodies ha0 hasteps hanext
      _ _ _ ihargs ih1 ih2 =>
    exact .projBeta rfl hl hlc hΔC hls hi hargs hval haTys haDoms haBodies ha0 hasteps
      hanext ihargs ih1 ih2
  | structEta _ hl hlc hΔC hls hparams _ _ ihe ihs =>
    exact .structEta rfl hl hlc hΔC hls hparams ihe ihs

theorem legacy_iff :
    Derives (.legacy pg E eqs) U s Γ x y T ↔ TypedDefEq true pg E eqs U s Γ x y T := by
  refine ⟨fun h => ?_,ofEarlier⟩
  have erased := h.forget (by simp [Theory.legacy])
  rw [Theory.legacy_equations] at erased
  exact erased

end Derives

end Mettapedia.Languages.Lean.Spec.Revision
