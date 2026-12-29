module

public import Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.ConstantExpansion
public import Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.TypedEquality.Normalization.CheckingAlgorithm

/-!
# Local agreement of dependent checkers

Two signatures may disagree outside a set of names. The chosen part
must contain the dependencies of its declarations, and root reduction
there must agree and stay inside it. These conditions suffice for the
same reductions and conversion judgments under binders. A neutral term
and a synthesis question have output types, so closure of those outputs
has to be proved during the comparison.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation.TypedEquality.Normalization

open ConstantExpansion (constantNames constantNames_rename constantNames_liftClosed)

variable {H : Type} {n m : ℕ} {R S : Rules H} {p : DeclName → Prop}

def UsesOnly (p : DeclName → Prop) (x : Tm H n) : Prop :=
  ∀ c ∈ constantNames x, p c

def ContextUses (p : DeclName → Prop) (Γ : Ctx H n) : Prop :=
  ∀ i, UsesOnly p (Γ.lookup i)

namespace UsesOnly

variable {a b t : Tm H n} {B : Tm H (n+1)}

theorem var (i : Fin n) : UsesOnly p (Tm.var (Head := H) i) := by
  simp [UsesOnly,constantNames]

theorem head (h : H) : UsesOnly p (Tm.head (n := n) h) := by
  simp [UsesOnly,constantNames]

theorem const {k : DeclName} : UsesOnly p (Tm.const (Head := H) (n := n) k) ↔ p k := by
  simp [UsesOnly,constantNames]

theorem pi : UsesOnly p (.pi a B) ↔ UsesOnly p a ∧ UsesOnly p B := by
  simp [UsesOnly,constantNames,or_imp,forall_and]

theorem sigma : UsesOnly p (.sigma a B) ↔ UsesOnly p a ∧ UsesOnly p B := by
  simp [UsesOnly,constantNames,or_imp,forall_and]

theorem id : UsesOnly p (.id t a b) ↔ UsesOnly p t ∧ UsesOnly p a ∧ UsesOnly p b := by
  simp [UsesOnly,constantNames,or_imp,forall_and]

theorem app : UsesOnly p (.app a b) ↔ UsesOnly p a ∧ UsesOnly p b := by
  simp [UsesOnly,constantNames,or_imp,forall_and]

theorem pair : UsesOnly p (.pair a b) ↔ UsesOnly p a ∧ UsesOnly p b := by
  simp [UsesOnly,constantNames,or_imp,forall_and]

theorem rename (x : UsesOnly p a) (ρ : Ren n m) : UsesOnly p (Presentation.rename ρ a) := by
  simpa only [UsesOnly,constantNames_rename] using x

theorem lift {x : Tm H 0} (ok : UsesOnly p x) : UsesOnly p (n := n) (liftClosed x) :=
  ok.rename Fin.elim0

private theorem under {σ : Sub H n m} (ok : ∀ i, UsesOnly p (σ i)) :
    ∀ i, UsesOnly p (liftSub σ i) := by
  intro i
  cases i using Fin.cases with
  | zero => exact var 0
  | succ i => exact (ok i).rename wk

theorem substitute (x : UsesOnly p a) {σ : Sub H n m} (ok : ∀ i, UsesOnly p (σ i)) :
    UsesOnly p (subst σ a) := by
  induction a generalizing m with
  | var i => exact ok i
  | const | head => exact x
  | pi _ _ l r => exact pi.mpr ⟨l (pi.mp x).1 ok, r (pi.mp x).2 (under ok)⟩
  | sigma _ _ l r => exact sigma.mpr ⟨l (sigma.mp x).1 ok, r (sigma.mp x).2 (under ok)⟩
  | id _ _ _ l c r =>
    obtain ⟨hl,hc,hr⟩ := id.mp x
    exact id.mpr ⟨l hl ok,c hc ok,r hr ok⟩
  | lam _ ih => exact ih x (under ok)
  | app _ _ l r => exact app.mpr ⟨l (app.mp x).1 ok, r (app.mp x).2 ok⟩
  | pair _ _ l r => exact pair.mpr ⟨l (pair.mp x).1 ok, r (pair.mp x).2 ok⟩
  | fst _ ih | snd _ ih | refl _ ih => exact ih x ok

theorem inst (x : UsesOnly p a) (body : UsesOnly p B) : UsesOnly p (inst0 a B) := by
  refine body.substitute (σ := subst0 a) ?_
  intro i
  cases i using Fin.cases with
  | zero => exact x
  | succ i => exact var i

theorem typed {Γ : Ctx H n} (known : Typed R Γ a t) :
    UsesOnly (fun c => (R.constantType c).isSome) a := by
  induction a with
  | var => exact var _
  | head => exact head _
  | const =>
    obtain ⟨T,_,d,_⟩ := Typed.generation known
    exact const.mpr (Option.isSome_iff_exists.mpr ⟨T,d⟩)
  | pi _ _ l r =>
    obtain ⟨_,_,_,x,_,y,_⟩ := Typed.generation known
    exact pi.mpr ⟨l x,r y⟩
  | sigma _ _ l r =>
    obtain ⟨_,_,_,x,_,y,_⟩ := Typed.generation known
    exact sigma.mpr ⟨l x,r y⟩
  | id _ _ _ l c r =>
    obtain ⟨_,x,_,y,z,_⟩ := Typed.generation known
    exact id.mpr ⟨l x,c y,r z⟩
  | lam _ ih =>
    obtain ⟨_,_,_,_,_,b,_⟩ := Typed.generation known
    exact ih b
  | app _ _ l r =>
    obtain ⟨_,_,x,y,_⟩ := Typed.generation known
    exact app.mpr ⟨l x,r y⟩
  | pair _ _ l r =>
    obtain ⟨_,_,_,_,_,x,y,_⟩ := Typed.generation known
    exact pair.mpr ⟨l x,r y⟩
  | fst _ ih | snd _ ih =>
    obtain ⟨_,_,x,_⟩ := Typed.generation known
    exact ih x
  | refl _ ih =>
    obtain ⟨_,x,_⟩ := Typed.generation known
    exact ih x

end UsesOnly

theorem ContextUses.snoc {Γ : Ctx H n} {A : Tm H n} (ctx : ContextUses p Γ)
    (dom : UsesOnly p A) : ContextUses p (.snoc Γ A) := by
  intro i
  cases i using Fin.cases with
  | zero => exact dom.rename wk
  | succ i => exact (ctx i).rename wk

theorem ContextUses.formed {Γ : Ctx H n} (wf : CtxFormed R Γ) :
    ContextUses (fun c => (R.constantType c).isSome) Γ := by
  induction wf with
  | nil => exact fun i => Fin.elim0 i
  | snoc _ h ih =>
    obtain ⟨_,_,d⟩ := h
    exact ih.snoc (UsesOnly.typed d)

/-- Agreement at the primitive rules. Only computations starting
inside the selected language must agree. -/
structure LocalAgreement (R S : Rules H) (p : DeclName → Prop) : Prop where
  headTyping : R.headTyping = S.headTyping
  isUniverse : R.isUniverse = S.isUniverse
  headEq : R.headEq = S.headEq
  join : R.join = S.join
  cumulative : R.cumulative = S.cumulative
  lookup : ∀ k, p k → R.constantType k = S.constantType k
  declared : ∀ {k A}, p k → R.constantType k = some A → UsesOnly p A
  root : ∀ {n} {a b : Tm H n}, UsesOnly p a →
    (R.computation.step a b ↔ S.computation.step a b)
  stays : ∀ {n} {a b : Tm H n}, UsesOnly p a → R.computation.step a b → UsesOnly p b

namespace LocalAgreement

variable (h : LocalAgreement R S p)
include h

theorem symm : LocalAgreement S R p where
  headTyping := h.headTyping.symm
  isUniverse := h.isUniverse.symm
  headEq := h.headEq.symm
  join := h.join.symm
  cumulative := h.cumulative.symm
  lookup k hk := (h.lookup k hk).symm
  declared := fun {k _} hk eq => h.declared hk ((h.lookup k hk).trans eq)
  root := fun known => (h.root known).symm
  stays := fun known r => h.stays known ((h.root known).mpr r)

theorem step {a b : Tm H n} (d : StepCore R.computation R.headEq a b) (old : UsesOnly p a) :
    StepCore S.computation S.headEq a b ∧ UsesOnly p b := by
  induction d with
  | betaPi body x =>
    obtain ⟨body',x'⟩ := UsesOnly.app.mp old
    exact ⟨.betaPi body x, x'.inst body'⟩
  | betaSigmaFst a b => exact ⟨.betaSigmaFst a b,(UsesOnly.pair.mp old).1⟩
  | betaSigmaSnd a b => exact ⟨.betaSigmaSnd a b,(UsesOnly.pair.mp old).2⟩
  | head eq => exact ⟨.head (h.headEq ▸ eq),.head _⟩
  | root act => exact ⟨.root ((h.root old).mp act),h.stays old act⟩
  | congPiDom _ ih =>
    obtain ⟨x,y⟩ := UsesOnly.pi.mp old
    exact ⟨.congPiDom (ih x).1, UsesOnly.pi.mpr ⟨(ih x).2,y⟩⟩
  | congPiCod _ ih =>
    obtain ⟨x,y⟩ := UsesOnly.pi.mp old
    exact ⟨.congPiCod (ih y).1, UsesOnly.pi.mpr ⟨x,(ih y).2⟩⟩
  | congSigmaDom _ ih =>
    obtain ⟨x,y⟩ := UsesOnly.sigma.mp old
    exact ⟨.congSigmaDom (ih x).1, UsesOnly.sigma.mpr ⟨(ih x).2,y⟩⟩
  | congSigmaCod _ ih =>
    obtain ⟨x,y⟩ := UsesOnly.sigma.mp old
    exact ⟨.congSigmaCod (ih y).1, UsesOnly.sigma.mpr ⟨x,(ih y).2⟩⟩
  | congIdTy _ ih =>
    obtain ⟨x,y,z⟩ := UsesOnly.id.mp old
    exact ⟨.congIdTy (ih x).1, UsesOnly.id.mpr ⟨(ih x).2,y,z⟩⟩
  | congIdLeft _ ih =>
    obtain ⟨x,y,z⟩ := UsesOnly.id.mp old
    exact ⟨.congIdLeft (ih y).1, UsesOnly.id.mpr ⟨x,(ih y).2,z⟩⟩
  | congIdRight _ ih =>
    obtain ⟨x,y,z⟩ := UsesOnly.id.mp old
    exact ⟨.congIdRight (ih z).1, UsesOnly.id.mpr ⟨x,y,(ih z).2⟩⟩
  | congLam _ ih => exact ⟨.congLam (ih old).1,(ih old).2⟩
  | congAppFun _ ih =>
    obtain ⟨x,y⟩ := UsesOnly.app.mp old
    exact ⟨.congAppFun (ih x).1, UsesOnly.app.mpr ⟨(ih x).2,y⟩⟩
  | congAppArg _ ih =>
    obtain ⟨x,y⟩ := UsesOnly.app.mp old
    exact ⟨.congAppArg (ih y).1, UsesOnly.app.mpr ⟨x,(ih y).2⟩⟩
  | congPairFst _ ih =>
    obtain ⟨x,y⟩ := UsesOnly.pair.mp old
    exact ⟨.congPairFst (ih x).1, UsesOnly.pair.mpr ⟨(ih x).2,y⟩⟩
  | congPairSnd _ ih =>
    obtain ⟨x,y⟩ := UsesOnly.pair.mp old
    exact ⟨.congPairSnd (ih y).1, UsesOnly.pair.mpr ⟨x,(ih y).2⟩⟩
  | congFst _ ih => exact ⟨.congFst (ih old).1,(ih old).2⟩
  | congSnd _ ih => exact ⟨.congSnd (ih old).1,(ih old).2⟩
  | congRefl _ ih => exact ⟨.congRefl (ih old).1,(ih old).2⟩

theorem path {a b : Tm H n} (d : Reduces R a b) (old : UsesOnly p a) :
    Reduces S a b ∧ UsesOnly p b := by
  induction d with
  | refl => exact ⟨.refl,old⟩
  | tail _ next ih =>
    obtain ⟨act,covered⟩ := h.step next ih.2
    exact ⟨.tail ih.1 act,covered⟩

theorem reduces_iff {a b : Tm H n} (old : UsesOnly p a) :
    Reduces R a b ↔ Reduces S a b :=
  ⟨fun d => (h.path d old).1, fun d => (h.symm.path d old).1⟩

/-- The expected type is an input to comparison. In a neutral
comparison it is an output computed by the judgment. -/
def OnSupport (R : Rules H) (p : DeclName → Prop) : AlgorithmStatement H → Prop
  | .compare Γ a b A => ContextUses p Γ → UsesOnly p a → UsesOnly p b → UsesOnly p A →
    Algorithm R (.compare Γ a b A)
  | .types Γ A B => ContextUses p Γ → UsesOnly p A → UsesOnly p B →
    Algorithm R (.types Γ A B)
  | .neutral Γ a b A => ContextUses p Γ → UsesOnly p a → UsesOnly p b →
    Algorithm R (.neutral Γ a b A) ∧ UsesOnly p A

theorem conversion {j : AlgorithmStatement H} (d : Algorithm R j) : OnSupport S p j := by
  induction d with
  | pi red _ ih =>
    intro ctx a b e
    obtain ⟨step,pair⟩ := h.path red e
    obtain ⟨left,right⟩ := UsesOnly.pi.mp pair
    exact .pi step (ih (ctx.snoc left) (UsesOnly.app.mpr ⟨a.rename wk,.var 0⟩)
      (UsesOnly.app.mpr ⟨b.rename wk,.var 0⟩) right)
  | sigma red _ _ fst snd =>
    intro ctx a b e
    obtain ⟨step,pair⟩ := h.path red e
    obtain ⟨left,right⟩ := UsesOnly.sigma.mp pair
    exact .sigma step (fst ctx a b left) (snd ctx a b (UsesOnly.inst (a := .fst _) a right))
  | sort red hu _ ih =>
    intro ctx a b e
    exact .sort (h.path red e).1 (h.isUniverse ▸ hu) (ih ctx a b)
  | reflexivity red l r _ ih =>
    intro ctx a b e
    obtain ⟨step,eq⟩ := h.path red e
    obtain ⟨sl,left⟩ := h.path l a
    obtain ⟨sr,right⟩ := h.path r b
    exact .reflexivity step sl sr (ih ctx left right (UsesOnly.id.mp eq).1)
  | neutralAt l r _ ih =>
    intro ctx a b _
    obtain ⟨sl,left⟩ := h.path l a
    obtain ⟨sr,right⟩ := h.path r b
    exact .neutralAt sl sr (ih ctx left right).1
  | var i =>
    intro ctx _ _
    exact ⟨.var i,ctx i⟩
  | const d =>
    intro _ a _
    have key := UsesOnly.const.mp a
    exact ⟨.const ((h.lookup _ key).symm.trans d),(h.declared key d).lift⟩
  | app _ red _ funs args =>
    intro ctx a b
    obtain ⟨f,x⟩ := UsesOnly.app.mp a
    obtain ⟨g,y⟩ := UsesOnly.app.mp b
    obtain ⟨eq,ty⟩ := funs ctx f g
    obtain ⟨step,pair⟩ := h.path red ty
    obtain ⟨left,right⟩ := UsesOnly.pi.mp pair
    exact ⟨.app eq step (args ctx x y left),x.inst right⟩
  | fst _ red ih =>
    intro ctx a b
    obtain ⟨eq,ty⟩ := ih ctx a b
    obtain ⟨step,pair⟩ := h.path red ty
    exact ⟨.fst eq step,(UsesOnly.sigma.mp pair).1⟩
  | snd _ red ih =>
    intro ctx a b
    obtain ⟨eq,ty⟩ := ih ctx a b
    obtain ⟨step,pair⟩ := h.path red ty
    exact ⟨.snd eq step,UsesOnly.inst (a := .fst _) a (UsesOnly.sigma.mp pair).2⟩
  | heads l r same =>
    intro _ a b
    exact .heads (h.path l a).1 (h.path r b).1 (h.headEq ▸ same)
  | piTypes l r _ _ dom cod =>
    intro ctx a b
    obtain ⟨sl,left⟩ := h.path l a
    obtain ⟨sr,right⟩ := h.path r b
    obtain ⟨a₁,b₁⟩ := UsesOnly.pi.mp left
    obtain ⟨a₂,b₂⟩ := UsesOnly.pi.mp right
    exact .piTypes sl sr (dom ctx a₁ a₂) (cod (ctx.snoc a₁) b₁ b₂)
  | sigmaTypes l r _ _ dom cod =>
    intro ctx a b
    obtain ⟨sl,left⟩ := h.path l a
    obtain ⟨sr,right⟩ := h.path r b
    obtain ⟨a₁,b₁⟩ := UsesOnly.sigma.mp left
    obtain ⟨a₂,b₂⟩ := UsesOnly.sigma.mp right
    exact .sigmaTypes sl sr (dom ctx a₁ a₂) (cod (ctx.snoc a₁) b₁ b₂)
  | idTypes l r _ _ _ dom left right =>
    intro ctx a b
    obtain ⟨sl,x⟩ := h.path l a
    obtain ⟨sr,y⟩ := h.path r b
    obtain ⟨c₁,x₁,y₁⟩ := UsesOnly.id.mp x
    obtain ⟨c₂,x₂,y₂⟩ := UsesOnly.id.mp y
    exact .idTypes sl sr (dom ctx c₁ c₂) (left ctx x₁ x₂ c₁) (right ctx y₁ y₂ c₁)
  | neutralTypes l r _ ih =>
    intro ctx a b
    obtain ⟨sl,left⟩ := h.path l a
    obtain ⟨sr,right⟩ := h.path r b
    exact .neutralTypes sl sr (ih ctx left right).1

theorem compare_iff {Γ : Ctx H n} {a b A : Tm H n}
    (ctx : ContextUses p Γ) (left : UsesOnly p a) (right : UsesOnly p b) (ty : UsesOnly p A) :
    Algorithm R (.compare Γ a b A) ↔ Algorithm S (.compare Γ a b A) :=
  ⟨fun d => h.conversion d ctx left right ty,fun d => h.symm.conversion d ctx left right ty⟩

theorem types_iff {Γ : Ctx H n} {a b : Tm H n}
    (ctx : ContextUses p Γ) (left : UsesOnly p a) (right : UsesOnly p b) :
    Algorithm R (.types Γ a b) ↔ Algorithm S (.types Γ a b) :=
  ⟨fun d => h.conversion d ctx left right,fun d => h.symm.conversion d ctx left right⟩

theorem below {Γ : Ctx H n} {a b : Tm H n} (d : BelowAlgorithm R Γ a b)
    (ctx : ContextUses p Γ) (left : UsesOnly p a) (right : UsesOnly p b) :
    BelowAlgorithm S Γ a b := by
  induction d with
  | conv eq => exact .conv (h.conversion eq ctx left right)
  | universes l r le => exact .universes (h.path l left).1 (h.path r right).1 (h.cumulative ▸ le)
  | pi l r dom _ cod =>
    obtain ⟨sl,x⟩ := h.path l left
    obtain ⟨sr,y⟩ := h.path r right
    obtain ⟨a₁,b₁⟩ := UsesOnly.pi.mp x
    obtain ⟨a₂,b₂⟩ := UsesOnly.pi.mp y
    exact .pi sl sr (h.conversion dom ctx a₁ a₂) (cod (ctx.snoc a₁) b₁ b₂)
  | sigma l r _ _ dom cod =>
    obtain ⟨sl,x⟩ := h.path l left
    obtain ⟨sr,y⟩ := h.path r right
    obtain ⟨a₁,b₁⟩ := UsesOnly.sigma.mp x
    obtain ⟨a₂,b₂⟩ := UsesOnly.sigma.mp y
    exact .sigma sl sr (dom ctx a₁ a₂) (cod (ctx.snoc a₁) b₁ b₂)

/-- Checking starts with a supported result type. Synthesis proves
that the inferred type also belongs to this part of the signature. -/
theorem checking {mode : Mode} {Γ : Ctx H n} {x A : Tm H n}
    (d : CheckingAlgorithm R mode Γ x A) (ctx : ContextUses p Γ) (src : UsesOnly p x)
    (expected : mode = .check → UsesOnly p A) :
    CheckingAlgorithm S mode Γ x A ∧ UsesOnly p A := by
  induction d with
  | var i => exact ⟨.var i,ctx i⟩
  | const d =>
    have key := UsesOnly.const.mp src
    exact ⟨.const ((h.lookup _ key).symm.trans d),(h.declared key d).lift⟩
  | head ty => exact ⟨.head (h.headTyping ▸ ty),.head _⟩
  | pi _ l u _ r v join dom cod =>
    obtain ⟨a,b⟩ := UsesOnly.pi.mp src
    obtain ⟨da,ta⟩ := dom ctx a (fun e => nomatch e)
    obtain ⟨db,tb⟩ := cod (ctx.snoc a) b (fun e => nomatch e)
    exact ⟨.pi da (h.path l ta).1 (h.isUniverse ▸ u) db (h.path r tb).1 (h.isUniverse ▸ v)
      (h.join ▸ join), .head _⟩
  | sigma _ l u _ r v join dom cod =>
    obtain ⟨a,b⟩ := UsesOnly.sigma.mp src
    obtain ⟨da,ta⟩ := dom ctx a (fun e => nomatch e)
    obtain ⟨db,tb⟩ := cod (ctx.snoc a) b (fun e => nomatch e)
    exact ⟨.sigma da (h.path l ta).1 (h.isUniverse ▸ u) db (h.path r tb).1 (h.isUniverse ▸ v)
      (h.join ▸ join),.head _⟩
  | id _ step u _ _ dom left right =>
    obtain ⟨t,a,b⟩ := UsesOnly.id.mp src
    obtain ⟨dt,tt⟩ := dom ctx t (fun e => nomatch e)
    exact ⟨.id dt (h.path step tt).1 (h.isUniverse ▸ u)
      (left ctx a (fun _ => t)).1 (right ctx b (fun _ => t)).1,.head _⟩
  | refl _ ih =>
    obtain ⟨d,t⟩ := ih ctx src (fun e => nomatch e)
    exact ⟨.refl d,UsesOnly.id.mpr ⟨t,src,src⟩⟩
  | app _ step _ fn arg =>
    obtain ⟨f,x⟩ := UsesOnly.app.mp src
    obtain ⟨df,tf⟩ := fn ctx f (fun e => nomatch e)
    obtain ⟨path,prod⟩ := h.path step tf
    obtain ⟨a,b⟩ := UsesOnly.pi.mp prod
    exact ⟨.app df path (arg ctx x (fun _ => a)).1,x.inst b⟩
  | fst _ step ih =>
    obtain ⟨d,t⟩ := ih ctx src (fun e => nomatch e)
    obtain ⟨path,prod⟩ := h.path step t
    exact ⟨.fst d path,(UsesOnly.sigma.mp prod).1⟩
  | snd _ step ih =>
    obtain ⟨d,t⟩ := ih ctx src (fun e => nomatch e)
    obtain ⟨path,prod⟩ := h.path step t
    exact ⟨.snd d path,UsesOnly.inst (a := .fst _) src (UsesOnly.sigma.mp prod).2⟩
  | redex _ _ arg body =>
    obtain ⟨f,x⟩ := UsesOnly.app.mp src
    obtain ⟨dx,tx⟩ := arg ctx x (fun e => nomatch e)
    obtain ⟨df,tf⟩ := body (ctx.snoc tx) f (fun e => nomatch e)
    exact ⟨.redex dx df,x.inst tf⟩
  | lamCheck red _ ih =>
    obtain ⟨step,prod⟩ := h.path red (expected rfl)
    obtain ⟨a,b⟩ := UsesOnly.pi.mp prod
    exact ⟨.lamCheck step (ih (ctx.snoc a) src (fun _ => b)).1,expected rfl⟩
  | pairCheck red _ _ left right =>
    obtain ⟨step,prod⟩ := h.path red (expected rfl)
    obtain ⟨a,b⟩ := UsesOnly.sigma.mp prod
    obtain ⟨x,y⟩ := UsesOnly.pair.mp src
    exact ⟨.pairCheck step (left ctx x (fun _ => a)).1 (right ctx y (fun _ => x.inst b)).1,
      expected rfl⟩
  | reflCheck red _ left right ih =>
    obtain ⟨step,eq⟩ := h.path red (expected rfl)
    obtain ⟨t,x,y⟩ := UsesOnly.id.mp eq
    exact ⟨.reflCheck step (ih ctx src (fun _ => t)).1 (h.conversion left ctx src x t)
      (h.conversion right ctx src y t),expected rfl⟩
  | switch _ le ih =>
    obtain ⟨d,t⟩ := ih ctx src (fun e => nomatch e)
    exact ⟨.switch d (h.below le ctx t (expected rfl)),expected rfl⟩

theorem check_iff {Γ : Ctx H n} {x A : Tm H n} (ctx : ContextUses p Γ)
    (src : UsesOnly p x) (expected : UsesOnly p A) :
    CheckingAlgorithm R .check Γ x A ↔ CheckingAlgorithm S .check Γ x A :=
  ⟨fun d => (h.checking d ctx src (fun _ => expected)).1,
    fun d => (h.symm.checking d ctx src (fun _ => expected)).1⟩

theorem synth_iff {Γ : Ctx H n} {x : Tm H n}
    (ctx : ContextUses p Γ) (src : UsesOnly p x) (A : Tm H n) :
    CheckingAlgorithm R .synth Γ x A ↔ CheckingAlgorithm S .synth Γ x A :=
  ⟨fun d => (h.checking d ctx src (fun e => nomatch e)).1,
    fun d => (h.symm.checking d ctx src (fun e => nomatch e)).1⟩

end LocalAgreement

end Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation.TypedEquality.Normalization
