module

public import Mettapedia.OSLF.Syntax.BinderExchange
public import Mettapedia.OSLF.Syntax.CartesianBijectivityCalculus
public import Mettapedia.OSLF.Syntax.LambdaContextualRung
public import Mettapedia.OSLF.Syntax.SecondOrderAuthoredEquationPresentation

/-!
# Two-sided inverses for expressions with bound variables

The metavariable contexts of a signature with binding operators form a category
with finite products, so the calculus of `CartesianBijectivityCalculus` and its
completeness theorem apply to them without change. Read on terms, the additional
rule says: if replacing the metavariable `m` of `F` by `G` gives `m` back, then
replacing `m` in `G` by `F` gives `m` back. The metavariable may stand for an
expression with free variables, and it may occur under binders and applied to
arguments (`DerivesTerm.rotate`, `derivesTerm_iff`).

Binding without types has a price. Abstraction maps expressions in one further
variable back to expressions, and the computation law makes it one-to-one, while
the further variable is itself no weakened expression. One use of the rule
therefore makes all expressions equal (`Derives.eq_of_abstraction`), also in the
untyped lambda calculus with its capture-avoiding substitution
(`LambdaBijectivity.closed_expressions_equal`). A finite record that keeps
expressions apart must leave abstractions open, at least one for each binder
(`Abstraction.one_le_ncard_open`). If functions have a sort of their own, finite
models exist (`Abstraction.bool`).
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.OSLF.Binding.SecondOrderContext

open _root_.CategoryTheory
open _root_.CategoryTheory.Limits
open Mettapedia.OSLF.CartesianContextModels

variable {S : Signature} {schema : List (MetaArity S)}

/-! ## The rule on terms -/

/-- The arrow that a term with metavariables from `X` represents. -/
abbrev represent (X : Object S) {Γ : Ctx S} {sort : S.Srt}
    (t : Term (withMetas S X.arities) Γ sort) : X ⟶ single S Γ sort :=
  (termsRepresented S X Γ sort).symm t

/-- Equality of two terms with metavariables, derived from a presentation and
the rule for one-sided inverses at the metavariable contexts in `K`. -/
def DerivesTerm (K : Set (Object S)) (P : EquationPresentation S schema) {X : Object S}
    {Γ : Ctx S} {sort : S.Srt} (t u : Term (withMetas S X.arities) Γ sort) : Prop :=
  Derives K P.homRel (represent X t) (represent X u)

/-- One further metavariable, of the given dependencies and sort. -/
abbrev addMeta (Δ : Ctx S) (sort : S.Srt) (X : Object S) : Object S :=
  ⟨(Δ, sort) :: X.arities⟩

/-- Replace the first metavariable and leave the others. -/
def replaceFirst {Δ : Ctx S} {sort : S.Srt} {X : Object S}
    (G : Term (withMetas S (addMeta Δ sort X).arities) Δ sort) :
    addMeta Δ sort X ⟶ addMeta Δ sort X :=
  fun i => Fin.cases (motive := fun i => Term (withMetas S (addMeta Δ sort X).arities)
    ((addMeta Δ sort X).arities.get i).1 ((addMeta Δ sort X).arities.get i).2)
    G (fun j => metaVar (M := (addMeta Δ sort X).arities) j.succ) i

theorem firstProjection_single (Δ : Ctx S) (sort : S.Srt) (X : Object S) :
    firstProjection S (single S Δ sort) X =
      represent (addMeta Δ sort X) (metaVar (M := (addMeta Δ sort X).arities) (0 : Fin _)) := by
  funext i
  refine Fin.cases ?_ (fun j => j.elim0) i
  rfl

theorem secondProjection_single (Δ : Ctx S) (sort : S.Srt) (X : Object S) :
    secondProjection S (single S Δ sort) X =
      fun j : Fin X.arities.length => metaVar (M := (addMeta Δ sort X).arities) j.succ := by
  funext j
  rfl

/-- **The rule under binders.** If `F` with `G` for its first metavariable is
that metavariable, then so is `G` with `F` for it. -/
theorem DerivesTerm.rotate {K : Set (Object S)} {P : EquationPresentation S schema}
    {X : Object S} {Δ : Ctx S} {sort : S.Srt} (member : single S Δ sort ∈ K)
    (F G : Term (withMetas S (addMeta Δ sort X).arities) Δ sort)
    (h : DerivesTerm K P (X := addMeta Δ sort X)
      (instInto (replaceFirst G) F) (metaVar (M := (addMeta Δ sort X).arities) (0 : Fin _))) :
    DerivesTerm K P (X := addMeta Δ sort X)
      (instInto (replaceFirst F) G) (metaVar (M := (addMeta Δ sort X).arities) (0 : Fin _)) := by
  have keeps : ∀ H : Term (withMetas S (addMeta Δ sort X).arities) Δ sort,
      replaceFirst H ≫ secondProjection S (single S Δ sort) X =
        secondProjection S (single S Δ sort) X := by
    intro H
    rw [secondProjection_single]
    funext j
    exact instInto_metaVar (replaceFirst H) j.succ
  have acts : ∀ H : Term (withMetas S (addMeta Δ sort X).arities) Δ sort,
      replaceFirst H ≫ firstProjection S (single S Δ sort) X = represent (addMeta Δ sort X) H := by
    intro H
    rw [firstProjection_single]
    funext i
    refine Fin.cases ?_ (fun j => j.elim0) i
    exact instInto_metaVar (replaceFirst H) (0 : Fin _)
  have composes : ∀ H H' : Term (withMetas S (addMeta Δ sort X).arities) Δ sort,
      replaceFirst H ≫ represent (addMeta Δ sort X) H' =
        represent (addMeta Δ sort X) (instInto (replaceFirst H) H') := by
    intro H H'
    funext i
    refine Fin.cases ?_ (fun j => j.elim0) i
    rfl
  have turned := Derives.rotate_product (E := P.homRel) member
    (BinaryFan.isLimitFlip (productIsLimit S (single S Δ sort) X))
    (keeps F) (acts F) (keeps G) (acts G)
    ((Derives.of_eq (composes G F)).trans (h.trans (.of_eq (firstProjection_single ..).symm)))
  exact (Derives.of_eq (composes F G).symm).trans
    (turned.trans (.of_eq (firstProjection_single ..)))

/-- **Completeness under binders.** The derivable equations between terms are
those of the product-preserving models of the presentation in which one-sided
inverses at the contexts in `K` are two-sided. -/
theorem derivesTerm_iff {K : Set (Object S)} {P : EquationPresentation S schema} {X : Object S}
    {Γ : Ctx S} {sort : S.Srt} {t u : Term (withMetas S X.arities) Γ sort} :
    DerivesTerm K P t u ↔
      ∀ M : Models (Object S), TwoSided K M →
        (∀ ⦃Y Z : Object S⦄ (f g : Y ⟶ Z), P.homRel f g → M.1.map f = M.1.map g) →
        M.1.map (represent X t) = M.1.map (represent X u) :=
  derives_iff K P.homRel

end Mettapedia.OSLF.Binding.SecondOrderContext

/-! ## Abstraction without types

`T` are the expressions and `U` the expressions in one further variable `new`.
An expression can be weakened to `U`, and an expression can be substituted for
the further variable. Abstraction `lam` goes back from `U` to `T`; `apply`
applies an expression to the further variable. The computation law says that
abstraction loses nothing. -/

namespace Mettapedia.OSLF.CartesianContextModels

open CategoryTheory
open CategoryTheory.Limits

variable {C : Type} [SmallCategory C] [HasFiniteProducts C]

/-- **Untyped abstraction identifies all expressions** once one-sided inverses
at `U` are two-sided. One use of the rule derives it: abstracting and weakening
is inverse on one side to substituting a fixed expression and applying. On the
other side it says that the further variable is the weakening of an expression,
and substitution makes that expression equal to every other. -/
theorem Derives.eq_of_abstraction {K : Set C} {E : HomRel C} {T U : C} (member : U ∈ K)
    (weaken : T ⟶ U) (subst : U ⨯ T ⟶ T) (new : ⊤_ C ⟶ U) (lam : U ⟶ T) (apply : T ⟶ U)
    (beta : Derives K E (lam ≫ apply) (𝟙 U))
    (subst_weaken : Derives K E (prod.lift (prod.fst ≫ weaken) prod.snd ≫ subst)
      (prod.fst : T ⨯ T ⟶ T))
    (subst_new : Derives K E (prod.lift (terminal.from T ≫ new) (𝟙 T) ≫ subst) (𝟙 T))
    {X : C} (f g : X ⟶ T) : Derives K E f g := by
  have weakened : ∀ {Y : C} (t a : Y ⟶ T),
      Derives K E (prod.lift (t ≫ weaken) a ≫ subst) t := by
    intro Y t a
    refine .trans (.of_eq ?_) ((Derives.comp (.refl (prod.lift t a)) subst_weaken).trans
      (.of_eq (prod.lift_fst _ _)))
    rw [← Category.assoc, prod.comp_lift, prod.lift_fst_assoc, prod.lift_snd]
  have variable_ : ∀ {Y : C} (a : Y ⟶ T),
      Derives K E (prod.lift (terminal.from Y ≫ new) a ≫ subst) a := by
    intro Y a
    refine .trans (.of_eq ?_) ((Derives.comp (.refl a) subst_new).trans
      (.of_eq (Category.comp_id _)))
    rw [← Category.assoc, prod.comp_lift, Category.comp_id, ← Category.assoc,
      Subsingleton.elim (a ≫ terminal.from T) (terminal.from Y)]
  -- substitute the identity function for the further variable
  let at_ : U ⟶ T := prod.lift (𝟙 U) (terminal.from U ≫ new ≫ lam) ≫ subst
  have weaken_at : Derives K E (weaken ≫ at_) (𝟙 T) := by
    refine .trans (.of_eq ?_) (weakened (𝟙 T) (weaken ≫ terminal.from U ≫ new ≫ lam))
    rw [← Category.assoc, prod.comp_lift, Category.comp_id, Category.id_comp]
  have there : Derives K E ((lam ≫ weaken) ≫ at_ ≫ apply) (𝟙 U) := by
    refine .trans (.of_eq (by simp only [Category.assoc])) (.trans
      (.comp (.refl lam) (.comp weaken_at (.refl apply))) (.trans (.of_eq ?_) beta))
    rw [Category.id_comp]
  have back := Derives.rotate_endo member there
  let u : ⊤_ C ⟶ T := new ≫ at_ ≫ apply ≫ lam
  have new_eq : Derives K E new (u ≫ weaken) := by
    refine .trans (.of_eq (Category.comp_id new).symm) (.trans
      (.comp (.refl new) back.symm) (.of_eq (by simp only [u, Category.assoc])))
  have constant : ∀ {Y : C} (a : Y ⟶ T), Derives K E a (terminal.from Y ≫ u) := by
    intro Y a
    refine (variable_ a).symm.trans (.trans (.comp (.lift (.comp (.refl _) new_eq) (.refl a))
      (.refl subst)) (.trans (.of_eq ?_) (weakened (terminal.from Y ≫ u) a)))
    simp only [u, Category.assoc]
  exact (constant f).trans (constant g).symm

/-- The same for sets: expressions `T`, expressions `U` in one further variable
of the same sort, functions `F`, and the laws that relate them. -/
structure Abstraction (T U F : Type*) where
  weaken : T → U
  subst : U → T → T
  new : U
  lam : U → F
  apply : F → U
  apply_lam : ∀ b, apply (lam b) = b
  subst_weaken : ∀ t a, subst (weaken t) a = t
  subst_new : ∀ a, subst new a = a

namespace Abstraction

/-- With a sort of its own for functions, a finite nontrivial model exists:
truth values, and all functions between them. -/
def bool : Abstraction Bool (Bool → Bool) (Bool → Bool) where
  weaken b := fun _ => b
  subst f b := f b
  new := id
  lam := id
  apply := id
  apply_lam _ := rfl
  subst_weaken _ _ := rfl
  subst_new _ := rfl

variable {T U F : Type*} (A : Abstraction T U F)

theorem lam_injective : Function.Injective A.lam :=
  Function.LeftInverse.injective A.apply_lam

theorem weaken_injective [Nonempty T] : Function.Injective A.weaken := fun t t' same => by
  obtain ⟨a⟩ := ‹Nonempty T›
  rw [← A.subst_weaken t a, same, A.subst_weaken]

/-- The further variable is new: it is the weakening of no expression, unless
there is only one expression. -/
theorem new_ne_weaken [Nontrivial T] (t : T) : A.new ≠ A.weaken t := by
  intro same
  obtain ⟨a, b, different⟩ := exists_pair_ne T
  apply different
  rw [← A.subst_new a, ← A.subst_new b, same, A.subst_weaken, A.subst_weaken]

/-- Without types, so that functions are expressions, and with finitely many
expressions in one further variable, there is only one expression. -/
theorem subsingleton (A : Abstraction T U T) [Finite U] : Subsingleton T := by
  by_contra several
  rw [not_subsingleton_iff_nontrivial] at several
  have back : ∀ b, A.weaken (A.lam (A.apply (A.subst b (A.lam A.new)))) = b := by
    let F : U → U := fun b => A.weaken (A.lam b)
    let G : U → U := fun b => A.apply (A.subst b (A.lam A.new))
    have there : Function.LeftInverse G F := fun b => by
      simp only [F, G, A.subst_weaken, A.apply_lam]
    have onto := there.injective.bijective_of_finite.surjective
    intro b
    obtain ⟨b, rfl⟩ := onto b
    exact congrArg F (there b)
  exact A.new_ne_weaken _ (back A.new).symm

/-- The bodies in `Q` whose abstraction a record of the functions `P` leaves
open. -/
def openAbstractions (P : Set F) (Q : Set U) : Set U :=
  {b ∈ Q | A.lam b ∉ P}

theorem ncard_le_ncard_add_open {P : Set F} {Q : Set U} (finiteP : P.Finite) (finiteQ : Q.Finite) :
    Q.ncard ≤ P.ncard + (A.openAbstractions P Q).ncard := by
  have answered : (Q \ A.openAbstractions P Q).ncard ≤ P.ncard := by
    refine Set.ncard_le_ncard_of_injOn A.lam ?_ A.lam_injective.injOn finiteP
    rintro b ⟨inQ, closed⟩
    by_contra outside
    exact closed ⟨inQ, outside⟩
  have split := Set.ncard_sdiff_add_ncard_of_subset
    (show A.openAbstractions P Q ⊆ Q from fun _ h => h.1) finiteQ
  omega

/-- **One binder, one open abstraction.** Without types, a finite record `P` of
expressions, with their weakenings and the further variable among the bodies
`Q`, leaves at least one abstraction open. -/
theorem one_le_ncard_open (A : Abstraction T U T) [Nontrivial T] {P : Set T} {Q : Set U} (finiteP : P.Finite)
    (finiteQ : Q.Finite) (weakened : ∀ t ∈ P, A.weaken t ∈ Q) (variable_ : A.new ∈ Q) :
    1 ≤ (A.openAbstractions P Q).ncard := by
  have larger : P.ncard + 1 ≤ Q.ncard := by
    have image : (insert A.new (A.weaken '' P)).ncard = P.ncard + 1 := by
      rw [Set.ncard_insert_of_notMem _ (finiteP.image _),
        Set.ncard_image_of_injective _ A.weaken_injective]
      rintro ⟨t, _, same⟩
      exact A.new_ne_weaken t same.symm
    rw [← image]
    refine Set.ncard_le_ncard ?_ finiteQ
    rintro b (rfl | ⟨t, member, rfl⟩)
    · exact variable_
    · exact weakened t member
  have := A.ncard_le_ncard_add_open finiteP finiteQ
  omega

end Abstraction

end Mettapedia.OSLF.CartesianContextModels

/-! ## The untyped lambda calculus

The laws above hold for the terms of the untyped lambda calculus, with
capture-avoiding substitution and with metavariables, once beta is an equation.
-/

namespace Mettapedia.OSLF.Binding.LambdaBijectivity

open _root_.CategoryTheory
open _root_.CategoryTheory.Limits
open Mettapedia.OSLF.CartesianContextModels
open Mettapedia.OSLF.Binding.LambdaContextualRung
open Mettapedia.OSLF.Binding.SecondOrderContext

/-- A body with one bound variable, and an argument. -/
abbrev betaMetas : List (MetaArity sig) := [([.term], .term), ([], .term)]

variable {M : List (MetaArity sig)} {Γ : Ctx sig}

def app (f a : Term (withMetas sig M) Γ .term) : Term (withMetas sig M) Γ .term :=
  .op (.inl Op.app) (.cons f (.cons a .nil))

def lam (b : Term (withMetas sig M) (.term :: Γ) .term) : Term (withMetas sig M) Γ .term :=
  .op (.inl Op.lam) (.cons b .nil)

/-- `(fun x => body x) argument = body argument`. -/
def betaEquation : EqAxiom sig betaMetas where
  ctx := []
  sort := .term
  lhs := app (lam (metaVar (M := betaMetas) (0 : Fin 2))) (metaVar (M := betaMetas) (1 : Fin 2))
  rhs := .op (.inr (MetaOp.mk (M := betaMetas) (0 : Fin 2)))
    (.cons (metaVar (M := betaMetas) (1 : Fin 2)) .nil)

/-- The equational theory of beta. -/
abbrev beta : EquationPresentation sig betaMetas :=
  authoredEquationPresentation sig [betaEquation]

theorem beta_rule (X : Object sig) (body : Term (withMetas sig X.arities) (.term :: Γ) .term)
    (argument : Term (withMetas sig X.arities) Γ .term) :
    EqClosure (beta.axioms X) (app (lam body) argument) (inst body argument) := by
  let valuation : ContextualAssignment (withMetas sig X.arities) betaMetas Γ := fun i =>
    match i with
    | ⟨0, _⟩ => body
    | ⟨1, _⟩ => argument
  have generated := EqClosure.ax (E := beta.axioms X) (⟨0, by decide⟩ : Fin 1) valuation
    (fun _ v => .var v) (show Sub (withMetas sig X.arities) [] Γ from fun _ v => nomatch v)
  have same : ∀ {Δ : Ctx sig} (σ : Sub (withMetas sig X.arities) Δ Δ)
      (t : Term (withMetas sig X.arities) Δ .term), (∀ s v, σ s v = .var v) → bind σ t = t := by
    intro Δ σ t h
    exact (congrArg (fun σ => bind σ t) (funext fun s => funext fun v => h s v)).trans (bind_id t)
  have left : ContextualAssignment.instantiate valuation (fun _ v => .var v)
      (show Sub (withMetas sig X.arities) [] Γ from fun _ v => nomatch v)
      (liftSchema X betaEquation.lhs) = app (lam body) argument :=
    congrArg₂ (fun b a => app (lam b) a)
      (same _ body fun s v => by cases v <;> rfl) (same _ argument fun _ _ => rfl)
  have right : ContextualAssignment.instantiate valuation (fun _ v => .var v)
      (show Sub (withMetas sig X.arities) [] Γ from fun _ v => nomatch v)
      (liftSchema X betaEquation.rhs) = inst body argument := by
    refine congrArg (fun σ => bind σ body) (funext fun s => funext fun v => ?_)
    cases v with
    | zero => exact same _ argument fun _ _ => rfl
    | succ w => rfl
  exact Eq.mp (congrArg₂ (EqClosure (beta.axioms X)) left right) generated

/-- Closed expressions, and expressions in one variable. -/
abbrev closed : Object sig := single sig [] .term
abbrev opened : Object sig := single sig [.term] .term

/-- **The untyped lambda calculus has no gap-free finite memory.** With beta
and the rule at expressions in one variable, all closed expressions, also those
with metavariables, are equal. -/
theorem closed_expressions_equal {X : Object sig}
    (t u : Term (withMetas sig X.arities) [] .term) : DerivesTerm {opened} beta t u := by
  let read : ∀ {Y : Object sig}, (Y ⟶ opened) → Term (withMetas sig Y.arities) [.term] .term :=
    fun {Y} b => termsRepresented sig Y [.term] .term b
  let readClosed : ∀ {Y : Object sig}, (Y ⟶ closed) → Term (withMetas sig Y.arities) [] .term :=
    fun {Y} a => termsRepresented sig Y [] .term a
  have to_closed : ∀ {Y : Object sig} (a b : Y ⟶ closed),
      EqClosure (beta.axioms Y) (readClosed a) (readClosed b) → Derives {opened} beta.homRel a b := by
    intro Y a b h
    refine .ofAxiom fun i => ?_
    refine Fin.cases ?_ (fun j => j.elim0) i
    exact h
  have to_opened : ∀ {Y : Object sig} (a b : Y ⟶ opened),
      EqClosure (beta.axioms Y) (read a) (read b) → Derives {opened} beta.homRel a b := by
    intro Y a b h
    refine .ofAxiom fun i => ?_
    refine Fin.cases ?_ (fun j => j.elim0) i
    exact h
  refine Derives.eq_of_abstraction (T := closed) (U := opened) (Set.mem_singleton _)
    (represent closed (weaken (metaVar (M := closed.arities) (0 : Fin 1))))
    (represent _ (inst (read prod.fst) (readClosed prod.snd)))
    (represent _ (.var .zero))
    (represent opened (lam (metaVar (M := opened.arities) (0 : Fin 1))))
    (represent closed (app (weaken (metaVar (M := closed.arities) (0 : Fin 1))) (.var .zero)))
    (to_opened _ _ ?_) (to_closed _ _ ?_) (to_closed _ _ ?_) _ _
  · let body : Term (withMetas sig opened.arities) [.term] .term :=
      metaVar (M := opened.arities) (0 : Fin 1)
    exact beta_rule (Γ := [.term]) opened
      (rename (liftRen (fun _ v => .succ v) [Srt.term]) body) (.var .zero)
  · have weakened : read ((prod.fst : closed ⨯ closed ⟶ closed) ≫
        represent closed (weaken (metaVar (M := closed.arities) (0 : Fin 1)))) =
          weaken (readClosed prod.fst) :=
      (instInto_rename (Γ := []) (Δ := [Srt.term]) (prod.fst : closed ⨯ closed ⟶ closed)
        (fun _ v => .succ v) (metaVar (M := closed.arities) (0 : Fin 1))).trans
        (congrArg (rename (S := withMetas sig (closed ⨯ closed).arities) (Γ := [])
          (Δ := [Srt.term]) (s := Srt.term) fun _ v => .succ v)
          (instInto_metaVar (M := closed.arities)
            (prod.fst : closed ⨯ closed ⟶ closed) (0 : Fin 1)))
    have equal := (instInto_inst (S := sig) _ _ _).trans ((congrArg₂ inst
      ((congrArg read (prod.lift_fst _ (prod.snd : closed ⨯ closed ⟶ closed))).trans weakened)
      (congrArg readClosed (prod.lift_snd _ (prod.snd : closed ⨯ closed ⟶ closed)))).trans
        (inst_weaken (S := withMetas sig (closed ⨯ closed).arities) (c := Srt.term) _ _))
    exact Eq.subst (motive := fun t => EqClosure _ _ t) equal (.refl _)
  · let new : ⊤_ (Object sig) ⟶ opened := represent _ (.var .zero)
    have equal := (instInto_inst (S := sig) _ _ _).trans (congrArg₂ inst
      (congrArg read (prod.lift_fst (terminal.from closed ≫ new) (𝟙 closed)))
      (congrArg readClosed (prod.lift_snd (terminal.from closed ≫ new) (𝟙 closed))))
    exact Eq.subst (motive := fun t => EqClosure _ _ t) equal (.refl _)

/-- A model of beta with finitely many expressions in one variable has at most
one closed expression. -/
theorem subsingleton_closed (M : Models (Object sig)) [Finite (M.1.obj opened)]
    (valid : ∀ ⦃X Y : Object sig⦄ (f g : X ⟶ Y), beta.homRel f g → M.1.map f = M.1.map g) :
    Subsingleton (M.1.obj closed) := by
  refine ⟨fun a b => ?_⟩
  have equal : Derives {opened} beta.homRel (prod.fst : closed ⨯ closed ⟶ closed) prod.snd :=
    (Derives.of_eq (Equiv.symm_apply_apply (termsRepresented sig _ [] .term) _).symm).trans
      ((closed_expressions_equal (termsRepresented sig _ [] .term prod.fst)
        (termsRepresented sig _ [] .term prod.snd)).trans
          (.of_eq (Equiv.symm_apply_apply (termsRepresented sig _ [] .term) _)))
  have twoSided : TwoSided {opened} M :=
    twoSided_of_finite M fun X member => by rw [Set.mem_singleton_iff.1 member]; infer_instance
  have same := ConcreteCategory.congr_hom (equal.sound twoSided valid)
    ((modelProductElements _ M closed closed).symm (a, b))
  rwa [map_fst_pair, map_snd_pair] at same

end Mettapedia.OSLF.Binding.LambdaBijectivity
