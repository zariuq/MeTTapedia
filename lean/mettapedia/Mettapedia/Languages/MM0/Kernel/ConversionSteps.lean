module

public import Mettapedia.Languages.MM0.Kernel.Conversion
public import Mathlib.Logic.Relation

/-!
# Conversion one unfolding at a time

Two expressions convert into each other exactly when a chain of steps leads from one to the other, where every step
unfolds one definition at one place, forwards or backwards (`converts_iff_steps`). Every expression in the chain has the
same sort.

The theorem needs that variables that convert into each other are equal. A bound argument must be a variable, so there is
no typed expression between two applications of a term to different variables there. Admitted theories have this property
(`Theory.Runs.variable_eq`).
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.MM0.Kernel

open Preterm

/-- **One definition is unfolded at one place of an expression**: at the top, or in one regular argument of a term. -/
inductive UnfoldsAt (signature : TermSignature) (definitions : Definition.Signature) (context : Context) :
    Preterm → Preterm → Nat → Prop where
  | top {symbol : Nat} {declaration : TermDecl} {arguments : List Preterm} {images : List Nat} {result : Preterm} :
      signature symbol = some declaration →
      Definition.Unfolds signature definitions context symbol arguments images result →
      HasType signature context result [] declaration.resultSort →
      UnfoldsAt signature definitions context (applyArgs (.term symbol) arguments) result declaration.resultSort
  | argument {symbol sort : Nat} {declaration : TermDecl} {dependencies : Finset Nat} {before after : List Preterm}
      {binders binders' : Context} {left right : Preterm} :
      signature symbol = some declaration →
      declaration.arguments = binders ++ .regular sort dependencies :: binders' →
      List.Forall₂ (FitsBinder signature context) before binders →
      List.Forall₂ (FitsBinder signature context) after binders' →
      UnfoldsAt signature definitions context left right sort →
      UnfoldsAt signature definitions context (applyArgs (.term symbol) (before ++ left :: after))
        (applyArgs (.term symbol) (before ++ right :: after)) declaration.resultSort

/-- A definition is unfolded at one place, forwards or backwards. -/
abbrev ConversionStep (signature : TermSignature) (definitions : Definition.Signature) (context : Context) (sort : Nat) :
    Preterm → Preterm → Prop :=
  Relation.SymmGen fun left right => UnfoldsAt signature definitions context left right sort

variable {signature : TermSignature} {definitions : Definition.Signature} {context : Context} {sort : Nat}
  {left right : Preterm}

/-- An application of a declared term to fitting arguments is typed. -/
theorem application_typed {symbol : Nat} {declaration : TermDecl} {arguments : List Preterm}
    (known : signature symbol = some declaration)
    (fits : List.Forall₂ (FitsBinder signature context) arguments declaration.arguments) :
    HasType signature context (applyArgs (.term symbol) arguments) [] declaration.resultSort :=
  (HasType.applyArgs_iff _ _ _ _ _ _).mpr ⟨declaration.arguments, (List.append_nil _).symm ▸ .term known, fits⟩

/-- The arguments around a regular one, with an expression of its sort in this place, fit the declaration. -/
theorem fits_around {binders binders' : Context} {dependencies : Finset Nat} {before after : List Preterm}
    {expression : Preterm} (first : List.Forall₂ (FitsBinder signature context) before binders)
    (last : List.Forall₂ (FitsBinder signature context) after binders')
    (typed : HasType signature context expression [] sort) :
    List.Forall₂ (FitsBinder signature context) (before ++ expression :: after)
      (binders ++ .regular sort dependencies :: binders') :=
  List.rel_append first (.cons (.regular typed) last)

/-- Both sides of a step have its sort. -/
theorem UnfoldsAt.typed (step : UnfoldsAt signature definitions context left right sort) :
    HasType signature context left [] sort ∧ HasType signature context right [] sort := by
  induction step with
  | top known unfolded typed =>
    cases unfolded with
    | intro known' _ fits _ _ =>
      obtain rfl := Option.some.inj (known.symm.trans known')
      exact ⟨application_typed known fits, typed⟩
  | argument known split first last _ ih =>
    exact ⟨application_typed known (split ▸ fits_around first last ih.1),
      application_typed known (split ▸ fits_around first last ih.2)⟩

theorem ConversionStep.typed (step : ConversionStep signature definitions context sort left right) :
    HasType signature context left [] sort ∧ HasType signature context right [] sort :=
  step.elim (·.typed) (·.typed.symm)

/-- Arguments that are equal convert into each other. -/
theorem ConvertsArgs.refl {arguments : List Preterm} {binders : Context}
    (fits : List.Forall₂ (FitsBinder signature context) arguments binders) :
    ConvertsArgs signature definitions context arguments arguments binders := by
  induction fits with
  | nil => exact .nil
  | cons fits _ ih =>
    refine .cons fits fits (.refl ?_) ih
    cases fits with
    | bound known => exact .var known
    | regular typed => exact typed

/-- The converted arguments on both sides fit. -/
theorem ConvertsArgs.fits {lefts rights : List Preterm} {binders : Context}
    (converts : ConvertsArgs signature definitions context lefts rights binders) :
    List.Forall₂ (FitsBinder signature context) lefts binders ∧
      List.Forall₂ (FitsBinder signature context) rights binders := by
  match converts with
  | .nil => exact ⟨.nil, .nil⟩
  | .cons left right _ rest => exact ⟨.cons left rest.fits.1, .cons right rest.fits.2⟩

theorem ConvertsArgs.append {lefts rights lefts' rights' : List Preterm} {binders binders' : Context}
    (converts : ConvertsArgs signature definitions context lefts rights binders)
    (others : ConvertsArgs signature definitions context lefts' rights' binders') :
    ConvertsArgs signature definitions context (lefts ++ lefts') (rights ++ rights') (binders ++ binders') := by
  match converts with
  | .nil => exact others
  | .cons left right head rest => exact .cons left right head (rest.append others)

/-- A step is a conversion. -/
theorem UnfoldsAt.converts (step : UnfoldsAt signature definitions context left right sort) :
    Converts signature definitions context left right sort := by
  induction step with
  | top known unfolded typed => exact .unfold known unfolded typed
  | argument known split first last step ih =>
    exact .congruence known (split ▸ (ConvertsArgs.refl first).append
      (.cons (.regular step.typed.1) (.regular step.typed.2) ih (.refl last)))

theorem ConversionStep.converts (step : ConversionStep signature definitions context sort left right) :
    Converts signature definitions context left right sort :=
  step.elim (·.converts) (·.converts.symm)

/-- A chain of steps in one argument is a chain of steps in the application. -/
theorem ConversionStep.argument {symbol : Nat} {declaration : TermDecl} {dependencies : Finset Nat}
    {before after : List Preterm} {binders binders' : Context} (known : signature symbol = some declaration)
    (split : declaration.arguments = binders ++ .regular sort dependencies :: binders')
    (first : List.Forall₂ (FitsBinder signature context) before binders)
    (last : List.Forall₂ (FitsBinder signature context) after binders')
    (steps : Relation.ReflTransGen (ConversionStep signature definitions context sort) left right) :
    Relation.ReflTransGen (ConversionStep signature definitions context declaration.resultSort)
      (applyArgs (.term symbol) (before ++ left :: after)) (applyArgs (.term symbol) (before ++ right :: after)) :=
  Relation.ReflTransGen.lift (fun expression => applyArgs (.term symbol) (before ++ expression :: after))
    (fun _ _ step => Or.imp (.argument known split first last) (.argument known split first last) step) _ _ steps

/-- Conversion is a chain of steps, if variables that convert into each other are equal. -/
theorem Converts.steps
    (equal : ∀ index index' sort, Converts signature definitions context (.var index) (.var index') sort →
      index = index')
    (converts : Converts signature definitions context left right sort) :
    Relation.ReflTransGen (ConversionStep signature definitions context sort) left right := by
  induction converts using Converts.rec (motive_2 := fun lefts rights binders _ =>
    ∀ symbol declaration before binders', signature symbol = some declaration →
      declaration.arguments = binders' ++ binders → List.Forall₂ (FitsBinder signature context) before binders' →
        Relation.ReflTransGen (ConversionStep signature definitions context declaration.resultSort)
          (applyArgs (.term symbol) (before ++ lefts)) (applyArgs (.term symbol) (before ++ rights))) with
  | refl _ => exact .refl
  | symm _ ih => exact Relation.ReflTransGen.stdSymm.symm _ _ ih
  | trans _ _ before after => exact before.trans after
  | congruence known _ ih => exact ih _ _ [] [] known rfl .nil
  | unfold known unfolded typed => exact .single (.inl (.top known unfolded typed))
  | nil => exact .refl
  | @cons left right lefts rights binder binders fitsLeft fitsRight head tail steps rest
      symbol declaration before binders' known split first =>
    have remaining := rest symbol declaration (before ++ [right]) (binders' ++ [binder]) known
      (by rw [split, List.append_assoc, List.singleton_append]) (List.rel_append first (.cons fitsRight .nil))
    rw [List.append_assoc, List.append_assoc, List.singleton_append, List.singleton_append] at remaining
    cases fitsLeft with
    | bound _ =>
      cases fitsRight with
      | bound _ =>
        obtain rfl := equal _ _ _ head
        exact remaining
    | regular _ => exact (ConversionStep.argument known split first tail.fits.1 steps).trans remaining

/-- **Two expressions convert into each other exactly when a chain of single unfoldings, forwards or backwards, leads
from one to the other**, and one of them is typed. -/
theorem converts_iff_steps
    (equal : ∀ index index' sort, Converts signature definitions context (.var index) (.var index') sort →
      index = index') :
    Converts signature definitions context left right sort ↔
      HasType signature context left [] sort ∧
        Relation.ReflTransGen (ConversionStep signature definitions context sort) left right := by
  constructor
  · exact fun converts => ⟨converts.typed.1, converts.steps equal⟩
  · rintro ⟨typed, steps⟩
    induction steps with
    | refl => exact .refl typed
    | tail _ step ih => exact ih.trans (ConversionStep.converts step)

end Mettapedia.Languages.MM0.Kernel
