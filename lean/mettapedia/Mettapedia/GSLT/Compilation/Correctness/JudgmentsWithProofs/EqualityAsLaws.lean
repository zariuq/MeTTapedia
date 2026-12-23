module

public import Mettapedia.GSLT.Compilation.Correctness.JudgmentsWithProofs.SplitFamilies

/-!
# Equality as inferences for a test

`l == r` is one of the claims of a definition. The library gives its meaning by further inferences, `EqualityLaw`: it is
reflexive, symmetric and transitive, and every operation respects it. The theorem about proofs takes further inferences
in the form of `Laws`: what they ask, below further variables, and what they conclude, for tests only and without a word
about hypotheses.

`equality` states the inferences of equality in this form. `equality_instances` says that they are exactly
`EqualityLaw`: no inference of equality looks at the hypotheses, each passes them on. `equality_stable` says that a
substitution takes every instance to an instance.

`noLaws` is the case without further inferences, for what the inferences of a definition derive by themselves.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.JudgmentsWithProofs

open Mettapedia.GSLT.LanguageDef.Parametric
open Mettapedia.GSLT.LanguageDef.ModuleSource
open Mettapedia.OSLF.Binding
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.Interface.Frames (Frame)
open HypotheticalJudgments (JudgmentAt)
open SortInstantiation (arities)
open GuardedPremises (Local Facts Query)
open ParametricSource (ParameterTerms relationTable)
open SuppliedJudgments
open FamilyFormation (Instances EqualityLaw equation equations writtenHyps_eq)

variable {H : Sorts} {V : Type}

section Equality
variable {cs : Schemes H Constructor} {B : Frame (Constructor.signature (CollectionSplices.extend cs) V)}
  {Γ Δ : List (Ty H V)}

/-- The claim `l == r` between two terms of one sort. -/
def equal {s : Ty H V} (l r : Term (ParameterTerms (CollectionSplices.extend cs) B) Γ s) :
    JudgmentAt (arities (CollectionSplices.extend cs) (claims H) V) B Γ :=
  ⟨⟨.holds .equation, fun _ => s⟩, .cons l (.cons r .nil)⟩

/-- The equations between corresponding arguments, each below the binders of its place. -/
def places : {ps : List (List (Ty H V) × Ty H V)} →
    Args (ParameterTerms (CollectionSplices.extend cs) B) ps Γ →
      Args (ParameterTerms (CollectionSplices.extend cs) B) ps Γ →
        List (Σ bs, JudgmentAt (arities (CollectionSplices.extend cs) (claims H) V) B (bs ++ Γ))
  | _, .nil, .nil => []
  | _, .cons (bs := bs) x xs, .cons y ys => ⟨bs, equal x y⟩ :: places xs ys

/-- **The inferences of equality**: it is reflexive, symmetric and transitive, and every operation of the definition and
every name of its frame respects it. -/
inductive equality : Laws (claims H) B
  | refl {Γ : List (Ty H V)} {s : Ty H V} (t : Term (ParameterTerms (CollectionSplices.extend cs) B) Γ s) :
      equality Γ [] (equal t t)
  | symm {Γ : List (Ty H V)} {s : Ty H V} (l r : Term (ParameterTerms (CollectionSplices.extend cs) B) Γ s) :
      equality Γ [⟨[], equal l r⟩] (equal r l)
  | trans {Γ : List (Ty H V)} {s : Ty H V} (l m r : Term (ParameterTerms (CollectionSplices.extend cs) B) Γ s) :
      equality Γ [⟨[], equal l m⟩, ⟨[], equal m r⟩] (equal l r)
  | congr {Γ : List (Ty H V)} {s : Ty H V} (o : (ParameterTerms (CollectionSplices.extend cs) B).Op s)
      (xs ys : Args (ParameterTerms (CollectionSplices.extend cs) B)
        ((ParameterTerms (CollectionSplices.extend cs) B).arity o) Γ) :
      equality Γ (places xs ys) (equal (.op o xs) (.op o ys))

/-! ## The same inferences as those of the library -/

section Library
variable {js : List (Scheme H ParametricDecode.Judgment)}

set_option smartUnfolding false in
/-- What a law asks, as sequents under the given hypotheses. -/
abbrev askedUnder (hs : Facts (relationTable js) B Γ)
    (ps : List (Σ bs, JudgmentAt (arities (CollectionSplices.extend cs) (claims H) V) B (bs ++ Γ))) :
    List (Query (relationTable js) B) :=
  ps.map fun p => ⟨p.1 ++ Γ, hs.map (·.weaken p.1), tested (decl := declared js) p.2⟩

theorem askedUnder_cons (hs : Facts (relationTable js) B Γ)
    (j : JudgmentAt (arities (CollectionSplices.extend cs) (claims H) V) B Γ)
    (ps : List (Σ bs, JudgmentAt (arities (CollectionSplices.extend cs) (claims H) V) B (bs ++ Γ))) :
    askedUnder hs (⟨[], j⟩ :: ps) = ⟨Γ, hs, kernel! (tested (decl := declared js) j)⟩ :: askedUnder hs ps :=
  congrArg (fun hs' => (⟨Γ, hs', kernel! (tested (decl := declared js) j)⟩ : Query (relationTable js) B) ::
    askedUnder hs ps) (writtenHyps_eq hs)

set_option smartUnfolding false in
theorem askedUnder_places (hs : Facts (relationTable js) B Γ) : {ps : List (List (Ty H V) × Ty H V)} →
    (xs ys : Args (ParameterTerms (CollectionSplices.extend cs) B) ps Γ) →
      askedUnder hs (places xs ys) = equations hs xs ys
  | _, .nil, .nil => rfl
  | _, .cons _ xs, .cons _ ys => congrArg (List.cons _) (askedUnder_places hs xs ys)

set_option smartUnfolding false in
/-- **The library's inferences of equality are these inferences**, which pass all hypotheses on. -/
theorem equality_instances :
    (EqualityLaw : Instances (relationTable js) B) = (equality (cs := cs) (B := B)).instances (declared js) := by
  funext ps q
  refine propext ⟨fun law => ?_, fun law => ?_⟩
  · have given {Γ : List (Ty H V)} (hs : Facts (relationTable js) B Γ) {ps qs j} (law : equality Γ ps j)
        (same : askedUnder hs ps = qs) :
        (equality (cs := cs) (B := B)).instances (declared js) qs ⟨Γ, hs, tested j⟩ :=
      same ▸ Laws.instances.mk (decl := declared js) (tests := claims H) hs law
    cases law with
    | refl hs t => exact given hs (.refl t) rfl
    | symm hs l r => exact given hs (.symm l r) (askedUnder_cons hs _ _)
    | trans hs l m r =>
      exact given hs (.trans l m r)
        ((askedUnder_cons hs _ _).trans (congrArg (List.cons _) (askedUnder_cons hs _ _)))
    | congr hs o xs ys => exact given hs (.congr o xs ys) (askedUnder_places hs xs ys)
  · obtain ⟨hs, law⟩ := law
    have given {ps qs q} (same : askedUnder hs ps = qs) (law : EqualityLaw qs q) :
        EqualityLaw (askedUnder hs ps) q := same ▸ law
    cases law with
    | refl t => exact EqualityLaw.refl hs t
    | symm l r => exact given (askedUnder_cons hs _ _) (EqualityLaw.symm hs l r)
    | trans l m r =>
      exact given ((askedUnder_cons hs _ _).trans (congrArg (List.cons _) (askedUnder_cons hs _ _)))
        (EqualityLaw.trans hs l m r)
    | congr o xs ys => exact given (askedUnder_places hs xs ys) (EqualityLaw.congr hs o xs ys)
end Library

/-! ## They are preserved by substitution -/

theorem places_moved (δ : Local B Γ Δ) : {ps : List (List (Ty H V) × Ty H V)} →
    (xs ys : Args (ParameterTerms (CollectionSplices.extend cs) B) ps Γ) →
      places (bindArgs δ xs) (bindArgs δ ys) = (places xs ys).map fun p => ⟨p.1, moved (liftSub δ p.1) p.2⟩
  | _, .nil, .nil => rfl
  | _, .cons _ xs, .cons _ ys => congrArg (List.cons _) (places_moved δ xs ys)

/-- **A substitution takes every instance of an inference of equality to an instance.** -/
theorem equality_stable : (equality (cs := cs) (B := B)).Stable := by
  intro Γ Δ δ ps j law
  cases law with
  | refl t => exact .refl (bind δ t)
  | symm l r => exact .symm (bind δ l) (bind δ r)
  | trans l m r => exact .trans (bind δ l) (bind δ m) (bind δ r)
  | congr o xs ys => exact places_moved δ xs ys ▸ .congr o (bindArgs δ xs) (bindArgs δ ys)

/-! ## No further inferences -/

/-- No further inferences for the tests. -/
def noLaws (tests : Schemes H Relation) : Laws tests B := fun _ _ _ => False

theorem noLaws_stable {tests : Schemes H Relation} : (noLaws (B := B) tests).Stable := fun _ _ _ law => law.elim

theorem noLaws_instances {decl tests : Schemes H Relation} :
    (noLaws (B := B) tests).instances decl = fun _ _ => False :=
  funext fun _ => funext fun _ => propext ⟨fun ⟨_, law⟩ => law, False.elim⟩
end Equality

end Mettapedia.GSLT.Compilation.Correctness.JudgmentsWithProofs
