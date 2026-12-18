module

public import Mettapedia.GSLT.Compilation.Correctness.NamedHistories
public import Mettapedia.GSLT.Compilation.Correctness.ModalCompilation

/-!
# Observations of the issued higher-order program

A choice from the parser is held fixed across a run. One can ask
about all firings or just those whose address and proof meet a given
test. The operational comparison induces the usual observations and
the action on filtered families.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.AuthoredCompilation

open _root_.CategoryTheory
open Mettapedia.OSLF.MeTTaIL Syntax
open Mettapedia.OSLF.Framework.GSLTTypeSynthesis
open Mettapedia.GSLT.Control (FrameSet)
open ContextualReduction (Observation)
open EvaluationScopedValues (scope scope_injective)
open IndexedOperational
open ModuleGrammar
open BinderProjection (congruence converts reduction run)

/-- The origin is a fact about the actual output of the parser and
compiler. Neither the program nor its conversion table is rebuilt
when the observation changes. -/
structure Execution where
  provider : Engine.RelationEnv
  independent : BinderProjection.Independent provider
  translation : Translation
  origin : ∃ text files pick, Issued provider text files pick translation
  reading : ScopedContexts.Reading
  select : Nat → Bool
  places : FrameSet

namespace Execution

variable (A : Execution)

theorem issued :
    A.translation.program = ScopedContexts.compile A.provider A.translation.entry.language := by
  obtain ⟨_,_,_,ok⟩ := A.origin
  exact ((issued_iff ..).mp ok).2

def source (see : Observation → Prop) : GSLT where
  Term := Pattern
  equations := congruence A.provider A.translation.entry.language
  rewrites x y := ∃ event, see event ∧
    reduction A.provider A.translation.entry.named A.reading A.places event x y
  rewrites_resp_left := by
    rintro x y z h ⟨a,ok,u,v,pre,fire,post⟩
    have e := (congruence A.provider A.translation.entry.language).iseqv
    exact ⟨z,⟨a,ok,u,v,e.trans (e.symm h) pre,fire,post⟩,e.refl _⟩
  rewrites_resp_right := by
    rintro x y z ⟨a,ok,u,v,pre,fire,post⟩ h
    exact ⟨a,ok,u,v,pre,fire,(congruence _ _).iseqv.trans post h⟩

variable (see : Observation → Prop)

def comparison : OperationalComparison (A.source see) where
  conversion := converts A.translation.program
  reduction x y := ∃ event, see event ∧
    run A.reading A.select A.places A.translation.program event (scope x) (scope y)
  converts := by
    intro x y
    rw [A.issued]
    exact BinderProjection.conversion_iff A.provider A.translation.entry.language x y
  steps := by
    intro x y
    rw [A.issued]
    apply exists_congr
    intro event
    apply and_congr_right
    intro _
    refine Iff.trans (BinderProjection.run_iff A.translation.entry.named A.reading A.select
      A.places A.independent event x (scope y)) ?_
    constructor
    · rintro ⟨v,h,same⟩
      obtain rfl := scope_injective same
      exact h
    · exact fun h => ⟨y,h,rfl⟩

abbrev target := (A.comparison see).target
abbrev modal := OperationalTheory.modal (A.comparison see).iso

theorem observations (P : EquationPredicate (A.target see)) (x : Pattern) :
    let Q := (A.modal see).toOperational.equationMap.pullback P
    (semanticDiamond (A.source see) Q x ↔ semanticDiamond (A.target see) P x) ∧
    (semanticReach (A.source see) Q x ↔ semanticReach (A.target see) P x) ∧
    (allNext Q x ↔ allNext P x) ∧ (mustReach Q x ↔ mustReach P x) ∧
    (semanticBox (A.source see) Q x ↔ semanticBox (A.target see) P x) := by
  let f := (A.modal see).toCoveredTranslation
  exact ⟨f.semanticDiamond_iff P x,f.semanticReach_iff P x,
    f.allNext_iff P x,f.mustReach_iff P x,box_of_incoming (A.modal see) P x⟩

theorem behavior {Atom : Type} (V : Atom → EquationPredicate (A.target see))
    (φ : HennessyMilner.Formula Atom Unit) (x y : Pattern) :
    let U := (A.modal see).toCoveredTranslation.valuation V
    ((logic V).sat φ x ↔ (logic U).sat φ x) ∧
    ((observed V).Bisimilar x y ↔ (observed U).Bisimilar x y) :=
  ⟨(A.modal see).toCoveredTranslation.formula_iff V φ x,
    (A.modal see).toCoveredTranslation.observed_iff V x y⟩

def theory : OperationalTheory := ⟨A.source see⟩
def program : OperationalTheory := ⟨A.target see⟩

def agreement : A.theory see ≅ A.program see := (A.comparison see).iso

/-- All operational arrows transport along the pointwise isomorphism.
This gives equivalent generated predicate theories on any Ind-object. -/
def natural := AuthoredStages.Comparison.natural
  (S := fun A => theory A see) (T := fun A => program A see) (fun A => A.agreement see)

noncomputable def predicates
    (X : Ind (InducedCategory OperationalTheory (fun A => theory A see))) :=
  ModalCompilation.generated (natural see) X

/-- Arrows lifting both incoming and outgoing steps carry the modalities
between different languages as well. -/
noncomputable def naturalPredicates :=
  ModalCompilation.natural (S := fun A => theory A see) (T := fun A => program A see)
    (fun A => A.agreement see)

#print axioms comparison
#print axioms observations
#print axioms behavior
#print axioms predicates
#print axioms naturalPredicates

end Execution
end Mettapedia.GSLT.Compilation.Correctness.AuthoredCompilation
