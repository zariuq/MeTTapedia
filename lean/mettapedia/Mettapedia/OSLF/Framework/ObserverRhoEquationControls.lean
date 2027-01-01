module

public import Mettapedia.OSLF.Framework.ObserverRhoCorrespondence

/-!
# Changing the rho equation profile changes what can be seen

The extra wrapper, zeros and quote/drop disappear for the declared
equations. The parameter under the input remains observable. In contrast
the structural single-step game can already tell a bag from an input
without examining their contents.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.OSLF.Framework.ObserverExtension.Scoped

open Mettapedia.OSLF.MeTTaIL
open Syntax Match MatchSpec Engine ContextualStep ReflectiveCanonical ReflectiveSubstitution
open ObserverReconstruction

open Substitution

namespace Mixed

variable {base : BasePremiseEvaluator} {lang : LanguageDef.Source} {cut : CollType}
  {p q : Pattern} {xs ys : List Pattern}

namespace Declared

open DerivedContexts
open Mettapedia.GSLT.LanguageDef.WellSorted
open Mettapedia.GSLT.LanguageDef.EquationSemantics (DerivedInstance AlgebraRule SortedAt)

variable {source : LanguageDef.Source} {env : RelationEnv}

namespace Rho

open Mettapedia.Languages.ProcessCalculi.RhoCalculus.DerivedEquationCompleteness
open Mettapedia.Languages.ProcessCalculi.RhoCalculus.Canonical (canonicalize)
open Mettapedia.OSLF.NativeTypes.Instances.Rho.TypedEquations

open Mettapedia.OSLF.NativeTypes.GeneratedLogic (ObjectEquivalent)
open Mettapedia.OSLF.NativeTypes.GeneratedLogic.Rho
  (domain process process_iff name name_iff continuation_cases reading objectEquivalent_iff)
open Mettapedia.OSLF.NativeTypes.Instances.Rho.Canonical (admit_exact)
open Mettapedia.Languages.ProcessCalculi.RhoCalculus (StructuralCongruence)

namespace Controls

def nil : Pattern := .apply "PZero" []
def channel : Pattern := .apply "NQuote" [nil]
def dropOf (x : Pattern) : Pattern := .apply "PDrop" [x]
def short := Scoped.Rho.input channel none (dropOf (.bvar 0))
def long := bag [nil,bag [Scoped.Rho.input (.apply "NQuote" [dropOf channel]) none
    (dropOf (.bvar 0)),nil]]
def different := Scoped.Rho.input channel none (dropOf channel)

theorem left : process short = true := by decide +kernel
theorem right : process long = true := by decide +kernel
theorem changed : process different = true := by decide +kernel

theorem same : StructuralCongruence short long := by
  refine .symm _ _ (.trans _ _ _ (.par_nil_left _)
    (.trans _ _ _ (.par_nil_right _) ?_))
  exact Mettapedia.Languages.ProcessCalculi.RhoCalculus.Canonical.applyCongruence_of_forall₂
    "PInput" (.cons (.quote_drop channel) (.cons (.refl _) .nil))

theorem distinct : ¬ StructuralCongruence short different := by
  rw [← coreEquiv_iff_structuralCongruence ((admit_exact _).mp left)
    ((admit_exact _).mp changed),coreEquiv_iff_canonicalize_eq ((admit_exact _).mp left)
    ((admit_exact _).mp changed)]
  decide +kernel

theorem structural_separates (base : BasePremiseEvaluator) :
    ¬ Raw.Bisimilar base language short long := by
  intro h
  have e := (raw (base := base) (x := closed left) (y := closed right)
    (process_iff.mp left).2.1).mp h
  obtain ⟨_,bad,_⟩ := Raw.app_inv (structural_iff.mpr e)
  cases bad

/-- Merely changing the equality on whole commands is insufficient.
The literal closed-bag barb is already incompatible with the declared
unit and singleton equations. -/
theorem literal_barb_fails (base : BasePremiseEvaluator) (env : RelationEnv) :
    (theory env rhoCalc).r short long ∧
      ¬ Raw.EquivalentWith (theory env rhoCalc) base language short long := by
  refine ⟨(closed_equations left right).mpr same,?_⟩
  rintro ⟨R,b,h⟩
  obtain ⟨_,bad⟩ := b.barbs (b.flip h) .closedBag ⟨_,rfl⟩
  cases bad

theorem declared_agrees (base : BasePremiseEvaluator) (env : RelationEnv) :
    (observer base env FreeTypeContext.empty).Bisimilar processContext (closed left) (closed right) ∧
    ¬ (observer base env FreeTypeContext.empty).Bisimilar processContext (closed left) (closed changed) :=
  ⟨(closed_reconstruction left right).1.mpr same,
    fun h => distinct ((closed_reconstruction left changed).1.mp h)⟩

theorem finite_test (base : BasePremiseEvaluator) (env : RelationEnv) :
    ∃ φ, GSLT.HigherOrderModal.Holds (observer base env FreeTypeContext.empty) φ (closed left) ∧
      GSLT.HigherOrderModal.Holds (observer base env FreeTypeContext.empty) φ (closed right) ∧
      ¬ GSLT.HigherOrderModal.Holds (observer base env FreeTypeContext.empty) φ (closed changed) := by
  obtain ⟨φ,test⟩ := closed_characteristic (base := base) (env := env) left
  exact ⟨φ,(test left).mpr (.refl _),(test right).mpr same,fun h => distinct ((test changed).mp h)⟩

end Controls

end Rho

end Declared

end Mixed

end Mettapedia.OSLF.Framework.ObserverExtension.Scoped

