module

public import Mettapedia.OSLF.Framework.ObserverDeclaredRho
public import Mettapedia.OSLF.NativeTypes.GeneratedLogic.RhoCanonicalForms

/-!
# Correspondence with rho's sealed typed reading

On the admitted object domain the declared equality and the typed reading
are equivalent. A single finite mixed observation characterizes an entire
rho structural-congruence class on closed processes. The tests have
well-sorted ports at open telescopes; the endpoints of this corollary
satisfy rho's stronger sealing and canonical-metadata requirements too.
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

theorem domain_shape (good : domain p = true) :
    isObjectPattern p = true ∧ p.hasCanonicalBinderMetadata = true := by
  simp only [domain,Bool.or_eq_true] at good
  rcases good with (h|h)|h
  · obtain ⟨_,obj,_,canonical⟩ := process_iff.mp h
    exact ⟨obj,canonical⟩
  · obtain ⟨_,obj,_,canonical⟩ := name_iff.mp h
    exact ⟨obj,canonical⟩
  · obtain ⟨body,rfl,good,canonical⟩ := continuation_cases h
    exact ⟨good.object,canonical⟩

theorem domain_equations (left : domain p = true) (right : domain q = true) :
    ReferenceStep.Equivalent env rhoCalc p.eraseBinderMetadata q.eraseBinderMetadata ↔
      ObjectEquivalent env rhoCalc reading p q := by
  rw [Pattern.eraseBinderMetadata_eq_self_of_canonical (domain_shape left).2,
    Pattern.eraseBinderMetadata_eq_self_of_canonical (domain_shape right).2]
  exact ⟨fun h => (objectEquivalent_iff left right).mpr (canonicalize_eq_of_equivalent h),
    fun h => h.declared rhoCalc_unconditional⟩

theorem typed_reading {i : Sorted.Context} {x y : State (At rhoCalc FreeTypeContext.empty) i}
    (ordinary : ordinarySort i.2 = true) (left : domain x.val = true) (right : domain y.val = true) :
    ((observer base env FreeTypeContext.empty).Bisimilar i x y ↔
      ObjectEquivalent env rhoCalc reading x.val y.val) ∧
    (GSLT.HigherOrderModal.Equivalent (observer base env FreeTypeContext.empty) i x y ↔
      ObjectEquivalent env rhoCalc reading x.val y.val) := by
  have h := signature.all_objects (base := base) (env := env) (x := x) (y := y)
    coverage ordinary (domain_shape left).1
  exact ⟨h.1.trans (domain_equations left right),h.2.trans (domain_equations left right)⟩

abbrev processContext : Sorted.Context := ([],TypeExpr.proc)

def closed {p : Pattern} (h : process p = true) :
    State (At rhoCalc FreeTypeContext.empty) processContext :=
  ⟨p,(process_iff.mp h).1,rfl⟩

theorem closed_equations (left : process p = true) (right : process q = true) :
    ReferenceStep.Equivalent env rhoCalc p.eraseBinderMetadata q.eraseBinderMetadata ↔
      StructuralCongruence p q := by
  have first : domain p = true := by simp [domain,left]
  have second : domain q = true := by simp [domain,right]
  have l := (admit_exact _).mp left
  have r := (admit_exact _).mp right
  exact (domain_equations first second).trans
    ((objectEquivalent_iff first second).trans
      ((coreEquiv_iff_canonicalize_eq l r).symm.trans (coreEquiv_iff_structuralCongruence l r)))

theorem closed_reconstruction (left : process p = true) (right : process q = true) :
    ((observer base env FreeTypeContext.empty).Bisimilar processContext (closed left) (closed right) ↔
      StructuralCongruence p q) ∧
    (GSLT.HigherOrderModal.Equivalent (observer base env FreeTypeContext.empty)
      processContext (closed left) (closed right) ↔ StructuralCongruence p q) := by
  have h := all_objects (base := base) (env := env) (x := closed left) (y := closed right)
    (process_iff.mp left).2.1
  exact ⟨h.1.trans (closed_equations left right),h.2.trans (closed_equations left right)⟩

theorem closed_characteristic (left : process p = true) :
    ∃ φ, ∀ {q} (right : process q = true),
      GSLT.HigherOrderModal.Holds (observer base env FreeTypeContext.empty) φ (closed right) ↔
        StructuralCongruence p q := by
  obtain ⟨φ,h⟩ := characteristic (base := base) (env := env) (x := closed left)
    (process_iff.mp left).2.1
  exact ⟨φ,fun right => (h (closed right)).trans (closed_equations left right)⟩

end Rho

end Declared

end Mixed

end Mettapedia.OSLF.Framework.ObserverExtension.Scoped

