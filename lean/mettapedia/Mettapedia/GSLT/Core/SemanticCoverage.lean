module

public import Mettapedia.GSLT.Core.CoveredObservations
public import Mettapedia.GSLT.Core.SemanticImplementation
public import Mettapedia.GSLT.Core.OperationalColimitPathSupport

/-!
# Exact coverage for observations modulo equations

An existential observation follows every forward translation. Reflection
of all one-step observations is equivalent to lifting steps up to the
declared equations. This is also the precise criterion for preservation
of universal successor tests. The same condition suffices for eventual
success, the finitary modal language, and consistent infinite lifts.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.IndexedOperational

open Mettapedia.OSLF.Framework.GSLTTypeSynthesis
open HennessyMilner (Formula)
open OperationalColimits (carryPath)

universe u v
variable {S T : GSLT.{u}}

/-- Every target equation class is observed with all its representatives. -/
def quotientProjection (S : GSLT.{u}) : CoveredTranslation S (semanticTheory S) where
  mapTerm x := Quotient.mk S.equations x
  mapEquiv h := Quotient.sound h
  cover :=
    { mapStep := semanticStep_mk
      liftStep := by
        intro x y
        refine Quotient.inductionOn y ?_
        intro z h
        exact ⟨z,(semanticStep_mk_iff_step S x z).mp h,rfl⟩ }

/-- An equation-respecting predicate on terms as a predicate of classes. -/
def onClasses (P : EquationPredicate S) : EquationPredicate (semanticTheory S) where
  val := Quotient.lift P.val (fun _ _ h => propext (P.property h))
  property := by
    intro x y h
    change x = y at h
    rw [h]

namespace OperationalTranslation

variable (f : OperationalTranslation S T)

theorem may (P : EquationPredicate T) (x : S.Term) :
    semanticReach S (f.equationMap.pullback P) x → semanticReach T P (f.mapTerm x) := by
  rintro ⟨z,run,h⟩
  exact ⟨_,carryPath f run,h⟩

/-- Literal equality of the lifted endpoint is stronger than needed. -/
def CoversClasses : Prop :=
  ∀ x y, T.Step (f.mapTerm x) y → ∃ z, S.Step x z ∧ T.Equiv (f.mapTerm z) y

def covered (h : f.CoversClasses) : SemanticCoveredTranslation S T :=
  ⟨f, fun {_ _} edge => h _ _ edge⟩

theorem reflects_iff :
    (∀ (P : EquationPredicate T) x, semanticDiamond T P (f.mapTerm x) →
      semanticDiamond S (f.equationMap.pullback P) x) ↔ f.CoversClasses := by
  constructor
  · intro reflect x y edge
    let P : EquationPredicate T := ⟨fun z => T.Equiv z y, by
      intro a b same
      exact ⟨T.equations.iseqv.trans (T.equations.iseqv.symm same), T.equations.iseqv.trans same⟩⟩
    exact (gsltDiamond_spec S _ _).mp
      (reflect P x ((gsltDiamond_spec T _ _).mpr ⟨y,edge,T.equations.iseqv.refl _⟩))
  · intro lifts P x h
    obtain ⟨y,edge,p⟩ := (gsltDiamond_spec T _ _).mp h
    obtain ⟨z,step,same⟩ := lifts _ _ edge
    exact (gsltDiamond_spec S _ _).mpr ⟨z,step,(P.property same).mpr p⟩

theorem universal_iff :
    (∀ (P : EquationPredicate T) x, allNext (f.equationMap.pullback P) x →
      allNext P (f.mapTerm x)) ↔ f.CoversClasses := by
  constructor
  · intro preserve x y edge
    let P : EquationPredicate T := ⟨fun z => ∃ a, S.Step x a ∧ T.Equiv (f.mapTerm a) z, by
      intro a b same
      exact ⟨fun ⟨z,h,e⟩ => ⟨z,h,T.equations.iseqv.trans e same⟩,
        fun ⟨z,h,e⟩ => ⟨z,h,T.equations.iseqv.trans e (T.equations.iseqv.symm same)⟩⟩⟩
    exact preserve P x (fun z step => ⟨z,step,T.equations.iseqv.refl _⟩) y edge
  · intro lifts P x h y edge
    obtain ⟨z,step,same⟩ := lifts _ _ edge
    exact (P.property same).mp (h z step)

end OperationalTranslation

namespace SemanticCoveredTranslation

variable (f : SemanticCoveredTranslation S T)

/-- A single common target for comparing a source execution with a
target execution at their observation scale. -/
def project : CoveredTranslation S (semanticTheory T) :=
  (quotientProjection S).comp f.onSemanticTheories

theorem reach (P : EquationPredicate T) (x : S.Term) :
    semanticReach S (f.toOperational.equationMap.pullback P) x ↔
      semanticReach T P (f.mapTerm x) :=
  (f.project.semanticReach_iff (onClasses P) x).trans
    ((quotientProjection T).semanticReach_iff (onClasses P) (f.mapTerm x)).symm

theorem must (P : EquationPredicate T) (x : S.Term) :
    mustReach (f.toOperational.equationMap.pullback P) x ↔ mustReach P (f.mapTerm x) :=
  (f.project.mustReach_iff (onClasses P) x).trans
    ((quotientProjection T).mustReach_iff (onClasses P) (f.mapTerm x)).symm

theorem modal {Atom : Type v} (V : Atom → EquationPredicate T) (φ : Formula Atom Unit) (x : S.Term) :
    (logic V).sat φ (f.mapTerm x) ↔
      (logic (fun a => f.toOperational.equationMap.pullback (V a))).sat φ x :=
  ((quotientProjection T).formula_iff (fun a => onClasses (V a)) φ (f.mapTerm x)).symm.trans
    (f.project.formula_iff (fun a => onClasses (V a)) φ x)

theorem observed_bisimilar {Atom : Type v} (V : Atom → EquationPredicate T) (x y : S.Term) :
    (observed V).Bisimilar (f.mapTerm x) (f.mapTerm y) ↔
      (observed (fun a => f.toOperational.equationMap.pullback (V a))).Bisimilar x y :=
  ((quotientProjection T).observed_iff (fun a => onClasses (V a)) (f.mapTerm x) (f.mapTerm y)).symm.trans
    (f.project.observed_iff (fun a => onClasses (V a)) x y)

/-- Every term of the stream is aligned with the same lifted run. -/
theorem infinite (x : S.Term) (path : ℕ → T.Term) (start : T.Equiv (f.mapTerm x) (path 0))
    (next : ∀ n, T.Step (path n) (path (n+1))) :
    ∃ run : ℕ → S.Term, run 0 = x ∧ (∀ n, S.Step (run n) (run (n+1))) ∧
      ∀ n, T.Equiv (f.mapTerm (run n)) (path n) := by
  obtain ⟨r,s,h,e⟩ := f.project.lift_stream x (fun n => Quotient.mk T.equations (path n))
    (Quotient.sound start) (fun n => semanticStep_mk (next n))
  exact ⟨r,s,h,fun n => Quotient.exact (e n)⟩

end SemanticCoveredTranslation

end Mettapedia.GSLT.IndexedOperational
