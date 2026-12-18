module

public import Mettapedia.GSLT.Core.IndexedOperational
public import Mettapedia.GSLT.Core.InevitableObservation
public import Mettapedia.GSLT.Logic.HennessyMilnerTransport
public import Mettapedia.OSLF.Framework.LanguageIndexedModalFunctor

/-!
# Observations transported by local lifts

Forward steps preserve possible outcomes. Lifting steps leaving image
states makes universal successor tests and inevitable success exact as well.
A deadlock before success is a failure of inevitability, as is an infinite
execution avoiding success. The right adjoint of the OSLF diamond instead
tests all *predecessors*. Its exact transport uses incoming lifting.

Atomic observations are equation-invariant. Pulling them back along a
covered translation transports arbitrary finite Hennessy–Milner formulas
and bisimilarity relative to those observations.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.IndexedOperational

open Mettapedia.OSLF.Framework.GSLTTypeSynthesis
open Mettapedia.OSLF.Framework.LanguageIndexedModalFunctor (ModalTranslation)
open InevitableObservation (Inevitable)
open HennessyMilner (System SystemCover Formula)

universe u v

variable {S T : GSLT.{u}}

/-- Universal quantification over the successors, vacuous at a deadlock. -/
def allNext (P : EquationPredicate S) : EquationPredicate S where
  val x := ∀ y, S.Step x y → P y
  property := by
    have move {x y : S.Term} (e : S.Equiv x y) (p : ∀ t, S.Step y t → P t) :
        ∀ t, S.Step x t → P t := by
      intro t a
      obtain ⟨z, b, same⟩ := S.rewrites_resp_left e a
      exact (P.property same).mpr (p z b)
    intro x y e
    exact ⟨move (S.equations.iseqv.symm e), move e⟩

theorem rebaseMust (P : EquationPredicate S) {x : S.Term}
    (h : Inevitable S.Step P.val x) :
    ∀ y, S.Equiv x y → Inevitable S.Step P.val y := by
  induction h with
  | hit p => exact fun _ e => .hit ((P.property e).mp p)
  | @progress x enabled _ ih =>
    intro y e
    obtain ⟨a, edge⟩ := enabled
    obtain ⟨b, go, _⟩ := S.rewrites_resp_left e edge
    refine .progress ⟨b, go⟩ ?_
    intro z next
    obtain ⟨w, step, eq⟩ := S.rewrites_resp_left (S.equations.iseqv.symm e) next
    exact ih w step z (S.equations.iseqv.symm eq)

/-- Success on every maximal execution, including success at the initial state. -/
def mustReach (P : EquationPredicate S) : EquationPredicate S where
  val := Inevitable S.Step P.val
  property := fun {_ _} e =>
    ⟨fun h => rebaseMust P h _ e, fun h => rebaseMust P h _ (S.equations.iseqv.symm e)⟩

/-- A forward map can add branches. Universal tests therefore pull back
from target to source. -/
theorem OperationalTranslation.allNext_of_map (f : OperationalTranslation S T)
    (P : EquationPredicate T) (x : S.Term) :
    f.equationMap.pullback (allNext P) x → allNext (f.equationMap.pullback P) x :=
  fun h _ edge => h _ (f.mapStep edge)

namespace CoveredTranslation

variable (f : CoveredTranslation S T) (P : EquationPredicate T)

theorem allNext_iff (x : S.Term) :
    allNext (f.toOperational.equationMap.pullback P) x ↔
      f.toOperational.equationMap.pullback (allNext P) x := by
  refine ⟨?_, f.toOperational.allNext_of_map P x⟩
  intro h y edge
  obtain ⟨z, step, rfl⟩ := f.cover.liftStep edge
  exact h z step

theorem mustReach_iff (x : S.Term) :
    mustReach (f.toOperational.equationMap.pullback P) x ↔
      f.toOperational.equationMap.pullback (mustReach P) x := by
  change Inevitable S.Step (fun y => P.val (f.mapTerm y)) x ↔
    Inevitable T.Step P.val (f.mapTerm x)
  constructor
  · intro h
    induction h with
    | hit p => exact .hit p
    | progress enabled _ ih =>
      obtain ⟨y, step⟩ := enabled
      refine .progress ⟨_, f.cover.mapStep step⟩ ?_
      intro z edge
      obtain ⟨w, move, rfl⟩ := f.cover.liftStep edge
      exact ih w move
  · intro h
    generalize hx : f.mapTerm x = y at h
    induction h generalizing x with
    | hit p => exact .hit (hx.symm ▸ p)
    | progress enabled _ ih =>
      subst hx
      obtain ⟨z, edge⟩ := enabled
      obtain ⟨w, step, _⟩ := f.cover.liftStep edge
      exact .progress ⟨w, step⟩ fun z next => ih _ (f.cover.mapStep next) _ rfl

/-- Every entire infinite target execution from an image state lifts
to a single infinite source execution, with pointwise equality of the
images. The construction is by dependent recursion on the prefix length. -/
theorem lift_stream (x : S.Term) (path : Nat → T.Term)
    (start : f.mapTerm x = path 0) (next : ∀ n, T.Step (path n) (path (n + 1))) :
    ∃ run : Nat → S.Term, run 0 = x ∧ (∀ n, S.Step (run n) (run (n + 1))) ∧
      ∀ n, f.mapTerm (run n) = path n := by
  let fibre (n : Nat) := {a : S.Term // f.mapTerm a = path n}
  have advance (n : Nat) (a : fibre n) : ∃ b : fibre (n + 1), S.Step a.val b.val := by
    obtain ⟨z, h, hz⟩ := f.cover.liftStep (sourceTerm := a.val)
      (targetTerm := path (n + 1)) (by rw [a.property]; exact next n)
    exact ⟨⟨z, hz⟩, h⟩
  let run : ∀ n, fibre n :=
    Nat.rec (motive := fibre) ⟨x, start⟩ (fun n a => (advance n a).choose)
  exact ⟨fun n => (run n).val, rfl, fun n => (advance n (run n)).choose_spec,
    fun n => (run n).property⟩

end CoveredTranslation

/-- For equation-invariant predicates the incoming lift need only
recover the predecessor up to the target equations. -/
def LiftsPredecessors (f : OperationalTranslation S T) : Prop :=
  ∀ x y, T.Step y (f.mapTerm x) → ∃ z, S.Step z x ∧ T.Equiv (f.mapTerm z) y

/-- The box is exact on semantic predicates precisely under this lift. -/
theorem box_iff_lifts (f : OperationalTranslation S T) :
    (∀ (P : EquationPredicate T) x,
      semanticBox S (f.equationMap.pullback P) x ↔ semanticBox T P (f.mapTerm x)) ↔
    LiftsPredecessors f := by
  constructor
  · intro exactAt x y edge
    let P : EquationPredicate T :=
      ⟨fun z => ∃ a, S.Step a x ∧ T.Equiv (f.mapTerm a) z, by
        intro a b eq
        exact ⟨fun ⟨w, h, e⟩ => ⟨w, h, T.equations.iseqv.trans e eq⟩,
          fun ⟨w, h, e⟩ => ⟨w, h, T.equations.iseqv.trans e (T.equations.iseqv.symm eq)⟩⟩⟩
    have localTest : semanticBox S (f.equationMap.pullback P) x :=
      (gsltBox_spec S _ _).mpr (fun z hz => ⟨z, hz, T.equations.iseqv.refl _⟩)
    exact (gsltBox_spec T _ _).mp ((exactAt P x).mp localTest) y edge
  · intro lifts P x
    change gsltBox S _ _ ↔ gsltBox T _ _
    rw [gsltBox_spec, gsltBox_spec]
    constructor
    · intro h y edge
      obtain ⟨z, step, eq⟩ := lifts x y edge
      exact (P.property eq).mp (h z step)
    · exact fun h _ edge => h _ (f.mapStep edge)

theorem box_of_incoming (f : ModalTranslation S T) (P : EquationPredicate T) (x : S.Term) :
    semanticBox S (f.toOperational.equationMap.pullback P) x ↔ semanticBox T P (f.mapTerm x) :=
  (box_iff_lifts f.toOperational).mpr (fun _ _ h => by
    obtain ⟨z, s, rfl⟩ := f.liftIncoming h
    exact ⟨z, s, T.equations.iseqv.refl _⟩) P x

variable {Atom : Type v}

/-- Choose atomic state predicates, each independent of equation representatives. -/
def observed (V : Atom → EquationPredicate S) : ObservedGSLT S :=
  ⟨Atom, fun a => (V a).val⟩

abbrev logic (V : Atom → EquationPredicate S) : System S :=
  System.ofObserved (observed V) (fun a {_ _} h => (V a).property h)

namespace CoveredTranslation

variable (f : CoveredTranslation S T) (V : Atom → EquationPredicate T)

abbrev valuation := fun a => f.toOperational.equationMap.pullback (V a)

def withValuation : SystemCover (logic (f.valuation V)) (logic V) :=
  SystemCover.ofStepCover f.cover f.mapEquiv (observed (f.valuation V)) (observed V)
    (fun a {_ _} h => (f.valuation V a).property h) (fun a {_ _} h => (V a).property h) _root_.id (fun _ _ => Iff.rfl)

theorem formula_iff (φ : Formula Atom Unit) (x : S.Term) :
    (logic V).sat φ (f.mapTerm x) ↔ (logic (f.valuation V)).sat φ x := by
  have h := (f.withValuation V).sat_map φ x
  change (logic V).sat (φ.map _root_.id _root_.id) (f.mapTerm x) ↔ _ at h
  erw [HennessyMilner.Formula.map_id φ] at h
  exact h

/-- No image-finiteness assumption is needed to transport bisimilarity. -/
theorem observed_iff (x y : S.Term) :
    (observed V).Bisimilar (f.mapTerm x) (f.mapTerm y) ↔
      (observed (f.valuation V)).Bisimilar x y := by
  rw [← System.ofObserved_bisimilar_iff (observed V) (fun a {_ _} h => (V a).property h),
    ← System.ofObserved_bisimilar_iff (observed (f.valuation V)) (fun a {_ _} h => (f.valuation V a).property h)]
  exact (f.withValuation V).bisimilar_map_iff Function.surjective_id Function.surjective_id _ _

end CoveredTranslation

end Mettapedia.GSLT.IndexedOperational
