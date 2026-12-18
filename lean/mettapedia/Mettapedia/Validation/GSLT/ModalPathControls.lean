module

public import Mettapedia.GSLT.Compilation.Correctness.IndFiringModal
public import Mettapedia.GSLT.Compilation.Correctness.ModalObservationTransport
public import Mettapedia.GSLT.Logic.SaturatedRelativeBisimilarityControls

/-!
# A path interpretation with one surviving branch

The two moves out of the fork are sent to the first step of a line
and to both steps in sequence. Only the former can witness a diamond.
It suffices for coverage at the source of the line. A second example
shows why an observer allowed to act after each step can distinguish
more processes than one limited to the initial state.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Validation.GSLT.ModalPathControls

open Mettapedia.GSLT
open Mettapedia.GSLT.IndexedOperational
open Mettapedia.GSLT.Compilation.Correctness.ModalReceipts
open Mettapedia.GSLT.Compilation.Correctness.ModalObservationTransport.Counterexamples
open Mettapedia.GSLT.Compilation.Correctness.CompilationMorphisms.Controls
open Mettapedia.OSLF.Framework.GSLTTypeSynthesis

def line : PathTranslation branchTgt pathTgt where
  mapTerm x := match x with
    | .a => .a
    | .ok => .m
    | .bad => .b
  mapEquiv h := by cases h; rfl
  mapStep h := by
    cases h with
    | good => exact ⟨.m, .step .first (.refl _), rfl⟩
    | fail => exact ⟨.b, .step .first (.step .second (.refl _)), rfl⟩

abbrev image : EquationRespectingMap branchTgt pathTgt := ⟨line.mapTerm,line.mapEquiv⟩

def observe (S : GSLT.{0}) (f : EquationRespectingMap S pathTgt) : Readings S TwoStepState where
  valuation z := f.pullback (point pathTgt z)
  Literal z x b := PLift (pathTgt.Equiv (f.toFun x) z ↔ b = true)
  valid proof := proof.down
  Edge x := Σ y, PLift (S.Step x y)
  target e := e.1
  checked e := e.2.down

abbrev fork := observe branchTgt image
abbrev chain := observe pathTgt ⟨id,fun h => h⟩

theorem available : Supplied chain where
  literal _ _ _ h := ⟨⟨h⟩⟩
  step _ y h := ⟨⟨y,⟨h⟩⟩,rfl⟩

def short : fork.Edge .a := ⟨.ok,⟨.good⟩⟩
def long : fork.Edge .a := ⟨.bad,⟨.fail⟩⟩

def single : Receipt.Selector fork := fun e =>
  match e.1 with
  | BranchState.ok => true
  | _ => false

theorem bothMoves : Covers fork [short,long] := by
  intro y step
  cases step with
  | good => exact ⟨short,.head _,rfl⟩
  | fail => exact ⟨long,.tail _ (.head _),rfl⟩

def allMoves : Receipt fork (every .top) .a true :=
  Receipt.all [short,long] bothMoves (fun _ _ => .top)

theorem one_survives :
    Nonempty (Receipt.Images image chain single (allMoves.uses single)) ∧
    Nonempty (Receipt chain (every .top) .a true) := by
  have ok : Nonempty (Receipt.Images image chain single (allMoves.uses single)) := by
    apply (Receipt.images_iff image available ..).mpr
    refine ⟨fun _ _ => Iff.rfl,?_,?_⟩
    · intro x e h
      change Receipt.Use.edge e ∈
        [Receipt.Use.coverage BranchState.a [short,long] bothMoves,Receipt.Use.edge short] at h
      simp only [List.mem_cons,List.not_mem_nil,or_false] at h
      rcases h with h|h
      · cases h
      · cases h
        exact TgtTwoStep.first
    · intro x rows closed h y step
      change Receipt.Use.coverage x rows closed ∈
        [Receipt.Use.coverage BranchState.a [short,long] bothMoves,Receipt.Use.edge short] at h
      simp only [List.mem_cons,List.not_mem_nil,or_false] at h
      rcases h with h|h
      · cases h
        cases step
        exact ⟨short,.head _,rfl⟩
      · cases h
  exact ⟨ok,ok.elim fun h => ⟨transferUsing image allMoves single h⟩⟩

/-- Trying to keep both branches would demand a direct jump to the
last state. Keeping neither would miss the first move. -/
theorem neither_extreme :
    ¬ Nonempty (Receipt.Images image chain (fun _ => true) (allMoves.uses fun _ => true)) ∧
    ¬ Nonempty (Receipt.Images image chain (fun _ => false) (allMoves.uses fun _ => false)) := by
  constructor
  · rintro ⟨images⟩
    have e := images.edge long (.tail _ (.tail _ (.head _)))
    have move := chain.checked e.val
    rw [e.property] at move
    change TgtTwoStep .a .b at move
    cases move
  · rintro ⟨images⟩
    obtain ⟨e,hit,_⟩ := images.cover .a [short,long] bothMoves (.head _) .m .first
    exact (by simp at hit)

theorem lost_witness :
    Nonempty (Receipt fork (.dia () (.atom .b)) .a true) ∧
    ¬ Nonempty (Receipt chain (.dia () (.atom .b)) .a true) := by
  refine ⟨⟨.witness long (.atom ⟨iff_of_true rfl rfl⟩)⟩,?_⟩
  rintro ⟨r⟩
  obtain ⟨x,move,eq⟩ := r.sound.mpr rfl
  cases move
  have impossible : TwoStepState.m = .b := eq
  cases impossible

open _root_.CategoryTheory
open Mettapedia.GSLT.Compilation.Correctness.ModalCompilation
open Mettapedia.GSLT.AdmissibleContextCongruence
open Mettapedia.GSLT.AdmissibleContextCongruence.SaturatedControls.FrozenRelease

/-- Freezing before the first move prevents either release. Freezing
after the first move distinguishes the residuals. Every operational
presentation of the same system retains this distinction. -/
theorem freeze_after_release {Y : OperationalTheory}
    (e : (⟨frozenGSLT⟩ : OperationalTheory) ≅ Y) :
    let A := admissible e (⊤ : AdmissibleClass frozenRules)
    let obs := observations e frozenRelease
    let x := e.hom.mapTerm (false, .start)
    let y := e.hom.mapTerm (false, .startAlt)
    A.ContextualEquiv obs x y ∧ ¬ A.RelEquiv obs x y := by
  dsimp only
  rw [contextual_iff, saturated_iff, OperationalTheory.inverse, OperationalTheory.inverse]
  exact ⟨contextualEquiv_start, not_relEquiv_start⟩

#print axioms freeze_after_release

#print axioms one_survives
#print axioms neither_extreme
#print axioms lost_witness

end Mettapedia.Validation.GSLT.ModalPathControls
