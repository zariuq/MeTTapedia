module

public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.SortExtensions
public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.SortSelectors
public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.HeadNumericModel

/-!
# Universe and numeral tests along ordinary interpretations

A forward action preserving expression constructors transports
observations of both literal questions and the two selector
equations. It need not preserve all constant heads.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource

open Mettapedia.Languages.Lean.Spec
open NatShapeLattice
open _root_.Lean (Name)

namespace SortObservation

open HeadAction (NumericTarget)
open Revision (Theory)
open TypeGeneration (SortsUnique SortsApart Proposition Identifies)
open ReadbackTerms (Entered)
open InversionTransfer (SortMorphism)
open InertShapeInversion (InertCtx)
open NatWeakHead (TypePath)
open NatLitArith (litE natE)
open Revision.BinaryDigits (choose)

variable {P : Name → Prop} {Γ : List LocalDecl} {U i j : Nat} {t u : Theory} {φ : Expr → Expr}
    {R yes no op c A : Expr} {a b d : Bool}

structure LevelsAt (t : Theory) (U : Nat) (P : Name → Prop) : Prop where
  unique : SortsUnique t U .safe P
  apart : SortsApart t U
  sorts : ∀ ⦃Γ l k⦄, InertCtx t U Γ → TypePath t U .safe Γ (.sort l) (.sort k) → l ≈ k

theorem LevelsAt.pullback (mor : SortMorphism t u U φ) (h : LevelsAt u U P) : LevelsAt t U P :=
  ⟨h.unique.pullback mor,mor.transfer_sort_forallE_false h.apart,
    fun _ _ _ ctx path => mor.transfer_sorts (fun {_ _ _} c p => h.sorts c p) ctx path⟩

theorem Sparse.levels {on : Bool} (h : Sparse on t) (ok : TypeGeneration.Generation t .safe)
    (U : Nat) (P : Name → Prop) : LevelsAt t U P :=
  ⟨h.sound.unique ok,h.sound.disjoint,fun _ _ _ ctx => h.sound.sorts (safe ctx)⟩

abbrev Numerical (t : Theory) := NumericTarget (Sparse true) t

variable (target : Numerical t)
include target

theorem numerical_levels (U : Nat) (P : Name → Prop) : LevelsAt t U P := by
  obtain ⟨_,_,h,_,_,_,ok,_,active⟩ := target
  exact (active.levels ok U P).pullback (h.morphism U)

variable (ctx : Entered .introduced U P t .safe Γ)
include ctx

theorem reflected (typed : Revision.Derives t U .safe Γ (litE i) (litE j) A) : i = j := by
  obtain ⟨u,φ,h,_,_,_,ok,_,active⟩ := target
  have move := h.morphism U
  have permit := safe (UniverseObservation.entered ok (TypeGeneration.translated (Q := P) move ctx))
  have read := move.map_derives typed
  rw [litE,litE,h.action.literal,h.action.literal] at read
  exact numbers active.sound.toModel permit read

theorem operations (installed : NumericImport.Installed t)
    (table : ConditionalRounds.Table t U .safe Γ R yes no op c a b d) :
    ¬ Proposition t U .safe Γ R ∧ CommonCalls.Operations t U .safe Γ R op c := by
  have basis := installed.basis (U := U) (s := .safe) (Γ := Γ)
  have impossible : ¬ Identifies t U .safe Γ natE :=
    fun same => Nat.zero_ne_one (reflected target ctx (same (basis.numeral 0) (basis.numeral 1)))
  refine ⟨?_,table.support.resolve_right impossible⟩
  intro small
  obtain ⟨u,φ,h,_,_,_,ok,_,active⟩ := target
  have move := h.morphism U
  have permit := safe (UniverseObservation.entered ok (TypeGeneration.translated (Q := P) move ctx))
  have typed := move.map_derives (table.ff.symm.trans table.ff)
  have one := move.map_derives (table.first (basis.numeral 0) (basis.numeral 1))
  have two := move.map_derives (table.second (basis.numeral 0) (basis.numeral 1))
  have prop := move.map_derives small
  rw [move.map_sort] at prop
  simp only [choose,Revision.LiteralFunctions.apply₂,h.action.app,litE,h.action.literal] at one two
  exact selector (c := φ c) (w := φ yes) active.sound.toModel permit typed one two prop

end SortObservation
end Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource
