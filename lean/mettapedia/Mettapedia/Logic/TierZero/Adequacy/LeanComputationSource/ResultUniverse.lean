module

public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.TypingTransfer
public import Mettapedia.Languages.Lean.Spec.LevelJoins
public import Mettapedia.Languages.Lean.Spec.Versions.RevisionCheck

/-!
# A forced result universe can exclude a typing

Inverting a blocked application can determine its type without
computing the application. When that type leads to a sort, its level
must agree with the successor of any sort to which the application is
convertible. This is a necessary condition only.

The argument uses the laws of the particular theory and an introduced
context. The example discharges those hypotheses in the empty theory
and leaves the head of the application as a local function.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource

open Mettapedia.Languages.Lean.Spec
open Revision (Theory)
open ReadbackTerms (Entered)
open _root_.Lean (Name DefinitionSafety)
open Lean4Lean (VLevel)

namespace TypeGeneration

variable {t : Theory} {U : Nat} {s : DefinitionSafety} {Γ : List LocalDecl}
    {P : Name → Prop} {A B v f X Y x : Expr} {l m : VLevel}

section
variable (ok : Generation t s) (laws : ShapeLaws t U s P)
    (ctx : Entered .introduced U P t s Γ)
include ok laws ctx

theorem Principal.universe (forced : Principal t U s Γ A B)
    (result : Path t U s Γ B (.sort m)) (level : l.WF U)
    (agreement : Path t U s Γ A (.sort l)) : m ≈ VLevel.succ l := by
  have sort : Revision.Derives t U s Γ (.sort l) (.sort l) (.sort (.succ l)) :=
    .sortDF level level (VLevel.equiv_def.mpr fun _ => rfl)
  cases laws.levels.collapse ok ctx agreement with
  | same => exact laws.inversion.sorts ctx (result.symm.trans (forced sort))
  | atSort step =>
    have left := laws.inversion.sorts ctx (result.symm.trans (forced (.trans step step.symm)))
    have right := laws.levels ctx (.trans step.symm step) sort
    exact VLevel.equiv_def.mpr fun ls =>
      (VLevel.equiv_def.mp left ls).trans (VLevel.equiv_def.mp right ls)

/-- An assignment distinguishing the two universes rules out every
typing of the value at the requested sort. -/
theorem Principal.wrong_universe (actual : Principal t U s Γ v A)
    (forced : Principal t U s Γ A B) (result : Path t U s Γ B (.sort m))
    (level : l.WF U) (apart : ¬ m ≈ VLevel.succ l) :
    ¬ Revision.Derives t U s Γ v v (.sort l) :=
  fun typed => apart (forced.universe ok laws ctx result level (actual typed))

/-- The body has been instantiated with the actual argument. A
failed shortcut or a level outside the scope is not a separator. -/
theorem Principal.wrong_application (actual : Principal t U s Γ v (.app f x))
    (product : Principal t U s Γ f (.forallE X Y))
    (result : Path t U s Γ (Y.inst x) (.sort m)) (level : l.WF U)
    {depth : Nat} (apart : LevelJoins.compare depth m (.succ l) = false) :
    ¬ Revision.Derives t U s Γ v v (.sort l) := by
  apply actual.wrong_universe ok laws ctx (product.apply ok ctx (laws.split ctx) x) result level
  intro same
  have yes := (LevelJoins.compare_iff depth _ _).mpr same
  rw [apart] at yes
  contradiction

end

namespace ResultUniverse

/-- F : ∀ p : Prop, (λ _ : Prop, Type) p, a : Prop, x : F a. -/
def one := VLevel.succ .zero
def body := Expr.app (.lam (.sort .zero) (.sort one)) (.bvar 0)
def family := Expr.forallE (.sort .zero) body
def base : List LocalDecl := [.cdecl (.sort .zero), .cdecl family]
def locals : List LocalDecl := .cdecl (.app (.bvar 1) (.bvar 0)) :: base

open EliminationInversion (empty_regular emptyInversion empty_product_domain)

theorem context (P : Name → Prop) : Entered .introduced 0 P .empty .safe locals := by
  have fn : Revision.Derives .empty 0 .safe [] family family (.sort (.succ one)) := by
    apply Revision.Core.typed (fuel := 32) (eqL := []) (fun _ no => nomatch no)
    decide +kernel
  have domain : Revision.Derives .empty 0 .safe [.cdecl family] (.sort .zero) (.sort .zero) (.sort one) :=
    .sortDF trivial trivial (VLevel.equiv_def.mpr fun _ => rfl)
  have image : Revision.Derives .empty 0 .safe base (.app (.bvar 1) (.bvar 0))
      (.app (.bvar 1) (.bvar 0)) (.sort one) := by
    apply Revision.Core.typed (fuel := 32) (eqL := []) (fun _ no => nomatch no)
    decide +kernel
  exact .formed (.formed (.formed .initial fn) domain) image

theorem actual_type :
    Revision.Derives .empty 0 .safe locals (.bvar 0) (.bvar 0) (.app (.bvar 2) (.bvar 1)) :=
  .bvar .zeroC

theorem wrong_result : ¬ Revision.Derives .empty 0 .safe locals (.bvar 0) (.bvar 0) (.sort one) := by
  let P : Name → Prop := fun _ => False
  have ok := empty_regular.generation
  have here := context P
  have laws := ShapeLaws.inactive empty_regular (emptyInversion 0 P)
    (fun ⦃_ _ _ _ _⦄ seen path => empty_product_domain seen path)
  have value : Principal .empty 0 .safe locals (.bvar 0) (.app (.bvar 2) (.bvar 1)) :=
    Principal.variableAt ok here .zeroC
  have fn : Principal .empty 0 .safe locals (.bvar 2) family :=
    Principal.variableAt ok here (.succ (.succ .zeroC))
  have exposes : Path .empty 0 .safe locals (body.inst (.bvar 1)) (.sort one) := by
    apply Path.one (l := .succ one)
    exact .beta (B := .sort (.succ one))
      (.sortDF (l := one) trivial trivial (VLevel.equiv_def.mpr fun _ => rfl))
      (.bvar (.succ .zeroC))
  exact value.wrong_application ok laws here fn exposes trivial (depth := 0) (by decide)

end ResultUniverse
end TypeGeneration
end Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource
