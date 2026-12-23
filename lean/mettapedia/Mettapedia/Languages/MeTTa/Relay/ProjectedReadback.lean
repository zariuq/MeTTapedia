module

public import Mettapedia.Machines.ProjectedReadback
public import Mettapedia.Languages.MeTTa.Relay.CheckedApplication
public import Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.WrittenSupport
meta import Mettapedia.Languages.MeTTa.Relay.CheckedApplication
meta import Mettapedia.Machines.ProjectedReadback
meta import Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.WrittenSupport

/-! Indexed readback in the annotated dependent application checker.
A stored image can supply an instantiated codomain. Its producer never
supplies the type checks for the current operator and argument. -/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.MeTTa.Relay.ProjectedReadback
open Mettapedia.Machines.Projected
open Mettapedia.Languages.MeTTa.Relay
open Mettapedia.TypeTheory.UniverseLevel
open Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation
open NativeSyntax TypedEquality TypedEquality.Normalization
open ExecutableTowerNumbersWeakHead

variable {H : Type} {n m : Nat}

def demand (B : ATm H n) : Observation (ATm H m) (ATm H m) n where
  use i := decide (0 < B.visits true i)
  read ρ := ATm.subst ρ B
  agrees ρ σ h := (B.agree ρ σ).mpr (fun i used => h i (by simp [used]))

theorem exact (B : ATm H n) (ρ σ : ATm.ASub H n m) :
    pack (demand (m := m) B).use ρ = pack (demand (m := m) B).use σ ↔
      ATm.subst ρ B = ATm.subst σ B := by
  rw [pack_eq, ATm.agree]
  simp [demand]

theorem encInj : Function.Injective (encode (Head := H) (n := n)) := by
  intro a b h
  have eq := congrArg (decode n) h
  simpa only [decode_encode, Option.some.injEq] using eq

local instance : DecidableEq (ATm Tower.Head 0) := encInj.decidableEq

abbrev Cell := ATm Tower.Head 0
abbrev Bank := ATm Tower.Head 1 → Option (Row Cell Cell)
abbrev Tree := Raw Tower.Head

def Valid (db : Bank) := ∀ B, (demand B).Origin (db B)

def applyChecked (db : Bank) (level : LevelExpr Nat) (budget : Nat)
    (op argument domain codomain : Tree) : Option (Tree × Tree) := do
  let f ← decode 0 op
  let a ← decode 0 argument
  let A ← decode 0 domain
  let B ← decode 1 codomain
  guard (acceptsSource level budget .nil f (.pi A B))
  guard (acceptsSource level budget .nil a A)
  let result := (demand B).readWith (db B) (ATm.subst0 a)
  return (encode (.app f a), encode result)

theorem agrees {db : Bank} (ok : Valid db) (level : LevelExpr Nat) (budget : Nat)
    (op argument domain codomain : Tree) :
    applyChecked db level budget op argument domain codomain =
      CheckedApplication.build level budget op argument domain codomain := by
  cases h₁ : decode 0 op with
  | none => simp [applyChecked, CheckedApplication.build, h₁]
  | some f =>
    cases h₂ : decode 0 argument with
    | none => simp [applyChecked, CheckedApplication.build, h₁, h₂]
    | some a =>
      cases h₃ : decode 0 domain with
      | none => simp [applyChecked, CheckedApplication.build, h₁, h₂, h₃]
      | some A =>
        cases h₄ : decode 1 codomain with
        | none => simp [applyChecked, CheckedApplication.build, h₁, h₂, h₃, h₄]
        | some B =>
          have output : CodeApplication.assemble op argument codomain =
              some (encode (.app f a), encode (ATm.inst0 a B)) :=
            CodeApplication.assembles_iff.mpr ⟨f, a, B, (encode_decode h₁).symm,
              (encode_decode h₂).symm, (encode_decode h₄).symm, rfl, rfl⟩
          simp only [applyChecked, CheckedApplication.build, h₁, h₂, h₃, h₄,
            Option.bind_some, Option.bind_eq_bind, output]
          have imageEq : (demand B).readWith (db B) (ATm.subst0 a) = ATm.inst0 a B :=
            (demand B).readWith_eq (ok B) _
          simp only [imageEq]
          rfl

theorem sound {db : Bank} {level : LevelExpr Nat} {budget : Nat}
    {op argument domain codomain source result : Tree}
    (ok : Valid db)
    (made : applyChecked db level budget op argument domain codomain = some (source,result)) :
    CheckedApplication.Valid level source result := by
  rw [agrees ok] at made
  exact CheckedApplication.build_sound made

/-- Precompute one complete application environment for a given body. -/
def single (B : ATm Tower.Head 1) (a : Cell) : Bank :=
  fun T => if encode B = encode T then some ((demand B).save (ATm.subst0 a)) else none

theorem single_valid (B : ATm Tower.Head 1) (a : Cell) : Valid (single B a) := by
  intro T
  unfold single
  split
  · rename_i h
    obtain rfl := encInj h
    exact .written _
  · exact .empty

theorem changedDomain (a b : Cell) (different : a ≠ b) :
    let B : ATm Tower.Head 1 := .lamTyped (.var 0) (.var 0)
    let σ := ATm.subst0 a
    let τ := ATm.subst0 b
    (ATm.subst σ B).erase = (ATm.subst τ B).erase ∧
      pack (demand (m := 0) B).use σ ≠ pack (demand (m := 0) B).use τ := by
  dsimp only
  constructor
  · rw [ATm.agree_erased]
    intro i hi
    have e : i = 0 := Fin.ext (by simp)
    subst i
    simp [ATm.visits] at hi
  · intro h
    have eq := (exact _ _ _).mp h
    exact different ((ATm.agree _ _ _).mp eq 0 (by decide))

namespace Controls
open CheckedApplication.Examples TowerNumbersModel

def B : ATm Tower.Head 1 := .id (.const num) (.var 0) (.var 0)
def memo := single B (.const zero)
def run := applyChecked memo (.const 0)

#guard (run 48 binder origin number dependence).isSome
#guard (run 48 binder exampleInput number dependence).isSome
#guard (run 0 binder origin number dependence).isNone
#guard (run 48 binder (.var 0) number dependence).isNone
#guard (run 48 binder origin number (.id number (.var 0) origin)).isNone

end Controls

end Mettapedia.Languages.MeTTa.Relay.ProjectedReadback
