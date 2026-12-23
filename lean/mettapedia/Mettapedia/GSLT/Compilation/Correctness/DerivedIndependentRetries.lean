module

public import Mettapedia.GSLT.Compilation.Correctness.DerivedIndependentReceipts
public import Mettapedia.GSLT.Compilation.Correctness.DerivedPrefixTrials
public import Mettapedia.GSLT.Compilation.Correctness.DerivedPrefixMaximum

/-!
# Selecting independently or coordinating a whole word

For every input length a controller can keep one choice for the whole
word. This is a different policy from choosing at each occurrence.
A supplied address used for strict replay and a preference for a new
search also have visibly different meanings.
-/

@[expose] public section
set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.AuthoredStages.Derived.Prefixes.Independent

open Mettapedia.OSLF.MeTTaIL Syntax ReferenceStep
open Structural (Event)
open Live (word)
open Online (Output RelationAt)

variable {A B C : Stage} {f : State A → State B} {g : State B → State C}

namespace RetryTrial

open _root_.CategoryTheory
open Trials (h L)

abbrev operator : State L → State L := id
abbrev unit : Language := ⟨L⟩
abbrev twice : Action L L operator := Retry.twice L
def alternatives : Menu (A := L) (B := L) operator := fun e =>
  [Action.identity L e ⟨rfl⟩,twice e ⟨rfl⟩]

def coordinated : unit ⟶ unit :=
  Derived.choices operator {a | @a = @Action.identity L ∨ @a = @Retry.twice L}

theorem serves : Online.Service coordinated := by
  apply Online.service_of_actions
  · exact ⟨Action.identity L,Or.inl rfl⟩
  rintro a (rfl|rfl)
  · intro _ _ e h;rfl
  · intro x y e h;dsimp only [Retry.twice];split <;>rfl

theorem doubles :
    imageOf (Retry.twice L) (h 0) = some (h 1) := by
  have yes : ((imageOf (Retry.twice L) (h 0)).map (same (h 1))) = some true := by
    decide +kernel
  obtain ⟨out,hit,eq⟩ := Option.map_eq_some_iff.mp yes
  rwa [(same_iff ..).mp eq]

theorem not_coordinated : ¬coordinated.carries (h 1) (h 2) := by
  rintro ⟨u,_,yes⟩
  exact Retry.impossible Retry.pulse (x := Retry.retry) ⟨rfl⟩ 0 u yes

theorem not_independent : ¬Factors coordinated := by
  intro parts
  have one : coordinated.carries (h 0) (h 0) :=
    ⟨Action.identity L,Or.inl rfl,image_id _⟩
  have two : coordinated.carries (h 0) (h 1) :=
    ⟨Retry.twice L,Or.inr rfl,doubles⟩
  exact not_coordinated ((parts (h 1) (h 0) (h 0) rfl (h 2)).mpr
    ⟨_,_,one,two,rfl⟩)

theorem number (n : ℕ) :
    (Menu.issue alternatives (h n)).length = 2^(n+1) := by
  rw [Menu.size]
  change ((authentic (Retry.ticks Retry.pulse (x := Retry.retry) ⟨rfl⟩ (n+1))).map _).prod = _
  erw [Count.repeats,List.map_replicate,List.prod_replicate]
  have two : (Menu.indices alternatives Retry.pulse).length = 2 := by decide +kernel
  rw [two]

theorem mixed :
    Menu.verify alternatives (h 1) [0,1] (h 2) = true ∧
    Menu.verify alternatives (h 1) [1,0] (h 2) = true ∧
    Menu.verify alternatives (h 1) [1,1] (h 2) = false ∧
    Menu.verify alternatives (h 1) [0,0] (h 2) = false := by
  decide +kernel

theorem carried :
    (lift (Menu.permits alternatives)).carries (h 1) (h 2) ∧
    ¬coordinated.carries (h 1) (h 2) :=
  ⟨(Menu.exact ..).mp ⟨_,(Menu.verify_iff ..).mp mixed.1⟩,not_coordinated⟩

theorem illegal_preference :
    Menu.play alternatives (h 0) [2] = none ∧
      (Menu.controller alternatives [2]).image (h 0) = some (h 0) := by
  have fallback : ((Menu.controller alternatives [2]).image (h 0)).map (same (h 0)) = some true := by
    decide +kernel
  obtain ⟨q,hit,eq⟩ := Option.map_eq_some_iff.mp fallback
  exact ⟨rfl,hit.trans (congrArg some ((same_iff ..).mp eq).symm)⟩

end RetryTrial

end Mettapedia.GSLT.Compilation.Correctness.AuthoredStages.Derived.Prefixes.Independent
