module

public import Mettapedia.GSLT.Compilation.Correctness.DerivedFrameFaithful
public import Mettapedia.GSLT.Compilation.Correctness.DerivedIndependentExposure

/-!
# Live scripts for receipt-driven copying

Direct replay selects an allocation and an order at every source
occurrence. Its image agrees with complete enumeration. The resulting
history relation can serve each permitted response while staying
prepared for future input.
-/

@[expose] public section
set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.AuthoredStages.Derived.Frames

open Mettapedia.OSLF.MeTTaIL Syntax ReferenceStep
open Structural (Event)
open Live (word)
open Mettapedia.GSLT.Control

variable {A B C : Stage} {f : State A → State B} {g : State B → State C}

namespace Origin

open Prefixes Independent
open Online (Output)
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.Interface (Frames)
universe u

variable (input : Stage.Guide A) (target : Stage.Guide B) (proofs : Evidence B)
    (m : Menu f)

def program : Program ⟨A⟩ ⟨B⟩ := ⟨Request,f,execute input target proofs m⟩

theorem same_policy : (program input target proofs m).view =
    lift (Menu.permits (lifted input target proofs m)) := by
  have eq : Independent.Reader.permits (execute input target proofs m) =
      Menu.permits (lifted input target proofs m) := by
    funext row
    apply propext
    obtain ⟨e,b⟩ := row
    rw [local_iff]
    exact exists_congr fun k => (issues ..).symm
  exact congrArg lift eq

/-- Conversion and placement at a supplied order do not need any
enumeration of other orders, even for long sequences of firings. -/
theorem supply (p : History A) (q : History B) :
    (∃ ks, (program input target proofs m).run p ks = some q) ↔
      ∃ addresses, (addresses,q) ∈ Menu.issue (lifted input target proofs m) p := by
  refine ((program input target proofs m).correct p q).symm.trans ?_
  rw [same_policy,Menu.exact]
  rfl

theorem executions {Obj : Type u} {Tm : Obj → Type} {Hom : Obj → Obj → Type} {G : Type}
    (X : Frames Tm Hom) (a : Obj) (prior : G) (p : History A) (q : History B) :
    Online.carries X a prior (program input target proofs m).view
        (Live.encode X a prior ⟨A⟩ p) (Live.encode X a prior ⟨B⟩ q) ↔
      ∃ ks, (program input target proofs m).run p ks = some q := by
  refine (Online.decoded ..).trans ?_
  have ready := (program input target proofs m).all_choices
  unfold Online.Sustainable at ready
  rw [ready,Program.correct]

theorem service :
    Online.Service (program input target proofs m).view ↔
      ∀ e : Firing A, ∃ k q, Correct input target proofs m e k q := by
  rw [Program.service]
  simp only [program,Option.isSome_iff_exists,execute_iff]

end Origin

end Mettapedia.GSLT.Compilation.Correctness.AuthoredStages.Derived.Frames
