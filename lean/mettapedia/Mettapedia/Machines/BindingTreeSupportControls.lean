module

public import Mettapedia.Machines.BindingTreeSupport
public import Mettapedia.Machines.DelayedBindingTreeControls

/-!
# Collection between steps of a Transform application

The step proof preserves all pending argument closures. Inert data
constructors may bind several slots. A retained free variable inside
one of those fields supplies the separating example.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Machines.Delayed.Support

variable {α : Type} [SizeOf α] {L : Language α} {S : Support L}
    {a b : State α}

theorem Paired.run (same : S.Paired a b) (fuel : Nat) :
    Option.Rel S.Paired (Delayed.run L.view fuel a) (Delayed.run L.view fuel b) := by
  induction fuel generalizing a b with
  | zero => exact .none
  | succ n ih =>
    rw [Delayed.run,Delayed.run]
    have h := same.step
    cases ea : Delayed.step L.view a <;> cases eb : Delayed.step L.view b <;>
      rw [ea,eb] at h
    · exact .some same
    · contradiction
    · contradiction
    · cases h with
      | some matched => exact ih matched

theorem collected_run (S : Support L) (blank : α) (a : State α) (fuel : Nat) :
    (Delayed.run L.view fuel (S.collect blank a)).map L.readback =
      (Delayed.run L.view fuel a).map L.readback :=
  (same_result ((S.collected blank a).run fuel)).symm

end Mettapedia.Machines.Delayed.Support

namespace Mettapedia.Machines.Delayed.BindingTrees.Controls

open Mettapedia.GSLT.LanguageDef.SignatureIndexedABT
open ScopedApplication
open Mettapedia.Machines.SupportWord

def twoBinders : T :=
  .node .pair (.cons 2 (.idx 3) (.cons 1 (.idx 0) .nil))

def sample : State T := ⟨.save twoBinders [pack loop,pack (.idx 0)],[]⟩

theorem slots_needed : uses 0 twoBinders = false ∧ uses 1 twoBinders = true :=
  ⟨rfl,rfl⟩

theorem cleared :
    sig.support.collect value sample =
      ⟨.save twoBinders [pack value,pack (.idx 0)],[]⟩ := by
  simp [Support.collect,sample,Support.compact,Signature.support,pack,slots_needed.1,slots_needed.2]

theorem retained_read :
    sig.language.readback (sig.support.collect value sample) =
      .node .pair (.cons 2 (.idx 2) (.cons 1 (.idx 0) .nil)) := by
  rw [← (sig.support.collected _ _).readback]
  rfl

theorem capture_risk :
    sig.language.readback (load twoBinders) ≠ sig.language.readback sample := by
  rw [Language.read_load,(sig.support.collected value sample).readback,retained_read]
  nofun

theorem collision :
    let lane : Lane Nat := fun _ => 0
    separated (word lane 0 twoBinders) (bit (lane 0)) = false ∧
    uses 0 twoBinders = false :=
  ⟨by decide +kernel,rfl⟩

theorem divergent_slot :
    let suspended := residual (.idx 1) [value,loop]
    (run sig.language.view 2 (sig.support.collect value suspended)).map sig.language.readback =
      some value := by
  dsimp only
  rw [Support.collected_run]
  rfl

end Mettapedia.Machines.Delayed.BindingTrees.Controls
