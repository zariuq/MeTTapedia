module

public import Mettapedia.Machines.TIsa.StoreInstructions.NativeNestedPlan
public import Mettapedia.Machines.TIsa.StoreInstructions.NativePortLoop

/-!
# Placement of the nested search image

An accepted port falls through to its one child image.
The child's exit skips the refusal instruction and
rejoins the parent's retry. No code is copied or patched
when the same child image is entered with another prefix.
-/


@[expose] public section

set_option autoImplicit false
set_option maxHeartbeats 2200000

namespace Mettapedia.Machines.TIsa.StoreInstructions.NativeNestedPlan

open Mettapedia.Logic.LP
open _root_.X86Registers
open X86PlacedScalar (Code Jump jumpDelta)
open NativeRoleGate (Ports WordAt)
open PackedEquations (Arena)

universe u p
variable {σ : LPSignature.{u,u,p,u}} {slot : Word} {cap postCap dirCap : ℕ}
variable {shared : Shared σ cap postCap dirCap} {size : ℕ} {root : WordAt slot} {uses : Ports slot}

inductive PlacedTo (link : ℕ → ℕ) (image : NativeImage.View) (invalid : ℕ) :
    {size : ℕ} → {root : WordAt slot} → {uses : Ports slot} →
    Plan shared size root uses → ℕ → ℕ → Prop
  | leaf {size root uses start done} (jump : Jump image start (link done)) :
      PlacedTo link image invalid (Plan.leaf (shared := shared) size root uses) start done
  | next {size root uses start done} {depth : Depth shared size root uses}
      {child : Plan shared (size + 1) depth.target (uses.add depth.mark depth.role)}
      (openFits : start + 89 ≤ image.size)
      (opening : Code image start (NativePortEnter.emit depth.referencePort depth.pair))
      (loop : NativePortLoop.Circuit depth.referencePort image (start + 89) done invalid
        ((start + 89 + depth.width) + child.width))
      (descend : PlacedTo link image invalid child (start + 89 + depth.width)
        (((start + 89 + depth.width) + child.width) + 6)) :
      PlacedTo link image invalid (Plan.next depth child) start done

abbrev Placed (image : NativeImage.View) (invalid : ℕ) (plan : Plan shared size root uses) (start done : ℕ) :=
  PlacedTo id image invalid plan start done

theorem placedTo_of_emitted (plan : Plan shared size root uses) (link : ℕ → ℕ) (image : NativeImage.View)
    (linkFits : ∀ next, next ≤ image.size → link next ≤ image.size) (start done invalid : ℕ)
    (extent : start + plan.width ≤ image.size) (target : done ≤ image.size) (bad : invalid ≤ image.size)
    (short : image.size < 2 ^ 31) (installed : Code image start (plan.emitTo link start done invalid)) :
    PlacedTo link image invalid plan start done := by
  induction plan generalizing start done with
  | leaf =>
    have fits : start + 5 ≤ image.size := extent
    have nextFits := linkFits done target
    refine .leaf ⟨fits, nextFits, ?_, installed⟩
    unfold jumpDelta
    rw [BitVec.toInt_ofInt_eq_self (by decide) (by omega) (by omega)]
    omega
  | next depth child ih =>
    let loop := start + 89
    let descend := loop + depth.width
    let refused := descend + child.width
    change Code image start (NativePortEnter.emit depth.referencePort depth.pair ++
      (depth.referencePort.body.emit loop done invalid refused ++
        (child.emitTo link descend (refused + 6) invalid ++
          (NativeSymbolicEmission.refuse NativePremiseProgram.flag ++
            NativePostingResume.emit depth.header (refused + 6) loop)))) at installed
    have whole : refused + 6 + 21 ≤ image.size := by
      unfold refused descend loop
      simp only [Plan.width] at extent
      omega
    obtain ⟨opening, rest⟩ := NativeWords.code_append installed
    rw [NativePortEnter.emit_size] at rest
    obtain ⟨trial, rest⟩ := NativeWords.code_append rest
    rw [depth.step_size] at rest
    obtain ⟨inner, rest⟩ := NativeWords.code_append rest
    rw [child.emitTo_size] at rest
    obtain ⟨deny, retry⟩ := NativeWords.code_append rest
    change Code image (refused + 6) _ at retry
    have loopFits : loop ≤ image.size := by dsimp [refused, descend] at whole; omega
    have childFits : descend + child.width ≤ image.size := by dsimp [refused] at whole; omega
    refine .next loopFits opening ⟨?_, target, bad, by omega, short, trial, deny, ?_⟩
      (ih descend (refused + 6) childFits (by omega) inner)
    · rw [depth.step_size]
      dsimp [descend] at childFits
      exact Nat.le_trans (Nat.le_add_right _ _) childFits
    · exact NativePostingResume.placed_of_emitted depth.header image (refused + 6) loop whole loopFits short retry

theorem placed_of_emitted (plan : Plan shared size root uses) (image : NativeImage.View) (start done invalid : ℕ)
    (extent : start + plan.width ≤ image.size) (target : done ≤ image.size) (bad : invalid ≤ image.size)
    (short : image.size < 2 ^ 31) (installed : Code image start (plan.emit start done invalid)) :
    Placed image invalid plan start done :=
  placedTo_of_emitted plan id image (fun _ h => h) start done invalid extent target bad short installed

theorem Depth.rebase_circuit (depth : Depth shared size root uses) (arena : Arena) (same : arena.size = size)
    {image : NativeImage.View} {start done invalid refused : ℕ}
    (code : NativePortLoop.Circuit depth.referencePort image start done invalid refused) :
    NativePortLoop.Circuit (depth.port arena same) image start done invalid refused := by
  have moved := depth.rebase_image arena same start done invalid refused
  exact ⟨moved ▸ code.extent, code.doneFits, code.invalidFits, code.refusalFits, code.short,
    moved ▸ code.loop, code.refuse, code.resume⟩

end Mettapedia.Machines.TIsa.StoreInstructions.NativeNestedPlan
