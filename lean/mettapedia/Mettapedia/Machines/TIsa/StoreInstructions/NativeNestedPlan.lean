module

public import Mettapedia.Machines.TIsa.StoreInstructions.NativePortEnter
public import Mettapedia.Machines.TIsa.StoreInstructions.NativePortRebase
public import Mettapedia.Machines.TIsa.StoreInstructions.NativePostingEnumeration

/-!
# Lay out one search body per premise depth

Siblings reuse a single child image. The child is
entered after acceptance, and returns to the parent's
register-only retry entry. At the next depth its posting
cursor is reopened for that sibling.
-/


@[expose] public section

set_option autoImplicit false
set_option maxHeartbeats 2000000

namespace Mettapedia.Machines.TIsa.StoreInstructions.NativeNestedPlan

open Mettapedia.Logic.LP
open _root_.X86Registers
open X86PlacedScalar (jumpDelta)
open NativeArenaGeometry (Region)
open NativeOccurrenceFrame (Placement)
open NativeRoleGate (Ports WordAt)
open NativePostingCursor (Header)
open NativePostingWindow (Window)
open NativePortScope (Port)
open NativeCursorMatch (Body)
open PackedOccurrences (Codes)
open PackedEquations (Arena Node)
open NativeEquationAppend (Bank)
open FiringPremiseTape (Entry)
open SymbolicExecution (propose)
open Derivation (Role Store)

universe u p
variable {σ : LPSignature.{u,u,p,u}} {slot : Word} {cap postCap dirCap : ℕ}

structure Shared (σ : LPSignature) (cap postCap dirCap : ℕ) where
  codes : Codes (Term σ)
  store : Store (Term σ)
  packed : PackedOccurrences.Layout
  formed : PackedOccurrences.pack codes store = some packed
  placement : Placement packed
  index : PackedIndex.Layout
  postings : Region postCap
  directory : Region dirCap
  dirFits : 2 * index.directory.size ≤ dirCap
  bank : Bank cap

variable {shared : Shared σ cap postCap dirCap} {size : ℕ} {root : WordAt slot} {uses : Ports slot}

structure Depth (shared : Shared σ cap postCap dirCap) (size : ℕ) (root : WordAt slot) (uses : Ports slot) where
  queryKey : ℕ
  window : Window shared.index queryKey
  header : Header
  candidates : List (ℕ × Term σ)
  decoded : NativePostingEnumeration.decode shared.codes shared.packed window.entries.toList = some candidates
  pattern : Term σ
  patternWord : Word
  denotes : shared.codes.decode patternWord = some pattern
  reference : Fin shared.packed.occurrences.size
  role : Role
  mark : WordAt slot
  target : WordAt slot
  anchor : Arena
  anchorSize : anchor.size = size
  room : size < cap

def Depth.port (depth : Depth shared size root uses) (arena : Arena) (same : arena.size = size) :
    Port shared.packed shared.index depth.queryKey postCap slot cap arena :=
  ⟨depth.window, shared.postings, depth.header,
    ⟨shared.placement, depth.reference, uses, depth.mark, root, depth.target, depth.patternWord,
      shared.bank, same.symm ▸ depth.room, ⟨0, 0, 0⟩, depth.role⟩⟩

def Depth.referencePort (depth : Depth shared size root uses) := depth.port depth.anchor depth.anchorSize

theorem Depth.key_fits (depth : Depth shared size root uses) : 2 * depth.queryKey + 2 ≤ dirCap := by
  have live := (Array.getElem?_eq_some_iff.mp depth.window.located).1
  have capacity := shared.dirFits
  omega

def Depth.pair (depth : Depth shared size root uses) := NativePostingOpen.pairAt shared.directory depth.queryKey depth.key_fits

theorem Depth.rebase_image (depth : Depth shared size root uses) (arena : Arena) (same : arena.size = size)
    (start done invalid refused : ℕ) :
    depth.referencePort.body.emit start done invalid refused = (depth.port arena same).body.emit start done invalid refused :=
  NativePortRebase.Port.same_image depth.referencePort _ (depth.anchorSize.trans same.symm) start done invalid refused

theorem Depth.rebase_writes (depth : Depth shared size root uses) (arena : Arena) (same : arena.size = size) (parent : Word) :
    depth.referencePort.trialBytes 0 = (depth.port arena same).trialBytes parent :=
  NativePortRebase.Port.same_writes depth.referencePort _ (depth.anchorSize.trans same.symm) parent

private theorem width_of_body {packed : PackedOccurrences.Layout} {slot : Word} {cap : ℕ} {arena : Arena}
    (body : Body packed slot cap arena) (start done invalid refused : ℕ) :
    (body.emit start done invalid refused).length =
      104 + 30 + 7 + 16 * (body.uses.forRole body.role).length + 7 +
        (body.chosen body.reference).operands.width + (body.chosen body.reference).destination.width + 6 := by
  have exactWidth := body.endAt start done invalid refused
  unfold Body.native at exactWidth
  rw [NativePostingMatch.emit_end] at exactWidth
  simp only [NativeSymbolicPremise.Layout.finish, NativeSymbolicEmission.rememberAt] at exactWidth
  have usesEq : ((NativePostingMatch.chosen body.placement body.reference body.uses body.mark body.previous body.target
    body.pattern body.bank body.room).uses.forRole body.role).length = (body.uses.forRole body.role).length := rfl
  rw [usesEq] at exactWidth
  have lengths : start + (body.emit start done invalid refused).length =
      start + 104 + 30 + 7 + 16 * (body.uses.forRole body.role).length + 7 +
        (body.chosen body.reference).operands.width + (body.chosen body.reference).destination.width + 6 := exactWidth
  omega

def Depth.width (depth : Depth shared size root uses) : ℕ := (depth.referencePort.body.emit 0 0 0 0).length

theorem Depth.step_size (depth : Depth shared size root uses) (start done invalid refused : ℕ) :
    (depth.referencePort.body.emit start done invalid refused).length = depth.width := by
  rw [Depth.width, width_of_body, width_of_body]

inductive Plan (shared : Shared σ cap postCap dirCap) : ℕ → WordAt slot → Ports slot → Type _
  | leaf (size : ℕ) (root : WordAt slot) (uses : Ports slot) : Plan shared size root uses
  | next {size : ℕ} {root : WordAt slot} {uses : Ports slot}
      (depth : Depth shared size root uses) :
      Plan shared (size + 1) depth.target (uses.add depth.mark depth.role) → Plan shared size root uses

def Plan.width : {size : ℕ} → {root : WordAt slot} → {uses : Ports slot} → Plan shared size root uses → ℕ
  | _, _, _, .leaf _ _ _ => 5
  | _, _, _, .next depth child => 89 + depth.width + child.width + 6 + 21

def Plan.leafReturn : {size : ℕ} → {root : WordAt slot} → {uses : Ports slot} →
    Plan shared size root uses → ℕ → ℕ → ℕ
  | _, _, _, .leaf .., _, done => done
  | _, _, _, .next depth child, start, _ =>
    let descend := start + 89 + depth.width
    child.leafReturn descend (descend + child.width + 6)

def Plan.emitTo (link : ℕ → ℕ) : {size : ℕ} → {root : WordAt slot} → {uses : Ports slot} → Plan shared size root uses →
    ℕ → ℕ → ℕ → List ℕ
  | _, _, _, .leaf .., start, done, _ => X86UnconditionalJump.Block.code (jumpDelta start (link done))
  | _, _, _, .next depth child, start, done, invalid =>
    let loop := start + 89
    let descend := loop + depth.width
    let refused := descend + child.width
    NativePortEnter.emit depth.referencePort depth.pair ++
      (depth.referencePort.body.emit loop done invalid refused ++
        (child.emitTo link descend (refused + 6) invalid ++
          (NativeSymbolicEmission.refuse NativePremiseProgram.flag ++
            NativePostingResume.emit depth.header (refused + 6) loop)))

theorem Plan.emitTo_size (plan : Plan shared size root uses) (link : ℕ → ℕ) (start done invalid : ℕ) :
    (plan.emitTo link start done invalid).length = plan.width := by
  induction plan generalizing start done with
  | leaf => rfl
  | next depth child ih =>
    simp only [Plan.emitTo, Plan.width, List.length_append, NativePortEnter.emit_size, depth.step_size, ih,
      NativeSymbolicEmission.refuse, X86Immediate32.code_length, NativePostingResume.emit_size, Nat.add_assoc]

abbrev Plan.emit (plan : Plan shared size root uses) := plan.emitTo id

theorem Plan.emit_size (plan : Plan shared size root uses) (start done invalid : ℕ) :
    (plan.emit start done invalid).length = plan.width :=
  plan.emitTo_size id start done invalid

def Plan.writesWith (finish : Finset ℕ) :
    {size : ℕ} → {root : WordAt slot} → {uses : Ports slot} → Plan shared size root uses → Finset ℕ
  | _, _, _, .leaf .. => finish
  | _, _, _, .next depth child =>
    NativePortEnter.bytes depth.referencePort ∪ (depth.referencePort.trialBytes 0 ∪ child.writesWith finish)

abbrev Plan.writes (plan : Plan shared size root uses) := plan.writesWith ∅

def Plan.lastRoot : {size : ℕ} → {root : WordAt slot} → {uses : Ports slot} → Plan shared size root uses → WordAt slot
  | _, _, _, .leaf _ root _ => root
  | _, _, _, .next _ child => child.lastRoot

def Plan.lastUses : {size : ℕ} → {root : WordAt slot} → {uses : Ports slot} → Plan shared size root uses → Ports slot
  | _, _, _, .leaf _ _ uses => uses
  | _, _, _, .next _ child => child.lastUses

def Plan.answers : {size : ℕ} → {root : WordAt slot} → {uses : Ports slot} → Plan shared size root uses → Entry σ → List (Entry σ)
  | _, _, _, .leaf .., entry => [entry]
  | _, _, _, .next depth child, entry =>
    depth.candidates.flatMap fun arg => (propose depth.role depth.pattern entry arg).map child.answers |>.getD []

end Mettapedia.Machines.TIsa.StoreInstructions.NativeNestedPlan
