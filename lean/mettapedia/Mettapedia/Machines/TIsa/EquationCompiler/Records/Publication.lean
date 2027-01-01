module

public import Mettapedia.Machines.TIsa.EquationCompiler.Records.Reservation

/-!
# Publishing and abandoning a turn

At an answer the new extent is committed. A handoff or a capacity
failure restores the boundary of the old records. Physical writes
above that boundary may remain. No read through an old root can
observe them, and no new name escapes the abandoned scope.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Machines.TIsa.EquationCompiler.Records

variable {h g : Heap} {out : Output}

/-- Retain the physical contents and restore the old visible extent. -/
def reset (h g : Heap) : Heap := ⟨g.cells,h.starts,h.used,h.fits⟩

theorem Extends.reset_earlier (kept : Extends h g) : Extends h (reset h g) :=
  ⟨le_rfl,Finset.Subset.refl _,kept.same⟩

theorem Extends.reset_later (kept : Extends h g) : Extends (reset h g) h :=
  ⟨le_rfl,Finset.Subset.refl _,fun i hi => (kept.same i hi).symm⟩

theorem Extends.reset_exact (kept : Extends h g) (w : Word) (x : Payload) :
    Holds (reset h g) w x ↔ Holds h w x :=
  ⟨fun ok => ok.later kept.reset_later,fun ok => ok.later kept.reset_earlier⟩

theorem Layout.reset (old : Layout h) (kept : Extends h g) :
    Layout (reset h g) where
  written := by
    intro p mem
    obtain ⟨width,row⟩ := old.written p mem
    exact ⟨width,row.later kept.reset_earlier⟩
  host := old.host
  apart := fun left right lt =>
    old.apart (left.later kept.reset_later) (right.later kept.reset_later) lt

def commit (h : Heap) (out : Output) : Heap :=
  match out.status with
  | .answer _ => out.privateHeap
  | .back | .full => reset h out.privateHeap

theorem discarded (kept : Extends h out.privateHeap)
    (stop : out.status = .back ∨ out.status = .full) :
    (commit h out).used = h.used ∧ (commit h out).starts = h.starts ∧
    ∀ w x, Holds (commit h out) w x ↔ Holds h w x := by
  rcases stop with same|same <;> rw [commit,same] <;> exact ⟨rfl,rfl,kept.reset_exact⟩

theorem surviving (kept : Extends h out.privateHeap) (old : Layout h) :
    Layout out.privateHeap → Layout (commit h out) ∧ Extends h (commit h out) := by
  intro valid
  rw [commit]
  cases out.status with
  | answer => exact ⟨valid,kept⟩
  | back | full => exact ⟨old.reset kept,kept.reset_earlier⟩

variable {X : Type} {regs : X → Word} {env : X → Payload} {limit : Nat}

theorem Build.original (b : Build X) (valid : Bindings h env regs)
    (well : Layout h) (extent : h.used ≤ limit) (fits : limit < 2^61) :
    let out := b.reserve limit fits regs h
    Layout (commit h out) ∧ Bindings (commit h out) env regs ∧
    ((out.status = .back ∨ out.status = .full) →
      (commit h out).used = h.used ∧ (commit h out).starts = h.starts ∧
      ∀ w x, Holds (commit h out) w x ↔ Holds h w x) := by
  rw [reserve_eq]
  have ok := b.executes valid well extent fits
  have done := surviving ok.later well ok.well
  exact ⟨done.1,valid.later done.2,discarded ok.later⟩

theorem Build.handoff_iff (b : Build X) (valid : Bindings h env regs)
    (well : Layout h) (extent : h.used ≤ limit) (fits : limit < 2^61) :
    (b.reserve limit fits regs h).status = .back ↔
      (b.read env).result = none ∧ h.used + (b.read env).words ≤ limit := by
  rw [reserve_eq]
  have ok := b.executes valid well extent fits
  constructor
  · intro back
    have room := (b.fits_iff valid well extent fits).mp (by rw [back];simp)
    have exactStatus := (ok.exactResult room).2
    rw [back] at exactStatus
    generalize (b.read env).result = v at exactStatus ⊢
    cases exactStatus
    exact ⟨rfl,room⟩
  · rintro ⟨noneHere,room⟩
    have exactStatus := (ok.exactResult room).2
    rw [noneHere] at exactStatus
    generalize (b.run limit regs h).status = v at exactStatus ⊢
    cases exactStatus
    rfl

end Mettapedia.Machines.TIsa.EquationCompiler.Records
