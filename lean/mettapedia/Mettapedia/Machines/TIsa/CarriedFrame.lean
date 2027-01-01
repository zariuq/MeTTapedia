module

public import Mettapedia.Machines.TIsa.PreparedFrameAccess
public import Mettapedia.Machines.TIsa.WordLiveness

/-!
# Saving carried registers in a word activation

A list of source registers and their assigned frame slots determines both
the stores on suspension and the loads on return. Displacements use the
same metadata size as the general frame reader. The saved frame can be
read after *all* working registers except its base pointer have changed.

Only the assigned bytes may change. In particular metadata, unused slots
and the caller's other frames remain untouched. Repeated reads of one
operand are allowed. Distinct operands must have distinct slots.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Machines.TIsa.CarriedFrame

open SourceSyntax WordExecution WordLiveness PreparedFrameAccess

variable (c : Convention) (slot : Reg → ℕ)

def address (s : State) (offset : ℕ) (r : Reg) : ℕ :=
  frameAddress c s offset (slotByte c (slot r))

def save : List Reg → Stmt
  | [] => .skip
  | r :: rs => .seq
      (.instruction (.store .word64 c.region c.pointer (.ofNat 32 (slotByte c (slot r))) r))
      (save rs)

def reload : List Reg → Stmt
  | [] => .skip
  | r :: rs => .seq (load c r (slotByte c (slot r))) (reload rs)

/-- Each assigned slot must exist. Reloading a carried variable must not
lose the base of another load. -/
structure Fits (width : ℕ) (rs : List Reg) : Prop where
  inside : ∀ r ∈ rs, slot r < width
  free : c.pointer ∉ rs
  separate : ∀ i ∈ rs, ∀ j ∈ rs, slot i = slot j → i = j

variable {c slot} {offset width : ℕ} {rs : List Reg}

theorem Fits.tail {r : Reg} (fits : Fits c slot width (r :: rs)) : Fits c slot width rs where
  inside := fun i m => fits.inside i (List.mem_cons_of_mem _ m)
  free := fun m => fits.free (List.mem_cons_of_mem _ m)
  separate := fun i mi j mj => fits.separate i (List.mem_cons_of_mem _ mi) j (List.mem_cons_of_mem _ mj)

theorem apart {i j : Reg} (different : slot i ≠ slot j) (c : Convention) (s : State)
    (offset : ℕ) :
    address c slot s offset i + 8 ≤ address c slot s offset j ∨
      address c slot s offset j + 8 ≤ address c slot s offset i := by
  unfold address frameAddress slotByte PreparedFrames.registerByte
  omega

/-- The expected values may come from a different register file. -/
def Saved (c : Convention) (slot : Reg → ℕ) (offset : ℕ)
    (rs : List Reg) (regs : Registers) (s : State) : Prop :=
  ∀ r ∈ rs, s.word (address c slot s offset r) = some (regs r)

/-- A sparse frame write protects every byte outside its slots.
There is no assumption of a contiguous allocation for the live set. -/
structure Spill (c : Convention) (slot : Reg → ℕ) (offset : ℕ)
    (rs : List Reg) (before after : State) : Prop where
  registers : after.registers = before.registers
  regions : after.regions = before.regions
  frame : after.frame = before.frame
  budget : after.budget = before.budget
  spent : after.spent = before.spent
  stored : Saved c slot offset rs before.registers after
  protectedBytes : ∀ i, (∀ r ∈ rs, i < address c slot before offset r ∨
    address c slot before offset r + 8 ≤ i) → after.memory i = before.memory i

theorem Spill.untouched {s t : State} (saved : Spill c slot offset rs s t)
    (i : ℕ) (outside : ∀ r ∈ rs, i + 8 ≤ address c slot s offset r ∨
      address c slot s offset r + 8 ≤ i) :
    t.word i = s.word i := by
  apply State.read_congr
  intro j hj
  apply saved.protectedBytes
  intro r m
  have := outside r m
  omega

theorem Spill.layout {s t : State} (saved : Spill c slot offset rs s t)
    (frame : FrameLayout c s offset width) : FrameLayout c t offset width where
  frames := by rw [saved.regions]; exact frame.frames
  pointer := by rw [saved.registers, saved.regions]; exact frame.pointer
  alignedOffset := frame.alignedOffset
  displacementFits := frame.displacementFits

theorem Spill.address_eq {s t : State} (saved : Spill c slot offset rs s t) (r : Reg) :
    address c slot t offset r = address c slot s offset r := by
  rw [address, frameAddress, saved.regions]
  rfl

theorem save_runs {s : State} (frame : FrameLayout c s offset width)
    (fits : Fits c slot width rs) :
    ∃ t, execute s (save c slot rs) = .continuing t ∧ Spill c slot offset rs s t := by
  induction rs generalizing s with
  | nil =>
    exact ⟨s,rfl,⟨rfl,rfl,rfl,rfl,rfl,(fun _ m => by cases m),fun _ _ => rfl⟩⟩
  | cons r rs ih =>
    let loc := address c slot s offset r
    let u := s.store loc (s.registers r)
    have write : instruction s (.store .word64 c.region c.pointer
        (.ofNat 32 (slotByte c (slot r))) r) = .ok u :=
      store_qword s c.region c.pointer r _ loc frame.frames.writable (frame.access _
        (PreparedFrames.registerByte_inside c.metadata ⟨slot r, fits.inside r List.mem_cons_self⟩))
    have moved : FrameLayout c u offset width :=
      ⟨frame.frames,frame.pointer,frame.alignedOffset,frame.displacementFits⟩
    obtain ⟨t,run,rest⟩ := ih moved fits.tail
    refine ⟨t,?_,⟨rest.registers,rest.regions,rest.frame,rest.budget,rest.spent,?_,?_⟩⟩
    · rw [save, execute_seq, execute_instruction, write]
      exact run
    · intro i hi
      by_cases later : i ∈ rs
      · exact rest.stored i later
      · have first : i = r := (List.mem_cons.mp hi).resolve_right later
        subst i
        rw [rest.address_eq]
        have disjoint : ∀ j ∈ rs, loc + 8 ≤ address c slot u offset j ∨
            address c slot u offset j + 8 ≤ loc := by
          intro j mj
          exact apart (slot := slot) (i := r) (j := j) (fun same =>
            later ((fits.separate r List.mem_cons_self j (List.mem_cons_of_mem _ mj) same).symm ▸ mj))
              c u offset
        exact (rest.untouched loc disjoint).trans (s.word_store_same loc _)
    · intro i outside
      exact (rest.protectedBytes i (fun j mj => outside j (List.mem_cons_of_mem _ mj))).trans
        (s.memory_store_outside loc _ _ (outside r List.mem_cons_self))

/-- Loading a row cannot change a different register. -/
theorem reload_runs {s : State} (frame : FrameLayout c s offset width) (fits : Fits c slot width rs)
    (regs : Registers) (stored : Saved c slot offset rs regs s) :
    ∃ t, execute s (reload c slot rs) = .continuing t ∧
      Storage s t ∧ (∀ r ∈ rs, t.registers r = regs r) ∧
      (∀ r ∉ rs, t.registers r = s.registers r) := by
  induction rs generalizing s with
  | nil => exact ⟨s,rfl,⟨rfl,rfl,rfl,rfl,rfl⟩,(fun _ m => by cases m),fun _ _ => rfl⟩
  | cons r rs ih =>
    let u := s.write r (regs r)
    have diff : c.pointer ≠ r := fun eq => fits.free (List.mem_cons.mpr (.inl eq))
    have next : FrameLayout c u offset width := by
      refine ⟨frame.frames,?_,frame.alignedOffset,frame.displacementFits⟩
      change (Function.update s.registers r (regs r) c.pointer).toNat = _
      rw [Function.update_of_ne diff]
      exact frame.pointer
    have read := frame.loadsSlot r ⟨slot r, fits.inside r List.mem_cons_self⟩
      (regs r) (stored r List.mem_cons_self)
    obtain ⟨t,run,mem,on,off⟩ := ih next fits.tail fun i hi => stored i (List.mem_cons_of_mem _ hi)
    refine ⟨t,?_,⟨mem.regions,mem.frame,mem.memory,mem.budget,mem.spent⟩,?_,?_⟩
    · rw [reload, execute_seq, read]
      exact run
    · intro i hi
      by_cases later : i ∈ rs
      · exact on i later
      · obtain rfl := (List.mem_cons.mp hi).resolve_right later
        exact (off _ later).trans (Function.update_self ..)
    · intro i hi
      simp only [List.mem_cons, not_or] at hi
      obtain ⟨ne,absent⟩ := hi
      exact (off i absent).trans (Function.update_of_ne ne _ _)

end Mettapedia.Machines.TIsa.CarriedFrame
