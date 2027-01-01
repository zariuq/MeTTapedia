module

public import Mettapedia.Machines.TIsa.Funded.Operations
public import Mettapedia.Machines.TIsa.EntryValidity

/-!
# Retaining the layout of a suspended invocation

A program may change data bytes, registers and its debit. No word
operation can move a region, change its permissions or unback a byte.
The proof is compositional through nested loops, LEAVE and either exit.
The same reasoning applies to a new target operation once it establishes
this property.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Machines.TIsa.FundedLoop.RetainedLayout

open SourceSyntax WordExecution EntryValidity TypeAdmission

structure Keeps (s t : State) : Prop where
  regions : t.regions = s.regions
  frame : t.frame = s.frame
  backed : Backed s → Backed t

theorem Keeps.refl (s : State) : Keeps s s := ⟨rfl,rfl,id⟩

theorem Keeps.trans {s t u : State} (p : Keeps s t) (q : Keeps t u) : Keeps s u :=
  ⟨q.regions.trans p.regions,q.frame.trans p.frame,q.backed ∘ p.backed⟩

def Closed (b : Block) : Prop := ∀ s, Keeps s (b.run s).after

def Open (b : OpenBlock) : Prop := ∀ k, Closed k → Closed (b.plug k)

theorem word (code : Stmt) : Closed (.ofStmt code) := by
  intro s
  obtain ⟨r,f⟩ := FrameWords.execute_keeps s code
  exact ⟨r,f,backed_preserved s code⟩

theorem value (op : BinaryOperand.Op) (dst left : Reg) (k : Word) :
    Closed (.immediate op dst left k) := by
  intro s
  simp only [Block.immediate,BinaryOperand.run]
  cases op.apply (s.registers left) (BinaryOperand.value s (.immediate k)) <;>
    exact ⟨rfl,rfl,id⟩

theorem effect (op : Regions.RegisterEffect) : Closed op.block := by
  intro s
  simp only [Regions.RegisterEffect.block]
  split <;> exact ⟨rfl,rfl,id⟩

/-- A literal store can change a byte, even through an alias, but cannot
open a hole in the backing of a live region. -/
theorem store (op : Regions.LiteralStore) : Closed op.block := by
  intro s
  simp only [Regions.LiteralStore.block]
  cases op.address s with
  | none => exact Keeps.refl _
  | some a =>
    refine ⟨rfl,rfl,?_⟩
    intro backed x live
    change (writeBytes s.memory a op.bytes x).isSome
    by_cases apart : x < a ∨ a + op.bytes.length ≤ x
    · rw [writeBytes_outside _ _ _ _ apart]
      exact backed x live
    · have within : x - a < op.bytes.length := by omega
      have read := WordRecipes.writeBytes_at s.memory a op.bytes (x-a) within
      rw [Nat.add_sub_of_le (by omega : a ≤ x)] at read
      rw [read,List.getElem?_eq_getElem within]
      rfl

theorem operation : ∀ op, Closed ((Regions.WordOperation.family 0).operation op)
  | .inl cmd => effect cmd.effect
  | .inr cmd => store cmd

theorem sequence {f : Flow} {s : State} (prior : Keeps s f.after)
    (k : State → Flow) (after : ∀ t, Keeps t (k t).after) :
    Keeps s (f.thenContinue k).after := by
  cases f with
  | continuing t => exact prior.trans (after t)
  | returned => exact prior

theorem Open.close {x : OpenBlock} (p : Open x) : Closed x.close := p _ (word .skip)

theorem Open.seq {x : Block} {y : OpenBlock} (a : Closed x) (b : Open y) :
    Open (.seq x y) :=
  fun k good s => sequence (a s) _ (b k good)

theorem Closed.open {x : Block} (p : Closed x) : Open (.atom x) :=
  Open.seq p (fun _ ok => ok)

theorem Open.branch (c : Reg) {x y : OpenBlock} (a : Open x) (b : Open y) :
    Open (.branch c x y) := by
  intro k good s
  simp only [OpenBlock.branch,Block.branch]
  split
  · exact a k good s
  · split
    · exact b k good s
    · exact Keeps.refl s

theorem guard (g : Option Reg) (k : State → Flow)
    (stable : ∀ s, Keeps s (k s).after) (s : State) :
    Keeps s (continueLoop s g k).after := by
  cases g with
  | none => exact stable s
  | some r =>
    rw [continueLoop_some]
    split
    · exact stable s
    · split <;> exact Keeps.refl s

theorem iterations {body : Block} (ok : Closed body)
    (i : Reg) (g : Option Reg) (n : ℕ) (s : State) :
    Keeps s (loop body.run i g n s).after := by
  induction n generalizing s with
  | zero => exact Keeps.refl s
  | succ n ih =>
    rw [loop_succ]
    apply guard
    intro t
    apply sequence (ok t)
    intro u
    apply guard
    intro v
    exact Keeps.trans (t := v.write i (v.registers i + 1)) ⟨rfl,rfl,id⟩ (ih (v.write i (v.registers i + 1)))

theorem bounded (i n : Reg) (g : Option Reg) (cap : BitVec 32)
    {body : Block} (ok : Closed body) : Closed (.counted i n g cap body) := by
  intro s
  simp only [Block.counted]
  split
  · exact Keeps.refl s
  · exact Keeps.trans (t := s.write i 0) ⟨rfl,rfl,id⟩ (iterations ok i g _ (s.write i 0))

theorem visits (d : Funding.Grade) {body : OpenBlock} {pause : Block}
    (inside : Open body) (stop : Closed pause) (n : ℕ) :
    Closed (OpenBlock.iterate d body pause n) := by
  induction n with
  | zero => exact stop
  | succ n ih =>
    intro s
    simp only [OpenBlock.iterate,OpenBlock.enter]
    split
    · exact Keeps.trans (t := pay s d.units) ⟨rfl,rfl,id⟩ (inside _ ih (pay s d.units))
    · exact stop s

theorem funded (d : Funding.Grade) {body : OpenBlock} {pause : Block}
    (inside : Open body) (stop : Closed pause) :
    Closed (OpenBlock.funded d body pause) :=
  fun s => visits d inside stop _ s

theorem meaning {E : Type} (family : E → Block) (safe : ∀ e, Closed (family e)) :
    ∀ x : Extended.Form E, Open (Extended.meaning family x)
  | .skip | .ret .. | .fund .. => by rw [Extended.meaning]; exact (word _).open
  | .instruction i => by
    rw [Extended.meaning]
    split
    · exact (word _).open
    · exact (safe _).open
    · exact (value _ _ _ _).open
    · exact fun _ _ => word .skip
    · exact (funded _ (meaning family safe _) (meaning family safe _).close).open
  | .seq x y => by
    rw [Extended.meaning]
    exact Open.seq (meaning family safe x).close (meaning family safe y)
  | .branch c x y => by
    rw [Extended.meaning]
    exact Open.branch c (meaning family safe x) (meaning family safe y)
  | .counted _ _ _ x | .early _ _ _ _ x => by
    rw [Extended.meaning]
    exact (bounded _ _ _ _ (meaning family safe x).close).open
termination_by term => sizeOf term
decreasing_by
  all_goals first
    | decreasing_tactic
    | cases i <;> simp_all [Instruction.view]
      omega

end Mettapedia.Machines.TIsa.FundedLoop.RetainedLayout
