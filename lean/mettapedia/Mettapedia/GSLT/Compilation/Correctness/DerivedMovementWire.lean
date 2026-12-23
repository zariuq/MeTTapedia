module

public import Mettapedia.GSLT.Compilation.Correctness.DerivedMovementDecode

/-!
# Issuing the grouped proof as a live Transform task

The sender first requests the scheduled proof. The recipient checks
the actual linear commands and recovers the requested proof at the
original boundaries. The grouping can be kept private between the two
readers. Only the linear comparison tasks need to enter the queue.
-/

@[expose] public section
set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.AuthoredStages.Derived.Movement

open Mettapedia.OSLF.MeTTaIL Syntax ReferenceStep
open Structural (Event)
open Ordered.Native.Copying.Converting (Proof)

variable {A B C : Stage} {f g : Pattern → Pattern}

namespace Columns

open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.Interface (Frames)
universe u

variable {Obj : Type u} {Tm : Obj → Type} {Hom : Obj → Obj → Type} {G : Type}
    (X : Frames Tm Hom) (a : Obj) (prior : G)

structure Packet where
  start : Pattern
  finish : Pattern
  groups : List Form
  commands : Word

def issue (p : Path A) : Packet := ⟨p.start,p.finish,layout p.steps,leaves p.steps⟩

def returns (pkt : Packet) (p : Path A) :=
  pkt.start = p.start ∧ pkt.finish = p.finish ∧ read pkt.groups pkt.commands = some p.steps

instance (pkt : Packet) (p : Path A) : Decidable (returns pkt p) := by
  unfold returns
  infer_instance

theorem returns_issued (p : Path A) : returns (issue p) p :=
  ⟨rfl,rfl,left_inverse _⟩

theorem unique {p q : Path A} {pkt : Packet} (one : returns pkt p) (two : returns pkt q) :
    p = q := Path.ext (one.1.symm.trans two.1) (one.2.1.symm.trans two.2.1)
      (Option.some.inj (one.2.2.symm.trans two.2.2))

theorem exact_at (p q : Path A) : returns (issue p) q ↔ p = q :=
  ⟨unique (returns_issued p),fun eq => eq ▸ returns_issued p⟩

theorem accepted {p : Path A} {pkt : Packet} (ok : returns pkt p) :
    Queue.issued (fun _ : Unit => A) X a prior () pkt.start pkt.finish pkt.commands := by
  apply (executes _ _ _ _ _ ok.2.2).mpr
  rw [ok.1,ok.2.1]
  exact p.checked

/-- This test checks a proposed packet directly. It does not enumerate
other keys or other cuts. -/
def confirm {L M : Object} {κ : Type} (r : Reader L M κ) (p : Path L.stage)
    (keys : List κ) (pkt : Packet) : Bool :=
  match r.result p keys with
  | none => false
  | some q => decide (returns pkt q)

variable {L M : Object} {κ : Type} (r : Reader L M κ) (p : Path L.stage)
    (keys : List κ)

theorem confirmed (pkt : Packet) :
    confirm r p keys pkt ↔ ∃ q, r.result p keys = some q ∧ returns pkt q := by
  rw [confirm]
  split <;> simp_all

theorem replays (q : Path M.stage) :
    confirm r p keys (issue q) ↔ r.result p keys = some q := by
  rw [confirmed]
  simp [exact_at]

theorem issued_iff (pkt : Packet) :
    confirm r p keys pkt ↔
      Queue.issued (fun _ : Unit => M.stage) X a prior () pkt.start pkt.finish pkt.commands ∧
        ∃ q, r.result p keys = some q ∧ returns pkt q := by
  rw [confirmed]
  exact ⟨fun h => ⟨accepted X a prior h.choose_spec.2,h⟩,And.right⟩

theorem key_slots {pkt : Packet} (ok : confirm r p keys pkt) :
    keys.length = p.steps.length := by
  obtain ⟨_,hit,_⟩ := (confirmed ..).mp ok
  exact r.key_count _ _ _ hit

end Columns

end Mettapedia.GSLT.Compilation.Correctness.AuthoredStages.Derived.Movement
