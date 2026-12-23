module

public import Mettapedia.GSLT.Compilation.Correctness.DerivedMovementGenerator

/-!
# A bounded decision for two recorded controllers

Observe a pair of finite control registers. A disagreement identifies
the first different block after the common revision horizon. Passing
all pairs reached by this scan proves equality of the two infinite
records as elements of the filtered object.
-/

@[expose] public section
set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.AuthoredStages.Derived.Movement

open Mettapedia.OSLF.MeTTaIL Syntax ReferenceStep
open Structural (Event)
open Ordered.Native.Copying.Converting (Proof)

variable {A B C : Stage} {f g : Pattern → Pattern}

namespace Generator

variable {X : Object} {α β : Type} [Fintype α] [Fintype β]
    (g : Generator X α) (h : Generator X β) (r : Revision X) (S : Finset Command)

def inspect (x : α) : Pattern × Word :=
  let b := g.block x
  (b.start,b.steps.map (r.edit^[S.card-1]))

def advance (z : α × β) := (g.next z.1,h.next z.2)
def agrees (z : α × β) := decide (g.inspect r S z.1 = h.inspect r S z.2)

def compare : Option ℕ × ℕ := Orbit.inspect (g.advance h) (g.agrees h r S)
  (Fintype.card α * Fintype.card β) (g.start,h.start)

omit [Fintype α] [Fintype β] in
theorem index (i : ℕ) :
    (g.advance h)^[i] (g.start,h.start) = (g.register i,h.register i) := by
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [Function.iterate_succ_apply',ih]
    simp only [advance,register,Function.iterate_succ_apply']

theorem work :
    (g.compare h r S).2 ≤ Fintype.card α * Fintype.card β ∧
    (g.compare h r S).2 = ((g.compare h r S).1.map Nat.succ).getD
      (Fintype.card α * Fintype.card β) := Orbit.used ..

theorem checked : (g.compare h r S).1 = none ↔
    ∀ i, g.inspect r S (g.register i) = h.inspect r S (h.register i) := by
  rw [compare,← Fintype.card_prod,Orbit.successive]
  simp only [index,agrees,decide_eq_true_eq]

theorem mismatch {i : ℕ} (failed : (g.compare h r S).1 = some i) :
    i < Fintype.card α * Fintype.card β ∧
    g.inspect r S (g.register i) ≠ h.inspect r S (h.register i) ∧
    ∀ j < i, g.inspect r S (g.register j) = h.inspect r S (h.register j) := by
  have observed := Orbit.first (g.advance h) (g.agrees h r S)
    (n := Fintype.card α * Fintype.card β) (s := (g.start,h.start)) failed
  simpa only [index,agrees,decide_eq_false_iff_not,decide_eq_true_eq] using observed

variable (first : g.accepts r S) (second : h.accepts r S)

theorem report (i : ℕ) :
    let t := (r.update^[S.card-1] (g.unfoldRun r S first)).val
    g.inspect r S (g.register i) = (t.state i,t.part i) := by
  dsimp only
  rw [Revision.points,Revision.parts]
  rfl

theorem correct : (g.compare h r S).1 = none ↔
    stream_strict.pack r.series 0 {g.unfoldRun r S first} =
      stream_strict.pack r.series 0 {h.unfoldRun r S second} := by
  have l := g.covers r S first
  have m := h.covers r S second
  have closed := ((g.recognized ..).mp first).2.1.1
  rw [← r.under_revision closed l m,r.uniform closed l m,checked]
  simp only [g.report r S first,h.report r S second,Prod.mk.injEq]
  exact ⟨fun ok => Subtype.ext (Run.agree (fun i => (ok i).1) (fun i => (ok i).2)),
    fun eq i => by rw [eq];simp⟩

end Generator

end Mettapedia.GSLT.Compilation.Correctness.AuthoredStages.Derived.Movement
