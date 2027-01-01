module

public import Mettapedia.Machines.TIsa.EquationCompiler.Records.Move

/-!
# Relocating every retained root preserves its payload and sharing

A holder can be an active parameter, a name in a saved continuation,
or a client outside the kernel. Holders are enumerated together, moved
by the same forwarding table, and retain their original multiplicity.
The theorem applies to a finite graph with shared children regardless
of whether parents or children occupy lower addresses.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Machines.TIsa.EquationCompiler.Records

namespace Compact

open Mettapedia.Machines.ResourceOwnership (Roots)
open Trace (Included target)

variable {h : Heap} {K : Type} [DecidableEq K] {p q : Nat} {w : Word} {x : Payload}

def collect (well : Layout h) (roots : Roots K Word) : Plan h :=
  ⟨Trace.marked h roots,Trace.marked_in roots,well⟩

theorem Plan.pointer (plan : Plan h) (small : p < 2^61) :
    plan.forward (ptr p) = ptr (plan.move p) := by
  rw [forward,ite_eq_left (ptr_kind p).1,target,ptr_index small]

theorem Plan.immediate (plan : Plan h) (v : Literal) : plan.forward v.word = v.word := by
  rw [forward,ite_eq_right (native v).1]

theorem Plan.sharing {plan : Plan h} (a : p ∈ plan.live) (b : q ∈ plan.live) :
    plan.forward (ptr p) = plan.forward (ptr q) ↔ p = q := by
  obtain ⟨_,first⟩ := plan.layout.written _ (plan.inside a)
  obtain ⟨_,last⟩ := plan.layout.written _ (plan.inside b)
  rw [plan.pointer first.base,plan.pointer last.base]
  exact ⟨fun eq => plan.injective a b
    (ptr_inj (plan.representable a) (plan.representable b) eq),
    fun eq => congrArg (fun i => ptr (plan.move i)) eq⟩

theorem retained (well : Layout h) (roots : Roots K Word)
    (encoded : Holds h w x) (live : Included (Trace.marked h roots) w) :
    let plan := collect well roots
    Holds plan.image (plan.forward w) x := by
  let plan := collect well roots
  change Holds plan.image (plan.forward w) x
  induction encoded with
  | atom a => rw [plan.immediate];exact .atom _
  | foreign slot => rw [Plan.forward,foreign_tag,ite_eq_right (by decide)]; exact .foreign _
  | @tuple p xs row fields ih =>
    have inside : p ∈ plan.live := by
      have here := live (ptr_kind p).1
      rw [target,ptr_index row.base] at here
      exact here
    rw [plan.pointer row.base]
    apply Holds.tuple (plan.row inside row)
    intro i
    rw [plan.field inside row i]
    exact ih i (Trace.next row inside i (fields i))

theorem holder (well : Layout h) {roots : Roots K Word} {key : K}
    (member : (key,w) ∈ roots) (encoded : Holds h w x) :
    let plan := collect well roots
    Holds plan.image (plan.forward w) x :=
  retained well roots encoded (Trace.root encoded member)

/-- Preserve every entry of an indexed environment. The root set is
used for tracing and does not replace the environment. -/
theorem all_holders (well : Layout h) (roots : Roots K Word) (read : K → Word)
    (input : K → Payload) (listed : ∀ k, (k,read k) ∈ roots)
    (good : ∀ k, Holds h (read k) (input k)) :
    let plan := collect well roots
    Layout plan.image ∧ plan.image.used ≤ h.used ∧
      ∀ k, Holds plan.image (plan.forward (read k)) (input k) :=
  ⟨Plan.layout_image _,Plan.small _,fun k => holder well (listed k) (good k)⟩

end Compact

end Mettapedia.Machines.TIsa.EquationCompiler.Records
