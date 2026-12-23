module

public import Mettapedia.GSLT.Compilation.Correctness.DerivedMovementVacant

/-!
# Empty output, missing output and exact key counts

When every command disappears, the receiving word has no entries.
The receipt still contains one empty block per input command.
Subsequent interpretations always carry a stay to a stay.
-/

@[expose] public section
set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.AuthoredStages.Derived.Movement

open Mettapedia.OSLF.MeTTaIL Syntax ReferenceStep
open Structural (Event)
open Ordered.Native.Copying.Converting (Proof)

variable {A B C : Stage} {f g : Pattern → Pattern}

namespace Reader

variable {X Y : Object} {κ : Type} (r : Reader X Y κ)

theorem input_one (c : Ticket X) :
    inputs (X := X) (Path.single c.val c.property) = [c] := rfl

theorem once (c : Ticket X) (k : κ) (q : Path Y.stage) :
    r.result (Path.single c.val c.property) [k] = some q ↔
      ∃ b, r.read c k = some b ∧ middle b = q := by
  rw [returned,input_one]
  constructor
  · rintro ⟨first,last,bs,ok,eq⟩
    obtain ⟨b,one,rest⟩ := Option.bind_eq_some_iff.mp ok
    obtain ⟨_,empty,more⟩ := Option.bind_eq_some_iff.mp rest
    cases empty
    cases more
    change b.steps ++ [] = q.steps at eq
    rw [List.append_nil] at eq
    exact ⟨_,one,Path.ext first.symm last.symm eq⟩
  rintro ⟨b,one,rfl⟩
  exact ⟨rfl,rfl,[b.steps],Option.bind_eq_some_iff.mpr ⟨_,one,rfl⟩,List.append_nil _⟩

/-- A reader consumes exactly one key per input command even if the
entire result is an empty path. -/
theorem key_count (p : Path X.stage) (ks : List κ) (q : Path Y.stage)
    (ok : r.result p ks = some q) : ks.length = p.steps.length := by
  obtain ⟨_,_,bs,run,_⟩ := (r.returned ..).mp ok
  have count := (r.sound run).2
  simpa [inputs] using count

theorem empty_blocks {p : Path X.stage} {ks : List κ} {bs : List Word}
    (read : r.replay (inputs p) ks = some bs) (silent : bs.flatten = []) :
    bs = List.replicate p.steps.length [] := by
  have eq := (r.sound read).1.length_eq.symm
  rw [supplied] at eq
  apply List.eq_replicate_iff.mpr
  refine ⟨eq,?_⟩
  intro u m
  apply List.eq_nil_iff_forall_not_mem.mpr
  intro x mem
  have seen : x ∈ bs.flatten := List.mem_flatten.mpr ⟨u,m,mem⟩
  rw [silent] at seen
  exact List.not_mem_nil seen

theorem failed (c : Ticket X) (k : κ) :
    r.result (Path.single c.val c.property) [k] = none ↔ r.read c k = none := by
  rw [Option.eq_none_iff_forall_not_mem,Option.eq_none_iff_forall_not_mem]
  constructor
  · intro no b yes
    exact no _ ((r.once c k (middle b)).mpr ⟨b,yes,rfl⟩)
  · intro no q ok
    obtain ⟨b,h,_⟩ := (r.once ..).mp ok
    exact no b h

end Reader

open _root_.CategoryTheory

theorem stay {X Y : Object} (r : X ⟶ Y) (x : Pattern) (p : Path Y.stage) :
    r.carries (Path.stay x) p ↔ p = Path.stay (r.term x) := by
  constructor
  · rintro ⟨start,_,hit⟩
    exact Path.agree _ _ start hit
  rintro rfl
  exact ⟨rfl,rfl,rfl⟩

end Mettapedia.GSLT.Compilation.Correctness.AuthoredStages.Derived.Movement
