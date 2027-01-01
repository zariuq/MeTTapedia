module

public import Mettapedia.Machines.TIsa.Places.Homes

/-!
# Values kept in their producers

A masked register read is a view of the old source and the actual
mask. An immediate needs no cell. A comparison can leave the result
as a predicate on a flag. Each choice supplies a step of the general
assembly law. None depends on which continuation the caller plugs.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Machines.TIsa.Places

open SourceSyntax WordExecution FundedLoop

variable {P F : Type} {a b c d r : Edge P F}

def Edge.replace (a : Edge P F) (i : Reg) (place : Place P F) : Edge P F :=
  ⟨Function.update a.layout i place, a.live⟩

def Edge.define (a : Edge P F) (i : Reg) (place : Place P F) : Edge P F :=
  ⟨Function.update a.layout i place, insert i a.live⟩

private theorem erased (i : Reg) (rs : Finset Reg) :
    (insert i rs).erase i = rs.erase i := by ext; simp

theorem Fits.deferred {s m} (h : Fits a s m) {i : Reg} {v : Word} {p : Place P F}
    (value : p.get m.cpu = some v) : Fits (a.define i p) (s.write i v) m :=
  ⟨delay (live := insert i a.live) (h.words.restrict (by rw [erased]; exact Finset.erase_subset _ _)) value,
    h.regions, h.frame, h.memory, h.budget, h.spent⟩

theorem Runs.constant (i : Reg) (k : Word) :
    Runs a (a.define i (literal k)) r (.ofStmt (.instruction (.immediate .u64 i k))) pass :=
  fun _ _ h => .next (h.deferred rfl)

def masked (view : Place P F) (k : Word) : Place P F :=
  view.map (Option.map (· &&& k))

theorem Runs.masked (dst src : Reg) (k : Word) (read : src ∈ a.live) :
    Runs a (a.define dst (Places.masked (a.layout src) k)) r
      (.immediate (.plain .band .u64) dst src k) pass := by
  intro s m h
  have isMask : (Places.masked (a.layout src) k).get m.cpu = some (s.registers src &&& k) :=
    congrArg (Option.map (· &&& k)) (h.words src read)
  exact .next (h.deferred isMask)

section

variable [DecidableEq F]

def compareFlag (f : F) (test : Comparison) (p : Place P F) (k : Word) :
    Action P F := fun m => do
  let x ← p.get m.cpu
  pass {m with cpu := m.cpu.putFlag f (test.evaluate x k)}

def truth (f : F) : Place P F :=
  (View.flag f).map (fun b => some (booleanWord b))

/-- The clobber list here is one bit. A target that overwrites several
bits must discharge the condition for all of them. -/
theorem Runs.flag (f : F) (test : Comparison) (dst src : Reg) (k : Word)
    (read : src ∈ a.live)
    (safe : ∀ m, Protected a.layout m (a.live.erase dst) {.flag f}) :
    Runs a (a.define dst (truth f)) r
      (.ofStmt (.instruction (.compare test .u64 dst src (.immediate k))))
      (compareFlag f test (a.layout src) k) := by
  intro s m h
  let bit := test.evaluate (s.registers src) k
  have made : (truth f).get (m.cpu.putFlag f bit) = some (booleanWord bit) := by
    simp [truth, View.map, View.flag, Machine.putFlag]
  have ok := assign (live := insert dst a.live) (dst := dst)
    (h.words.restrict (by rw [erased]; exact Finset.erase_subset _ _))
    (flag_write m.cpu f bit) (by rw [erased]; exact safe m.cpu) made
  have ready : Fits (a.define dst (truth f)) (s.write dst (booleanWord bit))
      {m with cpu := m.cpu.putFlag f bit} :=
    ⟨ok, h.regions, h.frame, h.memory, h.budget, h.spent⟩
  simp only [compareFlag, h.words src read, Option.bind_eq_bind, Option.bind_some]
  exact .next ready

end

theorem masked_read (p : Place P F) (m : Machine P F) (v k : Word)
    (read : p.get m = some v) :
    (masked p k).get m = some (v &&& k) ∧ (masked p k).uses m = p.uses m := by
  simp [masked, View.map, read]

/-- Saving only the source and forgetting the mask is sound precisely
on inputs where all the original set bits survive. -/
theorem forget_mask_iff {p : Place P F} {m : Machine P F} {v : Word} (read : p.get m = some v)
    (k : Word) : (masked p k).get m = p.get m ↔ v &&& k = v := by
  rw [(masked_read p m v k read).1, read, Option.some.injEq]

end Mettapedia.Machines.TIsa.Places
