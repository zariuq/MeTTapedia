module

public import Mettapedia.Validation.Micromath.StreamReplay
public import Mettapedia.Languages.Micromath.FlattenSound

/-!
# Replay is the kernel run

`replay` executes a proof on a dump with one new slot per result. Each of its
steps is the kernel's step (`InstructionSemantics.step`):

* on the proof as written (`replay_runs`): the kernel run from the dump's
  state succeeds, and each slot holds what the replay reads for it, so the last
  instruction writes the last replayed fact. This is what `check-solution`
  executes;
* on the renamed proof (`replay_renamed`): the run ends in exactly the
  replayed slots. This is the state that compilation continues.

`startOk` is a Bool check of the flattening state that compilation starts
from; when it holds, that state agrees with the replayed kernel state, is
named, and has the replayed facts in place (`startOk_sound`), which is what
`Flatten.emit_sound` and `Flatten.emit_total` assume.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Validation.Micromath.StreamReplay

open Mettapedia.Languages.Micromath
open Mettapedia.Languages.Micromath.Flatten
open Mettapedia.Tools.Formats.Micromath

/-- The kernel instruction of a proof instruction. -/
def toKernel : Instr → InstructionSemantics.Instruction
  | .opaque _ => .opaque
  | .op o => o.toInstruction

/-- Slots given by an array; past its end, the zero tuple. -/
def kstateOf (slots : Array Claim) (frontier : Nat) : KState := ⟨frontier, fun i => slots.getD i dummy⟩

/-- The kernel state of a dump: its theorems by slot. -/
def dumpState (dump : Dump) : KState := kstateOf dump.theorems dump.lastConst

/-- Every slot that a replay reads exists. -/
def RState.Wf (n : Nat) (r : RState) : Prop :=
  n < r.slots.size ∧ ∀ {s i : Nat}, r.cur[s]? = some i → i < r.slots.size

theorem RState.read_lt {n : Nat} {r : RState} (w : r.Wf n) (s : Nat) : r.read n s < r.slots.size := by
  have hn := w.1
  unfold RState.read
  cases h : r.cur[s]? with
  | some i => exact w.2 h
  | none =>
    simp only [Option.getD_none]
    split
    · omega
    · exact hn

theorem RState.push_wf {n : Nat} {r : RState} (w : r.Wf n) (d : Nat) (c : Claim) (o : Op) :
    (r.push d c o).Wf n := by
  have hn := w.1
  refine ⟨by simp [RState.push]; omega, fun {s i} h => ?_⟩
  simp only [RState.push] at h ⊢
  rw [Std.HashMap.getElem?_insert] at h
  split at h
  · cases h; simp
  · have := w.2 h; simp; omega

/-- A pushed result is read at its destination; every other slot reads as before. -/
theorem RState.fact_push {n : Nat} {r : RState} (w : r.Wf n) (d : Nat) (c : Claim) (o : Op) :
    (r.push d c o).fact n = Function.update (r.fact n) d c := by
  funext s
  unfold RState.fact RState.read
  simp only [RState.push]
  by_cases e : s = d
  · subst e
    rw [Function.update_self]
    simp only [Std.HashMap.getElem?_insert_self, Option.getD_some, Array.getElem?_push_size]
  · have ne : ¬((d == s) = true) := fun h => e (beq_iff_eq.mp h).symm
    rw [Function.update_of_ne e, Std.HashMap.getElem?_insert, ite_eq_right ne]
    have lt : r.read n s < r.slots.size := RState.read_lt w s
    unfold RState.read at lt
    rw [Array.getElem?_push, ite_eq_right (Nat.ne_of_lt lt)]

theorem getD_push (a : Array Claim) (c : Claim) :
    (fun i => (a.push c).getD i dummy) = Function.update (fun i => a.getD i dummy) a.size c := by
  funext i
  by_cases e : i = a.size
  · subst e; simp [Array.getD]
  · rw [Function.update_of_ne e]
    simp only [Array.getD, Array.size_push]
    by_cases lt : i < a.size
    · simp [lt, Nat.lt_succ_of_lt lt, Array.getElem_push_lt lt]
    · have : ¬ i < a.size + 1 := by omega
      simp [lt, this]

/-- The kernel state that a replay presents: slots as the replay reads them. -/
def RState.view (n : Nat) (r : RState) : KState := ⟨r.frontier, r.fact n⟩

/-- The kernel state of the replayed slots. -/
def RState.flat (r : RState) : KState := kstateOf r.slots r.frontier

/-- One replay step is one kernel step on the proof as written, and one kernel
step on the renamed proof. -/
theorem replayStep_sound {n : Nat} {r r' : RState} {ins : Instr} (w : r.Wf n)
    (h : replayStep n r ins = .ok r') :
    r'.Wf n ∧ InstructionSemantics.step (r.view n) (toKernel ins) = some (r'.view n) ∧
      ∃ x, r'.ops = r.ops.push x ∧ InstructionSemantics.step r.flat (toKernel x) = some r'.flat := by
  have read_fact : ∀ s, r.flat.slot (r.read n s) = r.fact n s := by
    intro s
    simp [RState.flat, kstateOf, RState.fact, Array.getD_eq_getD_getElem?]
  cases ins with
  | «opaque» s =>
    simp only [replayStep] at h
    split at h
    · rename_i e
      cases h
      refine ⟨⟨w.1, w.2⟩, ?_, .opaque s, rfl, ?_⟩
      · simp only [toKernel, InstructionSemantics.step, RState.view, e]
        rfl
      · simp [toKernel, InstructionSemantics.step, RState.flat, kstateOf, e]
    · cases h
  | op o =>
    cases o with
    | define s f x y d =>
      simp only [replayStep] at h
      split at h
      · rename_i e
        split at h
        · rename_i b
          cases h
          have w' := RState.push_wf w d ⟨s, f, x, y⟩ (.define s f x y r.slots.size)
          refine ⟨⟨w'.1, w'.2⟩, ?_, .op (.define s f x y r.slots.size), rfl, ?_⟩
          · have fp := RState.fact_push w d ⟨s, f, x, y⟩ (.define s f x y r.slots.size)
            have hv : RState.view n ({ r with
                frontier := s, defs := r.defs.insert s r.slots.size }.push d ⟨s, f, x, y⟩
                  (.define s f x y r.slots.size)) =
                ⟨s, Function.update (r.fact n) d ⟨s, f, x, y⟩⟩ := by
              simp only [RState.view]
              rw [← fp]
              rfl
            rw [hv]
            simp only [RState.view, toKernel, Op.toInstruction, InstructionSemantics.step,
              b, and_self, ↓reduceIte]
            subst e
            rfl
          · simp only [RState.flat, kstateOf, toKernel, Op.toInstruction,
              InstructionSemantics.step, b, and_self, ↓reduceIte, RState.push]
            rw [getD_push, e]
            rfl
        · cases h
      · cases h
    | proj1 x y d =>
      simp only [replayStep] at h
      cases h
      have w' := RState.push_wf w d ⟨x, 0, x, y⟩ (.proj1 x y r.slots.size)
      refine ⟨w', ?_, .op (.proj1 x y r.slots.size), rfl, ?_⟩
      · have fp := RState.fact_push w d ⟨x, 0, x, y⟩ (.proj1 x y r.slots.size)
        simp only [RState.view, toKernel, Op.toInstruction, InstructionSemantics.step,
          InstructionSemantics.Inference.result, Option.map_some]
        rw [fp]
        rfl
      · simp only [RState.flat, kstateOf, toKernel, Op.toInstruction, InstructionSemantics.step,
          InstructionSemantics.Inference.result, Option.map_some, RState.push]
        rw [getD_push]
        rfl
    | proj2 x y d =>
      simp only [replayStep] at h
      cases h
      have w' := RState.push_wf w d ⟨y, 1, x, y⟩ (.proj2 x y r.slots.size)
      refine ⟨w', ?_, .op (.proj2 x y r.slots.size), rfl, ?_⟩
      · have fp := RState.fact_push w d ⟨y, 1, x, y⟩ (.proj2 x y r.slots.size)
        simp only [RState.view, toKernel, Op.toInstruction, InstructionSemantics.step,
          InstructionSemantics.Inference.result, Option.map_some]
        rw [fp]
        rfl
      · simp only [RState.flat, kstateOf, toKernel, Op.toInstruction, InstructionSemantics.step,
          InstructionSemantics.Inference.result, Option.map_some, RState.push]
        rw [getD_push]
        rfl
    | refl a d =>
      simp only [replayStep] at h
      cases h
      have w' := RState.push_wf w d ⟨a, a, 0, 1⟩ (.refl a r.slots.size)
      refine ⟨w', ?_, .op (.refl a r.slots.size), rfl, ?_⟩
      · have fp := RState.fact_push w d ⟨a, a, 0, 1⟩ (.refl a r.slots.size)
        simp only [RState.view, toKernel, Op.toInstruction, InstructionSemantics.step,
          InstructionSemantics.Inference.result, Option.map_some]
        rw [fp]
        rfl
      · simp only [RState.flat, kstateOf, toKernel, Op.toInstruction, InstructionSemantics.step,
          InstructionSemantics.Inference.result, Option.map_some, RState.push]
        rw [getD_push]
        rfl
    | sub1 i j k l d =>
      simp only [replayStep] at h
      split at h
      · rename_i c hc
        cases h
        have w' := RState.push_wf w d c (.sub1 (r.read n i) (r.read n j) (r.read n k) (r.read n l) r.slots.size)
        refine ⟨w', ?_, .op (.sub1 (r.read n i) (r.read n j) (r.read n k) (r.read n l) r.slots.size), rfl, ?_⟩
        · have fp := RState.fact_push w d c (.sub1 (r.read n i) (r.read n j) (r.read n k) (r.read n l) r.slots.size)
          simp only [RState.view, toKernel, Op.toInstruction, InstructionSemantics.step,
            InstructionSemantics.Inference.result, hc, Option.map_some]
          rw [fp]
          rfl
        · simp only [toKernel, Op.toInstruction, InstructionSemantics.step,
            InstructionSemantics.Inference.result, read_fact, hc, Option.map_some]
          simp only [RState.flat, kstateOf, RState.push]
          rw [getD_push]
      · cases h
    | sub2 i j k l d =>
      simp only [replayStep] at h
      split at h
      · rename_i c hc
        cases h
        have w' := RState.push_wf w d c (.sub2 (r.read n i) (r.read n j) (r.read n k) (r.read n l) r.slots.size)
        refine ⟨w', ?_, .op (.sub2 (r.read n i) (r.read n j) (r.read n k) (r.read n l) r.slots.size), rfl, ?_⟩
        · have fp := RState.fact_push w d c (.sub2 (r.read n i) (r.read n j) (r.read n k) (r.read n l) r.slots.size)
          simp only [RState.view, toKernel, Op.toInstruction, InstructionSemantics.step,
            InstructionSemantics.Inference.result, hc, Option.map_some]
          rw [fp]
          rfl
        · simp only [toKernel, Op.toInstruction, InstructionSemantics.step,
            InstructionSemantics.Inference.result, read_fact, hc, Option.map_some]
          simp only [RState.flat, kstateOf, RState.push]
          rw [getD_push]
      · cases h

/-! ## Whole proofs -/

theorem replay_fold {n : Nat} : ∀ (l : List Instr) {r r' : RState}, r.Wf n →
    l.foldlM (replayStep n) r = .ok r' →
    r'.Wf n ∧ (l.map toKernel).foldlM InstructionSemantics.step (r.view n) = some (r'.view n) ∧
      ∃ new : List Instr, r'.ops.toList = r.ops.toList ++ new ∧
        (new.map toKernel).foldlM InstructionSemantics.step r.flat = some r'.flat
  | [], r, r', w, h => by
    cases h
    exact ⟨w, rfl, [], by simp, rfl⟩
  | ins :: l, r, r', w, h => by
    simp only [List.foldlM_cons] at h
    cases h1 : replayStep n r ins with
    | error e =>
      rw [h1] at h
      cases h
    | ok r1 =>
      rw [h1] at h
      obtain ⟨w1, k1, x, o1, f1⟩ := replayStep_sound w h1
      obtain ⟨w', k', new, o', f'⟩ := replay_fold l w1 h
      refine ⟨w', ?_, x :: new, ?_, ?_⟩
      · simp only [List.map_cons, List.foldlM_cons, k1]
        exact k'
      · rw [o', o1]
        simp
      · simp only [List.map_cons, List.foldlM_cons, f1]
        exact f'

theorem start_wf (dump : Dump) : (RState.start dump).Wf dump.theorems.size :=
  ⟨by simp [RState.start], fun h => by simp [RState.start] at h⟩

theorem start_view (dump : Dump) : (RState.start dump).view dump.theorems.size = dumpState dump := by
  simp only [RState.view, dumpState, kstateOf, RState.start]
  congr 1
  funext i
  simp only [RState.fact, RState.read, Std.HashMap.getElem?_empty, Option.getD_none, Array.getD]
  by_cases lt : i < dump.theorems.size
  · simp [lt, Array.getElem?_push, Nat.ne_of_lt lt]
  · simp [lt]

theorem start_flat (dump : Dump) : (RState.start dump).flat = dumpState dump := by
  simp only [RState.flat, dumpState, kstateOf, RState.start]
  congr 1
  funext i
  simp only [Array.getD, Array.size_push]
  by_cases lt : i < dump.theorems.size
  · simp [lt, Nat.lt_succ_of_lt lt, Array.getElem_push_lt lt]
  · by_cases e : i = dump.theorems.size
    · subst e; simp
    · have : ¬ i < dump.theorems.size + 1 := by omega
      simp [lt, this]

/-- Replay is the kernel run of the proof as written: from the dump's state it
succeeds, and each slot holds what the replay reads for it. -/
theorem replay_runs {dump : Dump} {prog : Array Instr} {r : RState} (h : replayState dump prog = .ok r) :
    (prog.toList.map toKernel).foldlM InstructionSemantics.step (dumpState dump) =
      some (r.view dump.theorems.size) := by
  have := (replay_fold prog.toList (start_wf dump) (by rw [Array.foldlM_toList]; exact h)).2.1
  rwa [start_view] at this

/-- Replay is also the kernel run of the renamed proof, which ends in exactly
the replayed slots: the state that compilation continues. -/
theorem replay_renamed {dump : Dump} {prog : Array Instr} {r : RState} (h : replayState dump prog = .ok r) :
    (r.ops.toList.map toKernel).foldlM InstructionSemantics.step (dumpState dump) = some r.flat := by
  obtain ⟨_, _, new, o, f⟩ := replay_fold prog.toList (start_wf dump) (by rw [Array.foldlM_toList]; exact h)
  have e : r.ops.toList = new := by simpa [RState.start] using o
  rw [e, ← start_flat]
  exact f

/-! ## The state compilation starts from -/

/-- A check that the flattening state agrees with the replayed slots. -/
def startOk (st : Flatten.State) (r : RState) : Bool :=
  st.frontier == r.frontier && st.nextSlot == r.slots.size &&
    st.facts.toList.all (fun e => decide (r.slots[e.2]? = some e.1.claim)) &&
    st.names.toList.all (fun e => decide (e.2 ≤ r.frontier) && st.facts.contains (e.2, e.1.1, e.1.2.1, e.1.2.2))

/-- When the check holds, the starting state meets the hypotheses of
`Flatten.emit_sound` and `Flatten.emit_total`. -/
theorem startOk_sound {st : Flatten.State} {r : RState} (h : startOk st r = true) :
    Agrees st r.flat ∧ Named st ∧ BaseIn (fun i => r.slots[i]?) st r.flat := by
  simp only [startOk, Bool.and_eq_true, beq_iff_eq, List.all_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨hf, hn⟩, hfacts⟩, hnames⟩ := h
  have slotOf : ∀ {i : Nat} {c : Claim}, r.slots[i]? = some c → i < st.nextSlot ∧ r.flat.slot i = c := by
    intro i c e
    have lt : i < r.slots.size := (Array.getElem?_eq_some_iff.mp e).1
    refine ⟨by omega, ?_⟩
    simp [RState.flat, kstateOf, Array.getD_eq_getD_getElem?, e]
  refine ⟨⟨by simp [RState.flat, kstateOf, hf], fun {k i} e => ?_⟩, ⟨fun {k n} e => ?_, fun {f x y n} e => ?_⟩,
    fun {i c} e => slotOf e⟩
  · exact slotOf (hfacts (k, i) (Std.HashMap.mem_toList_iff_getElem?_eq_some.mpr e))
  · have := (hnames (k, n) (Std.HashMap.mem_toList_iff_getElem?_eq_some.mpr e)).1
    simp only at this
    rw [hf]
    exact this
  · have := (hnames ((f, x, y), n) (Std.HashMap.mem_toList_iff_getElem?_eq_some.mpr e)).2
    rw [Std.HashMap.contains_eq_isSome_getElem?] at this
    obtain ⟨i, hi⟩ := Option.isSome_iff_exists.mp this
    exact ⟨i, hi⟩

end Mettapedia.Validation.Micromath.StreamReplay
