module

public import Mettapedia.Validation.Micromath.StreamReplaySound
public import Std.Data.HashSet.Lemmas
public import Std.Data.HashMap.Lemmas

/-!
# Slicing keeps every proof that replays

`slice` keeps the instructions that the last result of a replayed proof
depends on and numbers the kept allocations consecutively. On a dump whose
facts mention only its constants, a proof that replays and ends in a fact over
those constants is sliced into a proof that replays to the same fact
(`slice_complete`).

* A replayed proof is in SSA form (`replay_ssa`): each result goes to the next
  slot, each allocation takes the next symbol, and each instruction reads only
  slots and symbols that exist before it.
* The backward pass over slots and the backward pass over symbols of `needed`
  give a set closed under dependencies (`needed_closed`): the writer of every
  slot a needed instruction reads is needed, and so is the allocation of every
  symbol it mentions.
* The forward renumbering is injective on the symbols that the kept
  instructions mention (`renamed_inj`), so the kernel's substitution guards
  decide the same way on renamed facts (`substitute1_rename`,
  `substitute2_rename`).
* Replaying the kept instructions follows the proof (`follows_all`): each kept
  result is the renamed original.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Validation.Micromath.StreamReplay

open Mettapedia.Languages.Micromath
open Mettapedia.Languages.Micromath.Flatten
open Mettapedia.Tools.Formats.Micromath

/-! ## The trace of a replayed proof -/

/-- `b` extends `a`. -/
def Extends (a b : Array Claim) : Prop := a.size ≤ b.size ∧ ∀ i (h : i < a.size), b[i]? = some a[i]

theorem Extends.refl (a : Array Claim) : Extends a a := ⟨le_refl _, fun i h => by simp [h]⟩

theorem Extends.trans {a b c : Array Claim} (h1 : Extends a b) (h2 : Extends b c) : Extends a c :=
  ⟨le_trans h1.1 h2.1, fun i h => by
    have e1 := h1.2 i h
    have := h1.1
    have hb : i < b.size := by omega
    rw [h2.2 i hb]
    rw [Array.getElem?_eq_getElem hb] at e1
    simpa using e1⟩

theorem Extends.push (a : Array Claim) (c : Claim) : Extends a (a.push c) :=
  ⟨by simp, fun i h => by simp [Array.getElem?_push, Nat.ne_of_lt h, h]⟩

theorem Extends.getD {a b : Array Claim} (h : Extends a b) {i : Nat} (hi : i < a.size) : b.getD i dummy = a.getD i dummy := by
  have e := h.2 i hi
  simp only [Array.getD, hi, dite_true]
  have := h.1
  have hb : i < b.size := by omega
  simp only [hb, dite_true]
  rw [Array.getElem?_eq_getElem hb] at e
  simpa using e

/-- An instruction of a proof that writes each result to the next slot: with
`sz` slots and the symbols up to `fr` allocated before it, it reads existing
slots only, and writes what the kernel writes, as `slots` records. -/
def SsaStep (slots : Array Claim) (sz fr : Nat) : Instr → Prop
  | .opaque s => s = fr + 1
  | .op (.define s f x y d) => s = fr + 1 ∧ f ≤ fr ∧ x ≤ fr ∧ y ≤ fr ∧ d = sz ∧ slots[d]? = some ⟨s, f, x, y⟩
  | .op (.proj1 x y d) => d = sz ∧ slots[d]? = some ⟨x, 0, x, y⟩
  | .op (.proj2 x y d) => d = sz ∧ slots[d]? = some ⟨y, 1, x, y⟩
  | .op (.refl a d) => d = sz ∧ slots[d]? = some ⟨a, a, 0, 1⟩
  | .op (.sub1 i j k l d) => i < sz ∧ j < sz ∧ k < sz ∧ l < sz ∧ d = sz ∧
      ∃ c, substitute1? (slots.getD i dummy) (slots.getD j dummy) (slots.getD k dummy) (slots.getD l dummy) = some c ∧
        slots[d]? = some c
  | .op (.sub2 i j k l d) => i < sz ∧ j < sz ∧ k < sz ∧ l < sz ∧ d = sz ∧
      ∃ c, substitute2? (slots.getD i dummy) (slots.getD j dummy) (slots.getD k dummy) (slots.getD l dummy) = some c ∧
        slots[d]? = some c

/-- The slot count and the frontier after an instruction. -/
def ssaNext (sz fr : Nat) : Instr → Nat × Nat
  | .opaque s => (sz, s)
  | .op (.define s _ _ _ _) => (sz + 1, s)
  | .op _ => (sz + 1, fr)

/-- Every instruction of a proof is an `SsaStep`. -/
def Ssa (slots : Array Claim) : Nat → Nat → List Instr → Prop
  | _, _, [] => True
  | sz, fr, ins :: rest => SsaStep slots sz fr ins ∧ Ssa slots (ssaNext sz fr ins).1 (ssaNext sz fr ins).2 rest

/-- The slot count and frontier after a proof. -/
def ssaEnd : Nat → Nat → List Instr → Nat × Nat
  | sz, fr, [] => (sz, fr)
  | sz, fr, ins :: rest => ssaEnd (ssaNext sz fr ins).1 (ssaNext sz fr ins).2 rest

theorem fact_eq_getD {n : Nat} {r : RState} (w : r.Wf n) (s : Nat) {final : Array Claim} (h : Extends r.slots final) :
    final.getD (r.read n s) dummy = r.fact n s := by
  rw [h.getD (RState.read_lt w s)]
  simp [RState.fact, Array.getD, RState.read_lt w s]

theorem push_ext (r : RState) (d : Nat) (c : Claim) (o : Op) : Extends r.slots (r.push d c o).slots := Extends.push _ _

theorem replayStep_ssa {n : Nat} {r r' : RState} {ins : Instr} (w : r.Wf n) (h : replayStep n r ins = .ok r') :
    ∃ o, r'.ops = r.ops.push o ∧ (∀ final, Extends r'.slots final → SsaStep final r.slots.size r.frontier o) ∧
      ssaNext r.slots.size r.frontier o = (r'.slots.size, r'.frontier) ∧ Extends r.slots r'.slots ∧
      r'.last = (if r'.slots.size = r.slots.size then r.last else some (r'.slots.size - 1)) := by
  have hlast : ∀ (d : Nat) (c : Claim) (o : Op), (r.push d c o).last =
      (if (r.push d c o).slots.size = r.slots.size then r.last else some ((r.push d c o).slots.size - 1)) := by
    intro d c o; simp [RState.push]
  have hput : ∀ (d : Nat) (c : Claim) (o : Op) (final : Array Claim), Extends (r.push d c o).slots final →
      final[r.slots.size]? = some c := by
    intro d c o final hf
    have := hf.2 r.slots.size (by simp [RState.push])
    simpa [RState.push] using this
  cases ins with
  | «opaque» s =>
    simp only [replayStep] at h
    split_ifs at h with hs
    cases h
    exact ⟨.opaque s, rfl, fun _ _ => hs, by simp [ssaNext], Extends.refl _, by simp⟩
  | op o =>
    cases o with
    | define s f x y d =>
      simp only [replayStep] at h
      split_ifs at h with hs hu
      cases h
      refine ⟨.op (.define s f x y r.slots.size), rfl, fun final hf => ⟨hs, hu.1, hu.2.1, hu.2.2, rfl, ?_⟩,
        by simp [ssaNext, RState.push], push_ext r d ⟨s, f, x, y⟩ (.define s f x y r.slots.size),
        by simp [RState.push]⟩
      exact hput d ⟨s, f, x, y⟩ (.define s f x y r.slots.size) final hf
    | proj1 x y d =>
      simp only [replayStep] at h
      cases h
      exact ⟨_, rfl, fun final hf => ⟨rfl, hput _ _ _ final hf⟩, by simp [ssaNext, RState.push],
        push_ext _ _ _ _, hlast _ _ _⟩
    | proj2 x y d =>
      simp only [replayStep] at h
      cases h
      exact ⟨_, rfl, fun final hf => ⟨rfl, hput _ _ _ final hf⟩, by simp [ssaNext, RState.push],
        push_ext _ _ _ _, hlast _ _ _⟩
    | refl a d =>
      simp only [replayStep] at h
      cases h
      exact ⟨_, rfl, fun final hf => ⟨rfl, hput _ _ _ final hf⟩, by simp [ssaNext, RState.push],
        push_ext _ _ _ _, hlast _ _ _⟩
    | sub1 i j k l d =>
      simp only [replayStep] at h
      split at h
      · rename_i c hc
        cases h
        refine ⟨_, rfl, fun final hf => ⟨RState.read_lt w i, RState.read_lt w j, RState.read_lt w k,
          RState.read_lt w l, rfl, c, ?_, hput _ _ _ final hf⟩, by simp [ssaNext, RState.push],
          push_ext _ _ _ _, hlast _ _ _⟩
        have hf' := (push_ext r d c _).trans hf
        rw [fact_eq_getD w i hf', fact_eq_getD w j hf', fact_eq_getD w k hf', fact_eq_getD w l hf']
        exact hc
      · cases h
    | sub2 i j k l d =>
      simp only [replayStep] at h
      split at h
      · rename_i c hc
        cases h
        refine ⟨_, rfl, fun final hf => ⟨RState.read_lt w i, RState.read_lt w j, RState.read_lt w k,
          RState.read_lt w l, rfl, c, ?_, hput _ _ _ final hf⟩, by simp [ssaNext, RState.push],
          push_ext _ _ _ _, hlast _ _ _⟩
        have hf' := (push_ext r d c _).trans hf
        rw [fact_eq_getD w i hf', fact_eq_getD w j hf', fact_eq_getD w k hf', fact_eq_getD w l hf']
        exact hc
      · cases h

theorem replay_ssa_fold {n : Nat} : ∀ (l : List Instr) {r r' : RState}, r.Wf n →
    l.foldlM (replayStep n) r = .ok r' →
    ∃ new : List Instr, r'.ops.toList = r.ops.toList ++ new ∧
      (∀ final, Extends r'.slots final → Ssa final r.slots.size r.frontier new) ∧
      ssaEnd r.slots.size r.frontier new = (r'.slots.size, r'.frontier) ∧ Extends r.slots r'.slots ∧
      r'.last = (if r'.slots.size = r.slots.size then r.last else some (r'.slots.size - 1))
  | [], r, r', w, h => by
    cases h
    exact ⟨[], by simp, fun _ _ => trivial, rfl, Extends.refl _, by simp⟩
  | ins :: l, r, r', w, h => by
    simp only [List.foldlM_cons] at h
    cases h1 : replayStep n r ins with
    | error e => rw [h1] at h; cases h
    | ok r1 =>
      rw [h1] at h
      obtain ⟨w1, -⟩ := replayStep_sound w h1
      obtain ⟨o, ho, hs, hn, he, hl⟩ := replayStep_ssa w h1
      obtain ⟨new, o', s', n', e', l'⟩ := replay_ssa_fold l w1 h
      refine ⟨o :: new, ?_, fun final hf => ⟨hs final (e'.trans hf), ?_⟩, ?_, he.trans e', ?_⟩
      · rw [o', ho]; simp
      · rw [hn]; exact s' final hf
      · simp only [ssaEnd]; rw [hn]; exact n'
      · rw [l', hl]
        have a1 := he.1
        have a2 := e'.1
        by_cases c1 : r'.slots.size = r1.slots.size
        · rw [ite_eq_left c1]
          by_cases c2 : r1.slots.size = r.slots.size
          · rw [ite_eq_left c2, ite_eq_left (c1.trans c2)]
          · rw [ite_eq_right c2, ite_eq_right (fun e => c2 (c1.symm.trans e)), c1]
        · rw [ite_eq_right c1, ite_eq_right (by omega)]

theorem replay_ssa {dump : Dump} {ops : Array Instr} {r : RState} (h : replayState dump ops = .ok r) :
    Ssa r.slots (dump.theorems.size + 1) dump.lastConst r.ops.toList ∧
    ssaEnd (dump.theorems.size + 1) dump.lastConst r.ops.toList = (r.slots.size, r.frontier) ∧
    Extends (dump.theorems.push dummy) r.slots ∧
    r.last = (if r.slots.size = dump.theorems.size + 1 then none else some (r.slots.size - 1)) := by
  obtain ⟨new, o, s, n, e, l⟩ := replay_ssa_fold ops.toList (start_wf dump) (by rw [Array.foldlM_toList]; exact h)
  have hops : r.ops.toList = new := by simpa [RState.start] using o
  simp only [RState.start, Array.size_push] at s n e l
  rw [hops]
  exact ⟨s r.slots (Extends.refl _), n, e, l⟩

/-! ## The structure of a trace -/

theorem ssaEnd_append : ∀ (l1 l2 : List Instr) (sz fr : Nat),
    ssaEnd sz fr (l1 ++ l2) = ssaEnd (ssaEnd sz fr l1).1 (ssaEnd sz fr l1).2 l2
  | [], _, _, _ => rfl
  | ins :: l1, l2, sz, fr => by
    simp only [List.cons_append, ssaEnd]
    exact ssaEnd_append l1 l2 _ _

theorem ssa_append (slots : Array Claim) : ∀ (l1 l2 : List Instr) (sz fr : Nat),
    Ssa slots sz fr (l1 ++ l2) ↔ Ssa slots sz fr l1 ∧ Ssa slots (ssaEnd sz fr l1).1 (ssaEnd sz fr l1).2 l2
  | [], _, _, _ => by simp [Ssa, ssaEnd]
  | ins :: l1, l2, sz, fr => by
    simp only [List.cons_append, Ssa, ssaEnd]
    rw [ssa_append slots l1 l2]
    exact and_assoc.symm

section Trace
variable (ops : Array Instr) (slots : Array Claim) (n c0 : Nat)

/-- The slot count and frontier before instruction `k`. -/
def before (k : Nat) : Nat × Nat := ssaEnd (n + 1) c0 (ops.toList.take k)

theorem before_zero : before ops n c0 0 = (n + 1, c0) := by simp [before, ssaEnd]

theorem before_succ {k : Nat} (hk : k < ops.size) :
    before ops n c0 (k + 1) = ssaNext (before ops n c0 k).1 (before ops n c0 k).2 ops[k] := by
  have e : ops.toList.take (k + 1) = ops.toList.take k ++ [ops[k]] := by
    rw [List.take_add_one, List.getElem?_eq_getElem (by simpa using hk)]
    simp
  simp only [before, e, ssaEnd_append]
  rfl

theorem step_of_ssa (h : Ssa slots (n + 1) c0 ops.toList) {k : Nat} (hk : k < ops.size) :
    SsaStep slots (before ops n c0 k).1 (before ops n c0 k).2 ops[k] := by
  have e : ops.toList = ops.toList.take k ++ ops[k] :: ops.toList.drop (k + 1) := by
    conv_lhs => rw [← List.take_append_drop k ops.toList]
    rw [List.drop_eq_getElem_cons (by simpa using hk)]
    simp
  rw [e, ssa_append slots] at h
  exact h.2.1

/-- What an instruction does to the slot count and the frontier. -/
theorem ssaNext_fst (sz fr : Nat) (ins : Instr) :
    (ssaNext sz fr ins).1 = if (instrDest ins).isSome then sz + 1 else sz := by
  cases ins with
  | «opaque» s => rfl
  | op o => cases o <;> rfl

theorem ssaNext_snd (sz fr : Nat) (ins : Instr) :
    (ssaNext sz fr ins).2 = (instrAlloc ins).getD fr := by
  cases ins with
  | «opaque» s => rfl
  | op o => cases o <;> rfl

variable {ops slots n c0} (h : Ssa slots (n + 1) c0 ops.toList)
include h

theorem dest_before {k : Nat} (hk : k < ops.size) {d : Nat} (hd : instrDest ops[k] = some d) :
    d = (before ops n c0 k).1 := by
  have := step_of_ssa ops slots n c0 h hk
  revert hd this
  cases ops[k] with
  | «opaque» s => intro hd; cases hd
  | op o =>
    cases o <;> intro hd hs <;> simp only [instrDest, Option.some.injEq] at hd <;> subst hd <;>
      simp only [SsaStep] at hs <;> omega

theorem alloc_before {k : Nat} (hk : k < ops.size) {s : Nat} (hs : instrAlloc ops[k] = some s) :
    s = (before ops n c0 k).2 + 1 := by
  have := step_of_ssa ops slots n c0 h hk
  revert hs this
  cases ops[k] with
  | «opaque» t => intro hs ht; simp only [instrAlloc, Option.some.injEq] at hs; subst hs; exact ht
  | op o =>
    cases o <;> intro hs ht <;> simp only [instrAlloc, Option.some.injEq, reduceCtorEq] at hs
    subst hs; exact ht.1

omit h in
theorem before_succ_fst {k : Nat} (hk : k < ops.size) :
    (before ops n c0 (k + 1)).1 = if (instrDest ops[k]).isSome then (before ops n c0 k).1 + 1 else (before ops n c0 k).1 := by
  rw [before_succ ops n c0 hk, ssaNext_fst]

omit h in
theorem before_succ_snd {k : Nat} (hk : k < ops.size) :
    (before ops n c0 (k + 1)).2 = (instrAlloc ops[k]).getD (before ops n c0 k).2 := by
  rw [before_succ ops n c0 hk, ssaNext_snd]

theorem before_le_succ {k : Nat} (hk : k < ops.size) :
    (before ops n c0 k).1 ≤ (before ops n c0 (k + 1)).1 ∧ (before ops n c0 k).2 ≤ (before ops n c0 (k + 1)).2 := by
  rw [before_succ_fst hk, before_succ_snd hk]
  refine ⟨by split <;> omega, ?_⟩
  cases ha : instrAlloc ops[k] with
  | none => simp
  | some s => have := alloc_before h hk ha; simp; omega

theorem before_mono {j k : Nat} (hjk : j ≤ k) (hk : k ≤ ops.size) :
    (before ops n c0 j).1 ≤ (before ops n c0 k).1 ∧ (before ops n c0 j).2 ≤ (before ops n c0 k).2 := by
  induction k with
  | zero => have : j = 0 := by omega
            subst this; exact ⟨le_refl _, le_refl _⟩
  | succ k ih =>
    by_cases e : j = k + 1
    · subst e; exact ⟨le_refl _, le_refl _⟩
    · have := ih (by omega) (by omega)
      have := before_le_succ h (k := k) (by omega)
      omega

/-- A slot written before `k` lies below the slot count at `k`. -/
theorem dest_lt {j k : Nat} (hjk : j < k) (hk : k ≤ ops.size) {d : Nat}
    (hd : instrDest ops[j] = some d) : d < (before ops n c0 k).1 := by
  have e := dest_before h (by omega) hd
  have s := before_succ_fst (ops := ops) (n := n) (c0 := c0) (k := j) (by omega)
  rw [hd] at s
  simp only [Option.isSome_some, ite_true] at s
  have := (before_mono h (j := j + 1) (k := k) (by omega) hk).1
  omega

/-- A symbol allocated before `k` lies at or below the frontier at `k`. -/
theorem alloc_le {j k : Nat} (hjk : j < k) (hk : k ≤ ops.size) {s : Nat}
    (hs : instrAlloc ops[j] = some s) : s ≤ (before ops n c0 k).2 := by
  have s1 := before_succ_snd (ops := ops) (n := n) (c0 := c0) (k := j) (by omega)
  rw [hs] at s1
  simp only [Option.getD_some] at s1
  have := (before_mono h (j := j + 1) (k := k) (by omega) hk).2
  omega

theorem dest_unique {j k : Nat} (hj : j < ops.size) (hk : k < ops.size) {d : Nat}
    (h1 : instrDest ops[j] = some d) (h2 : instrDest ops[k] = some d) : j = k := by
  by_contra ne
  rcases Nat.lt_or_gt_of_ne ne with lt | lt
  · have := dest_lt h lt (by omega) h1; have := dest_before h hk h2; omega
  · have := dest_lt h lt (by omega) h2; have := dest_before h hj h1; omega

theorem alloc_unique {j k : Nat} (hj : j < ops.size) (hk : k < ops.size) {s : Nat}
    (h1 : instrAlloc ops[j] = some s) (h2 : instrAlloc ops[k] = some s) : j = k := by
  by_contra ne
  rcases Nat.lt_or_gt_of_ne ne with lt | lt
  · have := alloc_le h lt (by omega) h1; have := alloc_before h hk h2; omega
  · have := alloc_le h lt (by omega) h2; have := alloc_before h hj h1; omega

/-- Every slot from `n + 1` below the slot count at `k` is written before `k`. -/
theorem dest_cover : ∀ {k : Nat} (hk : k ≤ ops.size) (d : Nat), n + 1 ≤ d → d < (before ops n c0 k).1 →
    ∃ j, ∃ hj : j < k, instrDest ops[j] = some d
  | 0, _, d, h1, h2 => by rw [before_zero] at h2; omega
  | k + 1, hk, d, h1, h2 => by
    rw [before_succ_fst (ops := ops) (n := n) (c0 := c0) (k := k) (by omega)] at h2
    by_cases e : d = (before ops n c0 k).1
    · subst e
      split at h2
      · rename_i hs
        obtain ⟨d', hd'⟩ := Option.isSome_iff_exists.mp hs
        exact ⟨k, by omega, by rw [hd', dest_before h (by omega) hd']⟩
      · omega
    · obtain ⟨j, hj, hd⟩ := dest_cover (k := k) (by omega) d h1 (by split at h2 <;> omega)
      exact ⟨j, by omega, hd⟩

/-- Every symbol above `c0` up to the frontier at `k` is allocated before `k`. -/
theorem alloc_cover : ∀ {k : Nat} (hk : k ≤ ops.size) (s : Nat), c0 < s → s ≤ (before ops n c0 k).2 →
    ∃ j, ∃ hj : j < k, instrAlloc ops[j] = some s
  | 0, _, s, h1, h2 => by rw [before_zero] at h2; simp at h2; omega
  | k + 1, hk, s, h1, h2 => by
    rw [before_succ_snd (ops := ops) (n := n) (c0 := c0) (k := k) (by omega)] at h2
    cases ha : instrAlloc ops[k] with
    | none =>
      rw [ha] at h2
      obtain ⟨j, hj, e⟩ := alloc_cover (k := k) (by omega) s h1 (by simpa using h2)
      exact ⟨j, by omega, e⟩
    | some t =>
      rw [ha] at h2
      simp only [Option.getD_some] at h2
      have et := alloc_before h (by omega) ha
      by_cases e : s = t
      · subst e; exact ⟨k, by omega, ha⟩
      · obtain ⟨j, hj, e⟩ := alloc_cover (k := k) (by omega) s h1 (by omega)
        exact ⟨j, by omega, e⟩

end Trace

/-! ## The needed instructions are closed under dependencies -/

theorem mem_insertAll : ∀ (l : List Nat) (S : Std.HashSet Nat) (x : Nat), x ∈ insertAll S l ↔ x ∈ S ∨ x ∈ l
  | [], S, x => by simp [insertAll]
  | a :: l, S, x => by
    have e : insertAll S (a :: l) = insertAll (S.insert a) l := rfl
    rw [e, mem_insertAll l, Std.HashSet.mem_insert, List.mem_cons]
    simp only [beq_iff_eq]
    constructor
    · rintro ((h | h) | h)
      · exact Or.inr (Or.inl h.symm)
      · exact Or.inl h
      · exact Or.inr (Or.inr h)
    · rintro (h | h | h)
      · exact Or.inl (Or.inr h)
      · exact Or.inl (Or.inl h.symm)
      · exact Or.inr h

theorem mem_foldl_writers (W : Std.HashMap Nat Nat) : ∀ (l : List Nat) (S : Std.HashSet Nat) (x : Nat),
    x ∈ l.foldl (markWriter W) S ↔ x ∈ S ∨ ∃ src ∈ l, W[src]? = some x
  | [], S, x => by simp
  | a :: l, S, x => by
    simp only [List.foldl_cons, List.mem_cons, exists_eq_or_imp]
    rw [mem_foldl_writers W l]
    cases hw : W[a]? with
    | none => simp [markWriter, hw]
    | some j =>
      simp only [markWriter, hw, Std.HashSet.mem_insert, beq_iff_eq, Option.some.injEq]
      constructor
      · rintro ((h | h) | h)
        · exact Or.inr (Or.inl h)
        · exact Or.inl h
        · exact Or.inr (Or.inr h)
      · rintro (h | h | h)
        · exact Or.inl (Or.inr h)
        · exact Or.inl (Or.inl h)
        · exact Or.inr h

theorem writers_get (ops : Array Instr) : ∀ (l : List Nat) (m : Std.HashMap Nat Nat), (∀ i ∈ l, i < ops.size) →
    ∀ d j, (l.foldl (noteWriter ops) m)[d]? = some j →
      m[d]? = some j ∨ (j ∈ l ∧ ∃ hj : j < ops.size, instrDest ops[j] = some d)
  | [], m, _, d, j, h => Or.inl h
  | a :: l, m, hl, d, j, h => by
    simp only [List.foldl_cons] at h
    rcases writers_get ops l _ (fun i hi => hl i (List.mem_cons_of_mem _ hi)) d j h with h | h
    · have ha := hl a List.mem_cons_self
      unfold noteWriter at h
      rw [getElem!_pos ops a ha] at h
      cases hd : instrDest ops[a] with
      | none => rw [hd] at h; exact Or.inl h
      | some d' =>
        rw [hd, Std.HashMap.getElem?_insert] at h
        split at h
        · rename_i e
          simp only [beq_iff_eq] at e
          cases h
          exact Or.inr ⟨List.mem_cons_self, ha, e ▸ hd⟩
        · exact Or.inl h
    · exact Or.inr ⟨List.mem_cons_of_mem _ h.1, h.2⟩

theorem writers_isSome (ops : Array Instr) : ∀ (l : List Nat) (m : Std.HashMap Nat Nat), (∀ i ∈ l, i < ops.size) →
    ∀ d, (m[d]?.isSome ∨ ∃ j ∈ l, ∃ hj : j < ops.size, instrDest ops[j] = some d) →
      ((l.foldl (noteWriter ops) m)[d]?).isSome
  | [], m, _, d, h => by
    rcases h with h | ⟨j, hj, _⟩
    · exact h
    · cases hj
  | a :: l, m, hl, d, h => by
    simp only [List.foldl_cons]
    apply writers_isSome ops l _ (fun i hi => hl i (List.mem_cons_of_mem _ hi)) d
    have ha := hl a List.mem_cons_self
    unfold noteWriter
    rw [getElem!_pos ops a ha]
    rcases h with h | ⟨j, hj, hjs, hd⟩
    · left
      cases instrDest ops[a] with
      | none => exact h
      | some d' => rw [Std.HashMap.getElem?_insert]; split <;> simp [h]
    · rcases List.mem_cons.mp hj with rfl | hj
      · left; rw [hd, Std.HashMap.getElem?_insert_self]; rfl
      · right; exact ⟨j, hj, hjs, hd⟩

theorem writers_sound {ops : Array Instr} {d j : Nat} (h : (writers ops)[d]? = some j) :
    ∃ hj : j < ops.size, instrDest ops[j] = some d := by
  rcases writers_get ops (List.range ops.size) {} (fun _ hi => List.mem_range.mp hi) d j h with h | h
  · simp at h
  · exact h.2

theorem writers_complete {ops : Array Instr} {d j : Nat} (hj : j < ops.size) (hd : instrDest ops[j] = some d) :
    ∃ j', (writers ops)[d]? = some j' :=
  Option.isSome_iff_exists.mp (writers_isSome ops (List.range ops.size) {} (fun _ hi => List.mem_range.mp hi) d
    (Or.inr ⟨j, List.mem_range.mpr hj, hj, hd⟩))

theorem foldr_range'_succ {β : Type} (f : Nat → β → β) (b : β) {k m : Nat} (hk : k < m) :
    (List.range' k (m - k)).foldr f b = f k ((List.range' (k + 1) (m - (k + 1))).foldr f b) := by
  have e : m - k = (m - (k + 1)) + 1 := by omega
  rw [e, List.range'_succ]
  rfl

theorem foldr_range'_end {β : Type} (f : Nat → β → β) (b : β) (m : Nat) :
    (List.range' m (m - m)).foldr f b = b := by simp

section Live
variable {ops : Array Instr} {slots : Array Claim} {n c0 : Nat} (h : Ssa slots (n + 1) c0 ops.toList)
include h

/-- The slots an instruction reads exist before it. -/
theorem src_lt_before {k : Nat} (hk : k < ops.size) {src : Nat} (hsrc : src ∈ (instrUses ops[k]).2) :
    src < (before ops n c0 k).1 := by
  have hs := step_of_ssa ops slots n c0 h hk
  revert hsrc hs
  cases ops[k] with
  | «opaque» s => intro hsrc; simp [instrUses] at hsrc
  | op o =>
    cases o <;> intro hsrc hs <;> simp only [instrUses, List.not_mem_nil, List.mem_cons] at hsrc
    all_goals
      simp only [SsaStep] at hs
      rcases hsrc with rfl | rfl | rfl | rfl | hsrc
      · exact hs.1
      · exact hs.2.1
      · exact hs.2.2.1
      · exact hs.2.2.2.1
      · simp at hsrc

/-- A slot an instruction reads was written before it. -/
theorem src_writer_lt {k : Nat} (hk : k < ops.size) {src : Nat} (hsrc : src ∈ (instrUses ops[k]).2)
    {j : Nat} (hj : j < ops.size) (hd : instrDest ops[j] = some src) : j < k := by
  have hlt := src_lt_before h hk hsrc
  have e := dest_before h hj hd
  by_contra hlt'
  have := (before_mono h (j := k) (k := j) (by omega) (by omega)).1
  omega

/-- The symbols a definition uses were allocated before it. -/
theorem operand_alloc_lt {k : Nat} (hk : k < ops.size) {s : Nat} (hs : instrAlloc ops[k] = some s)
    {f : Nat} (hf : f ∈ (instrUses ops[k]).1) {a : Nat} (ha : a < ops.size) (hfa : instrAlloc ops[a] = some f) :
    a < k := by
  have st := step_of_ssa ops slots n c0 h hk
  have hle : f ≤ (before ops n c0 k).2 := by
    revert hs hf st
    cases ops[k] with
    | «opaque» t => intro _ hf; simp [instrUses] at hf
    | op o =>
      cases o <;> intro hs hf st <;> simp only [instrAlloc, reduceCtorEq] at hs
      simp only [instrUses, List.mem_cons, List.not_mem_nil, or_false] at hf
      simp only [SsaStep] at st
      rcases hf with rfl | rfl | rfl
      · exact st.2.1
      · exact st.2.2.1
      · exact st.2.2.2.1
  have e := alloc_before h ha hfa
  by_contra hlt'
  have := (before_mono h (j := k) (k := a) (by omega) (by omega)).2
  omega

/-- The symbols of an allocation's fact are its own and those it uses. -/
theorem syms_of_alloc {k : Nat} (hk : k < ops.size) {s : Nat} (hs : instrAlloc ops[k] = some s) :
    ∀ t ∈ instrSyms slots ops[k], t = s ∨ t ∈ (instrUses ops[k]).1 := by
  have st := step_of_ssa ops slots n c0 h hk
  revert hs st
  cases ops[k] with
  | «opaque» t => intro _ _ x hx; simp [instrSyms, instrUses, instrDest] at hx
  | op o =>
    cases o <;> intro hs st <;> simp only [instrAlloc, reduceCtorEq, Option.some.injEq] at hs
    subst hs
    intro t ht
    simp only [SsaStep] at st
    simp only [instrSyms, instrUses, instrDest, st.2.2.2.2.2, List.mem_append, List.mem_cons,
      List.not_mem_nil, or_false] at ht ⊢
    rcases ht with ht | ht
    · exact Or.inr ht
    · rcases ht with ht | ht | ht | ht
      · exact Or.inl ht
      · exact Or.inr (Or.inl ht)
      · exact Or.inr (Or.inr (Or.inl ht))
      · exact Or.inr (Or.inr (Or.inr ht))

end Live

section Passes
variable (ops : Array Instr) (slots : Array Claim) (last : Nat)

/-- The pass over slots, after the instructions from `k` on. -/
def slotPass (k : Nat) : Std.HashSet Nat × Std.HashSet Nat :=
  (List.range' k (ops.size - k)).foldr (liveSlotStep ops slots (writers ops)) ({last}, {})

/-- The pass over symbols, after the instructions from `k` on. -/
def symbolPass (k : Nat) : Std.HashSet Nat × Std.HashSet Nat :=
  (List.range' k (ops.size - k)).foldr (liveSymStep ops) (slotPass ops slots last 0)

theorem needed_eq : needed ops slots last = (symbolPass ops slots last 0).1 := by
  simp [needed, symbolPass, slotPass, List.range_eq_range']

theorem slotPass_succ {k : Nat} (hk : k < ops.size) :
    slotPass ops slots last k = liveSlotStep ops slots (writers ops) k (slotPass ops slots last (k + 1)) :=
  foldr_range'_succ _ _ hk

theorem symbolPass_succ {k : Nat} (hk : k < ops.size) :
    symbolPass ops slots last k = liveSymStep ops k (symbolPass ops slots last (k + 1)) :=
  foldr_range'_succ _ _ hk

theorem slotPass_end : slotPass ops slots last ops.size = ({last}, {}) := foldr_range'_end _ _ _

theorem symbolPass_end : symbolPass ops slots last ops.size = slotPass ops slots last 0 := foldr_range'_end _ _ _

theorem mem_slotStep_fst (W : Std.HashMap Nat Nat) (k : Nat) (st : Std.HashSet Nat × Std.HashSet Nat) (x : Nat) :
    x ∈ (liveSlotStep ops slots W k st).1 ↔ x ∈ st.1 ∨ (k ∈ st.1 ∧ ∃ src ∈ (instrUses ops[k]!).2, W[src]? = some x) := by
  unfold liveSlotStep
  split
  · rename_i hk
    rw [mem_foldl_writers]
    constructor
    · rintro (h | h)
      · exact Or.inl h
      · exact Or.inr ⟨hk, h⟩
    · rintro (h | h)
      · exact Or.inl h
      · exact Or.inr h.2
  · rename_i hk
    constructor
    · exact Or.inl
    · rintro (h | h)
      · exact h
      · exact absurd h.1 hk

theorem mem_slotStep_snd (W : Std.HashMap Nat Nat) (k : Nat) (st : Std.HashSet Nat × Std.HashSet Nat) (x : Nat) :
    x ∈ (liveSlotStep ops slots W k st).2 ↔ x ∈ st.2 ∨ (k ∈ st.1 ∧ x ∈ instrSyms slots ops[k]!) := by
  unfold liveSlotStep
  split
  · rename_i hk
    rw [mem_insertAll]
    constructor
    · rintro (h | h)
      · exact Or.inl h
      · exact Or.inr ⟨hk, h⟩
    · rintro (h | h)
      · exact Or.inl h
      · exact Or.inr h.2
  · rename_i hk
    constructor
    · exact Or.inl
    · rintro (h | h)
      · exact h
      · exact absurd h.1 hk

theorem mem_symStep_fst (k : Nat) (st : Std.HashSet Nat × Std.HashSet Nat) (x : Nat) :
    x ∈ (liveSymStep ops k st).1 ↔ x ∈ st.1 ∨ (x = k ∧ ∃ s, instrAlloc ops[k]! = some s ∧ s ∈ st.2) := by
  unfold liveSymStep
  split
  · rename_i s hs
    split
    · rename_i hm
      simp only [Std.HashSet.mem_insert, beq_iff_eq]
      constructor
      · rintro (h | h)
        · exact Or.inr ⟨h.symm, s, hs, hm⟩
        · exact Or.inl h
      · rintro (h | ⟨h, _⟩)
        · exact Or.inr h
        · exact Or.inl h.symm
    · rename_i hm
      constructor
      · exact Or.inl
      · rintro (h | ⟨_, t, ht, hm'⟩)
        · exact h
        · obtain rfl : t = s := Option.some.inj (ht.symm.trans hs)
          exact absurd hm' hm
  · rename_i hs
    constructor
    · exact Or.inl
    · rintro (h | ⟨_, t, ht, _⟩)
      · exact h
      · exact absurd (ht.symm.trans hs) (by simp)

theorem mem_symStep_snd (k : Nat) (st : Std.HashSet Nat × Std.HashSet Nat) (x : Nat) :
    x ∈ (liveSymStep ops k st).2 ↔ x ∈ st.2 ∨ ((∃ s, instrAlloc ops[k]! = some s ∧ s ∈ st.2) ∧
      x ∈ (instrUses ops[k]!).1) := by
  unfold liveSymStep
  split
  · rename_i s hs
    split
    · rename_i hm
      rw [mem_insertAll]
      constructor
      · rintro (h | h)
        · exact Or.inl h
        · exact Or.inr ⟨⟨s, hs, hm⟩, h⟩
      · rintro (h | h)
        · exact Or.inl h
        · exact Or.inr h.2
    · rename_i hm
      constructor
      · exact Or.inl
      · rintro (h | ⟨⟨t, ht, hm'⟩, _⟩)
        · exact h
        · obtain rfl : t = s := Option.some.inj (ht.symm.trans hs)
          exact absurd hm' hm
  · rename_i hs
    constructor
    · exact Or.inl
    · rintro (h | ⟨⟨t, ht, _⟩, _⟩)
      · exact h
      · exact absurd (ht.symm.trans hs) (by simp)

theorem slotPass_mono : ∀ {k j : Nat}, k ≤ j → j ≤ ops.size →
    (∀ x, x ∈ (slotPass ops slots last j).1 → x ∈ (slotPass ops slots last k).1) ∧
    (∀ x, x ∈ (slotPass ops slots last j).2 → x ∈ (slotPass ops slots last k).2)
  | k, j, hkj, hj => by
    induction h : j - k generalizing k with
    | zero => have : k = j := by omega
              subst this; exact ⟨fun _ h => h, fun _ h => h⟩
    | succ d ih =>
      have ⟨i1, i2⟩ := ih (k := k + 1) (by omega) (by omega)
      rw [slotPass_succ ops slots last (k := k) (by omega)]
      exact ⟨fun x hx => (mem_slotStep_fst ops slots _ _ _ x).mpr (Or.inl (i1 x hx)),
        fun x hx => (mem_slotStep_snd ops slots _ _ _ x).mpr (Or.inl (i2 x hx))⟩

theorem symbolPass_mono : ∀ {k j : Nat}, k ≤ j → j ≤ ops.size →
    (∀ x, x ∈ (symbolPass ops slots last j).1 → x ∈ (symbolPass ops slots last k).1) ∧
    (∀ x, x ∈ (symbolPass ops slots last j).2 → x ∈ (symbolPass ops slots last k).2)
  | k, j, hkj, hj => by
    induction h : j - k generalizing k with
    | zero => have : k = j := by omega
              subst this; exact ⟨fun _ h => h, fun _ h => h⟩
    | succ d ih =>
      have ⟨i1, i2⟩ := ih (k := k + 1) (by omega) (by omega)
      rw [symbolPass_succ ops slots last (k := k) (by omega)]
      exact ⟨fun x hx => (mem_symStep_fst ops _ _ x).mpr (Or.inl (i1 x hx)),
        fun x hx => (mem_symStep_snd ops _ _ x).mpr (Or.inl (i2 x hx))⟩

theorem slotPass_lt (hlast : last < ops.size) : ∀ k, k ≤ ops.size → ∀ x ∈ (slotPass ops slots last k).1, x < ops.size
  | k, hk => by
    induction h : ops.size - k generalizing k with
    | zero =>
      have : k = ops.size := by omega
      subst this
      rw [slotPass_end]
      intro x hx
      simp only [Std.HashSet.singleton_eq_insert, Std.HashSet.mem_insert, beq_iff_eq,
        Std.HashSet.not_mem_empty, or_false] at hx
      omega
    | succ d ih =>
      intro x hx
      rw [slotPass_succ ops slots last (k := k) (by omega), mem_slotStep_fst] at hx
      rcases hx with hx | ⟨_, src, _, hw⟩
      · exact ih (k + 1) (by omega) (by omega) x hx
      · exact (writers_sound hw).1

end Passes

theorem uses_of_alloc {ins : Instr} {s : Nat} (hs : instrAlloc ins = some s) : (instrUses ins).2 = [] := by
  cases ins with
  | «opaque» t => rfl
  | op o => cases o <;> simp_all [instrAlloc, instrUses]

section Closure
variable {ops : Array Instr} {slots : Array Claim} {n c0 : Nat} (last : Nat) (h : Ssa slots (n + 1) c0 ops.toList)
include h

/-- A mark the slot pass adds at instruction `k` is an earlier instruction. -/
theorem slotPass_new {k : Nat} (hk : k < ops.size) {x : Nat} (hx : x ∈ (slotPass ops slots last k).1)
    (hx' : x ∉ (slotPass ops slots last (k + 1)).1) : x < k := by
  rw [slotPass_succ ops slots last hk, mem_slotStep_fst] at hx
  rcases hx with hx | ⟨_, src, hsrc, hw⟩
  · exact absurd hx hx'
  · obtain ⟨hj, hd⟩ := writers_sound hw
    rw [getElem!_pos ops k hk] at hsrc
    exact src_writer_lt h hk hsrc hj hd

theorem slotPass_early : ∀ {k j : Nat}, k ≤ j → j ≤ ops.size → ∀ x, x ∈ (slotPass ops slots last k).1 →
    x ∉ (slotPass ops slots last j).1 → x + 1 < j
  | k, j, hkj, hj, x, hx, hx' => by
    induction hd : j - k generalizing k with
    | zero => have : k = j := by omega
              subst this; exact absurd hx hx'
    | succ d ih =>
      by_cases hm : x ∈ (slotPass ops slots last (k + 1)).1
      · exact ih (k := k + 1) (by omega) hm (by omega)
      · have := slotPass_new last h (k := k) (by omega) hx hm
        omega

theorem slotPass_closed {x : Nat} (hx : x ∈ (slotPass ops slots last 0).1) (hxs : x < ops.size) :
    (∀ src ∈ (instrUses ops[x]).2, ∀ j, (writers ops)[src]? = some j → j ∈ (slotPass ops slots last 0).1) ∧
    (∀ t ∈ instrSyms slots ops[x], t ∈ (slotPass ops slots last 0).2) := by
  have hx1 : x ∈ (slotPass ops slots last (x + 1)).1 := by
    by_contra hn
    have := slotPass_early last h (k := 0) (j := x + 1) (by omega) (by omega) x hx hn
    omega
  have ⟨m1, m2⟩ := slotPass_mono ops slots last (k := 0) (j := x) (by omega) (by omega)
  refine ⟨fun src hsrc j hw => m1 j ?_, fun t ht => m2 t ?_⟩
  · rw [slotPass_succ ops slots last hxs, mem_slotStep_fst]
    exact Or.inr ⟨hx1, src, by rw [getElem!_pos ops x hxs]; exact hsrc, hw⟩
  · rw [slotPass_succ ops slots last hxs, mem_slotStep_snd]
    exact Or.inr ⟨hx1, by rw [getElem!_pos ops x hxs]; exact ht⟩

/-- A symbol the symbol pass adds at instruction `k` is allocated before `k`. -/
theorem symbolPass_new {k : Nat} (hk : k < ops.size) {t : Nat} (ht : t ∈ (symbolPass ops slots last k).2)
    (ht' : t ∉ (symbolPass ops slots last (k + 1)).2) {a : Nat} (ha : a < ops.size)
    (hta : instrAlloc ops[a] = some t) : a < k := by
  rw [symbolPass_succ ops slots last hk, mem_symStep_snd] at ht
  rcases ht with ht | ⟨⟨s, hs, _⟩, hu⟩
  · exact absurd ht ht'
  · rw [getElem!_pos ops k hk] at hs hu
    exact operand_alloc_lt h hk hs hu ha hta

theorem symbolPass_early : ∀ {k j : Nat}, k ≤ j → j ≤ ops.size → ∀ t, t ∈ (symbolPass ops slots last k).2 →
    t ∉ (symbolPass ops slots last j).2 → ∀ a (ha : a < ops.size), instrAlloc ops[a] = some t → a + 1 < j
  | k, j, hkj, hj, t, ht, ht', a, ha, hta => by
    induction hd : j - k generalizing k with
    | zero => have : k = j := by omega
              subst this; exact absurd ht ht'
    | succ d ih =>
      by_cases hm : t ∈ (symbolPass ops slots last (k + 1)).2
      · exact ih (k := k + 1) (by omega) hm (by omega)
      · have := symbolPass_new last h (k := k) (by omega) ht hm ha hta
        omega

theorem symbolPass_alloc {t : Nat} (ht : t ∈ (symbolPass ops slots last 0).2) {a : Nat} (ha : a < ops.size)
    (hta : instrAlloc ops[a] = some t) : a ∈ (symbolPass ops slots last 0).1 := by
  have ht1 : t ∈ (symbolPass ops slots last (a + 1)).2 := by
    by_contra hn
    have := symbolPass_early last h (k := 0) (j := a + 1) (by omega) (by omega) t ht hn a ha hta
    omega
  have ⟨m1, _⟩ := symbolPass_mono ops slots last (k := 0) (j := a) (by omega) (by omega)
  apply m1
  rw [symbolPass_succ ops slots last ha, mem_symStep_fst]
  exact Or.inr ⟨rfl, t, by rw [getElem!_pos ops a ha]; exact hta, ht1⟩

omit h in
theorem symbolPass_marks : ∀ k, k ≤ ops.size → ∀ x ∈ (symbolPass ops slots last k).1,
    x ∈ (slotPass ops slots last 0).1 ∨ (∃ hxs : x < ops.size, ∃ s, instrAlloc ops[x] = some s ∧
      s ∈ (symbolPass ops slots last 0).2 ∧ ∀ f ∈ (instrUses ops[x]).1, f ∈ (symbolPass ops slots last 0).2)
  | k, hk => by
    induction hd : ops.size - k generalizing k with
    | zero =>
      have : k = ops.size := by omega
      subst this
      rw [symbolPass_end]
      exact fun x hx => Or.inl hx
    | succ d ih =>
      intro x hx
      have hks : k < ops.size := by omega
      rw [symbolPass_succ ops slots last hks, mem_symStep_fst] at hx
      rcases hx with hx | ⟨rfl, s, hs, hm⟩
      · exact ih (k + 1) (by omega) (by omega) x hx
      · right
        have ⟨_, m2⟩ := symbolPass_mono ops slots last (k := 0) (j := x) (by omega) (by omega)
        have ⟨_, m2'⟩ := symbolPass_mono ops slots last (k := 0) (j := x + 1) (by omega) (by omega)
        refine ⟨hks, s, by rw [← getElem!_pos ops x hks]; exact hs, m2' s hm, fun f hf => m2 f ?_⟩
        rw [symbolPass_succ ops slots last hks, mem_symStep_snd]
        exact Or.inr ⟨⟨s, hs, hm⟩, by rw [getElem!_pos ops x hks]; exact hf⟩

/-- The needed instructions contain the last result's, and are closed: the
writer of every slot a needed instruction reads is needed, and so is the
allocation of every symbol it mentions. -/
theorem needed_closed (hlast : last < ops.size) :
    last ∈ needed ops slots last ∧ (∀ x ∈ needed ops slots last, x < ops.size) ∧
    (∀ x ∈ needed ops slots last, ∀ (hx : x < ops.size), ∀ src ∈ (instrUses ops[x]).2, ∀ j (hj : j < ops.size),
      instrDest ops[j] = some src → j ∈ needed ops slots last) ∧
    (∀ x ∈ needed ops slots last, ∀ (hx : x < ops.size), ∀ t ∈ instrSyms slots ops[x], ∀ a (ha : a < ops.size),
      instrAlloc ops[a] = some t → a ∈ needed ops slots last) := by
  rw [needed_eq]
  have ⟨inA1, inA2⟩ := symbolPass_mono ops slots last (k := 0) (j := ops.size) (by omega) (le_refl _)
  rw [symbolPass_end] at inA1 inA2
  have hlastA : last ∈ (slotPass ops slots last 0).1 := by
    have ⟨m1, _⟩ := slotPass_mono ops slots last (k := 0) (j := ops.size) (by omega) (le_refl _)
    apply m1
    rw [slotPass_end]
    simp
  refine ⟨inA1 last hlastA, fun x hx => ?_, fun x hx hxs src hsrc j hj hd => ?_, fun x hx hxs t ht a ha hta => ?_⟩
  · rcases symbolPass_marks last 0 (by omega) x hx with hx | ⟨hxs, _⟩
    · exact slotPass_lt ops slots last hlast 0 (by omega) x hx
    · exact hxs
  · rcases symbolPass_marks last 0 (by omega) x hx with hx | ⟨_, s, hs, _⟩
    · obtain ⟨j', hw⟩ := writers_complete hj hd
      obtain ⟨hj', hd'⟩ := writers_sound hw
      have e := dest_unique h hj hj' hd hd'
      subst e
      exact inA1 _ ((slotPass_closed last h hx hxs).1 src hsrc _ hw)
    · rw [uses_of_alloc hs] at hsrc
      simp at hsrc
  · apply symbolPass_alloc last h _ ha hta
    rcases symbolPass_marks last 0 (by omega) x hx with hx | ⟨_, s, hs, hm, hu⟩
    · exact inA2 t ((slotPass_closed last h hx hxs).2 t ht)
    · rcases syms_of_alloc h hxs hs t ht with rfl | ht
      · exact hm
      · exact hu t ht

end Closure

/-! ## Renumbering -/

section Renumber
variable (ops : Array Instr) (need : Std.HashSet Nat) (start : Nat)

/-- The renumbering after the instructions before `k`. -/
def renumberBefore (k : Nat) : Nat × Std.HashMap Nat Nat := (List.range k).foldl (renumberStep ops need) (start, {})

theorem renumberBefore_succ (k : Nat) : renumberBefore ops need start (k + 1) = renumberStep ops need (renumberBefore ops need start k) k := by
  simp [renumberBefore, List.range_succ, List.foldl_append]

theorem renumber_eq : renumber ops need start = (renumberBefore ops need start ops.size).2 := rfl

theorem renumberBefore_zero : renumberBefore ops need start 0 = (start, {}) := rfl

theorem renumberBefore_fst_succ {k : Nat} (hk : k < ops.size) :
    (renumberBefore ops need start (k + 1)).1 =
      if k ∈ need ∧ (instrAlloc ops[k]).isSome then (renumberBefore ops need start k).1 + 1 else (renumberBefore ops need start k).1 := by
  rw [renumberBefore_succ]
  unfold renumberStep
  rw [getElem!_pos ops k hk]
  by_cases hn : k ∈ need
  · cases ha : instrAlloc ops[k] <;> simp [hn]
  · simp [hn]

theorem renumberBefore_mono : ∀ {j k : Nat}, j ≤ k → k ≤ ops.size → (renumberBefore ops need start j).1 ≤ (renumberBefore ops need start k).1
  | j, 0, hjk, _ => by have : j = 0 := by omega
                       subst this; exact le_refl _
  | j, k + 1, hjk, hk => by
    by_cases e : j = k + 1
    · subst e; exact le_refl _
    · have := renumberBefore_mono (j := j) (k := k) (by omega) (by omega)
      rw [renumberBefore_fst_succ ops need start (by omega)]
      split <;> omega

theorem renumberBefore_get : ∀ {k : Nat} (hk : k ≤ ops.size) {s v : Nat}, (renumberBefore ops need start k).2[s]? = some v →
    ∃ j, ∃ hj : j < k, j ∈ need ∧ instrAlloc (ops[j]'(by omega)) = some s ∧ v = (renumberBefore ops need start j).1 + 1
  | 0, _, s, v, h => by simp [renumberBefore_zero] at h
  | k + 1, hk, s, v, h => by
    rw [renumberBefore_succ] at h
    unfold renumberStep at h
    rw [getElem!_pos ops k (by omega)] at h
    split at h
    · rename_i hn
      split at h
      · rename_i t ht
        rw [Std.HashMap.getElem?_insert] at h
        split at h
        · rename_i e
          simp only [beq_iff_eq] at e
          subst e
          cases h
          exact ⟨k, by omega, hn, ht, rfl⟩
        · obtain ⟨j, hj, h1, h2, h3⟩ := renumberBefore_get (k := k) (by omega) h
          exact ⟨j, by omega, h1, h2, h3⟩
      · obtain ⟨j, hj, h1, h2, h3⟩ := renumberBefore_get (k := k) (by omega) h
        exact ⟨j, by omega, h1, h2, h3⟩
    · obtain ⟨j, hj, h1, h2, h3⟩ := renumberBefore_get (k := k) (by omega) h
      exact ⟨j, by omega, h1, h2, h3⟩

end Renumber

section Sigma
variable {ops : Array Instr} {slots : Array Claim} {n c0 : Nat} (need : Std.HashSet Nat)
  (h : Ssa slots (n + 1) c0 ops.toList)

include h in
theorem renumberBefore_get_of {j : Nat} : ∀ {k : Nat} (hjk : j < k) (hk : k ≤ ops.size), j ∈ need → ∀ {s : Nat},
    instrAlloc (ops[j]'(by omega)) = some s → (renumberBefore ops need c0 k).2[s]? = some ((renumberBefore ops need c0 j).1 + 1)
  | 0, hjk, _, _, _, _ => absurd hjk (by omega)
  | k + 1, hjk, hk, hn, s, ha => by
    rw [renumberBefore_succ]
    unfold renumberStep
    rw [getElem!_pos ops k (by omega)]
    by_cases e : j = k
    · subst e
      rw [ite_eq_left hn, ha]
      simp
    · have ih := renumberBefore_get_of (k := k) (by omega) (by omega) hn ha
      split
      · split
        · rename_i t ht
          rw [Std.HashMap.getElem?_insert]
          have ne : t ≠ s := fun et => e (alloc_unique h (by omega) (by omega) ha (et ▸ ht))
          rw [ite_eq_right (by simpa using ne)]
          exact ih
        · exact ih
      · exact ih

include h in
theorem renumberBefore_le_before : ∀ {k : Nat}, k ≤ ops.size → (renumberBefore ops need c0 k).1 ≤ (before ops n c0 k).2
  | 0, _ => by simp [renumberBefore_zero, before_zero]
  | k + 1, hk => by
    have ih := renumberBefore_le_before (k := k) (by omega)
    rw [renumberBefore_fst_succ ops need c0 (by omega), before_succ_snd (by omega)]
    cases ha : instrAlloc ops[k] with
    | none => simp; exact ih
    | some t =>
      have := alloc_before h (by omega) ha
      simp only [Option.isSome_some, and_true, Option.getD_some]
      split <;> omega

/-- The new number of each symbol: a kept allocation's, or the symbol itself. -/
def renamed (ops : Array Instr) (need : Std.HashSet Nat) (c0 : Nat) (s : Nat) : Nat :=
  (renumber ops need c0)[s]?.getD s

include h in
theorem renamed_alloc {j : Nat} (hj : j < ops.size) (hn : j ∈ need) {s : Nat} (ha : instrAlloc ops[j] = some s) :
    renamed ops need c0 s = (renumberBefore ops need c0 j).1 + 1 := by
  simp [renamed, renumber_eq, renumberBefore_get_of need h (k := ops.size) hj (le_refl _) hn ha]

theorem renamed_fix {s : Nat} (hs : ∀ j (hj : j < ops.size), j ∈ need → instrAlloc ops[j] ≠ some s) :
    renamed ops need c0 s = s := by
  unfold renamed
  cases e : (renumber ops need c0)[s]? with
  | none => rfl
  | some v =>
    rw [renumber_eq] at e
    obtain ⟨j, hj, hn, ha, _⟩ := renumberBefore_get ops need c0 (le_refl _) e
    exact absurd ha (hs j hj hn)

/-- The symbols on which the renumbering is injective: the dump's, those of the
kept allocations, and those never allocated. -/
def Renamable (ops : Array Instr) (need : Std.HashSet Nat) (c0 : Nat) (t : Nat) : Prop :=
  t ≤ c0 ∨ (∃ j, ∃ hj : j < ops.size, j ∈ need ∧ instrAlloc ops[j] = some t) ∨
    (∀ j (hj : j < ops.size), instrAlloc ops[j] ≠ some t)

include h in
/-- A kept allocation's new symbol lies above `c0` and at most at the frontier. -/
theorem renamed_alloc_bounds {j : Nat} (hj : j < ops.size) (hn : j ∈ need) {s : Nat}
    (ha : instrAlloc ops[j] = some s) :
    c0 < renamed ops need c0 s ∧ renamed ops need c0 s ≤ (before ops n c0 ops.size).2 := by
  rw [renamed_alloc need h hj hn ha]
  have m0 := renumberBefore_mono ops need c0 (j := 0) (k := j) (by omega) (by omega)
  rw [renumberBefore_zero] at m0
  have e := renumberBefore_fst_succ ops need c0 hj
  rw [ite_eq_left ⟨hn, by simp [ha]⟩] at e
  have m1 := renumberBefore_mono ops need c0 (j := j + 1) (k := ops.size) (by omega) (le_refl _)
  have := renumberBefore_le_before need h (k := ops.size) (le_refl _)
  simp only at m0
  omega

include h in
theorem renamed_inj {a b : Nat} (ha : Renamable ops need c0 a) (hb : Renamable ops need c0 b)
    (e : renamed ops need c0 a = renamed ops need c0 b) : a = b := by
  have notNA : ∀ t, Renamable ops need c0 t → ¬ (∃ j, ∃ hj : j < ops.size, j ∈ need ∧ instrAlloc ops[j] = some t) →
      renamed ops need c0 t = t ∧ (t ≤ c0 ∨ (before ops n c0 ops.size).2 < t) := by
    intro t ht hna
    refine ⟨renamed_fix need (fun j hj hn hat => hna ⟨j, hj, hn, hat⟩), ?_⟩
    rcases ht with ht | ht | ht
    · exact Or.inl ht
    · exact absurd ht hna
    · by_contra hc
      simp only [not_or, not_lt] at hc
      obtain ⟨j, hj, hat⟩ := alloc_cover h (k := ops.size) (le_refl _) t (by omega) hc.2
      exact ht j hj hat
  by_cases na : ∃ j, ∃ hj : j < ops.size, j ∈ need ∧ instrAlloc ops[j] = some a
  · obtain ⟨ja, hja, hna, haa⟩ := na
    by_cases nb : ∃ j, ∃ hj : j < ops.size, j ∈ need ∧ instrAlloc ops[j] = some b
    · obtain ⟨jb, hjb, hnb, hab⟩ := nb
      rw [renamed_alloc need h hja hna haa, renamed_alloc need h hjb hnb hab] at e
      have key : ∀ {x y : Nat} (hx : x < ops.size) (hy : y < ops.size), x < y → x ∈ need →
          (instrAlloc ops[x]).isSome → (renumberBefore ops need c0 x).1 + 1 ≤ (renumberBefore ops need c0 y).1 := by
        intro x y hx hy hxy hxn hxs
        have e1 := renumberBefore_fst_succ ops need c0 hx
        rw [ite_eq_left ⟨hxn, hxs⟩] at e1
        have := renumberBefore_mono ops need c0 (j := x + 1) (k := y) (by omega) (by omega)
        omega
      rcases Nat.lt_trichotomy ja jb with lt | eq | lt
      · have := key hja hjb lt hna (by simp [haa]); omega
      · subst eq
        rw [haa] at hab
        exact Option.some.inj hab
      · have := key hjb hja lt hnb (by simp [hab]); omega
    · obtain ⟨sb, hb'⟩ := notNA b hb nb
      have bounds := renamed_alloc_bounds need h hja hna haa
      rw [sb] at e
      omega
  · obtain ⟨sa, ha'⟩ := notNA a ha na
    by_cases nb : ∃ j, ∃ hj : j < ops.size, j ∈ need ∧ instrAlloc ops[j] = some b
    · obtain ⟨jb, hjb, hnb, hab⟩ := nb
      have bounds := renamed_alloc_bounds need h hjb hnb hab
      rw [sa] at e
      omega
    · obtain ⟨sb, _⟩ := notNA b hb nb
      rw [sa, sb] at e
      exact e

end Sigma

/-! ## Renaming commutes with the kernel's substitutions -/

/-- `σ` applied to the symbols of a claim. -/
def renameClaim (σ : Nat → Nat) (c : Claim) : Claim := ⟨σ c.out, σ c.f, σ c.x, σ c.y⟩

/-- The symbols of a claim. -/
def claimSyms (c : Claim) : List Nat := [c.out, c.f, c.x, c.y]

theorem guard_iff {σ : Nat → Nat} {S : List Nat} (inj : ∀ a ∈ S, ∀ b ∈ S, σ a = σ b → a = b)
    {a b : Nat} (ha : a ∈ S) (hb : b ∈ S) : σ a = σ b ↔ a = b :=
  ⟨inj a ha b hb, fun e => e ▸ rfl⟩

theorem substitute1_rename (σ : Nat → Nat) (m l r t : Claim)
    (inj : ∀ a ∈ claimSyms m ++ claimSyms l ++ claimSyms r ++ claimSyms t,
      ∀ b ∈ claimSyms m ++ claimSyms l ++ claimSyms r ++ claimSyms t, σ a = σ b → a = b) :
    substitute1? (renameClaim σ m) (renameClaim σ l) (renameClaim σ r) (renameClaim σ t) =
      (substitute1? m l r t).map (renameClaim σ) := by
  have g : ∀ a b, a ∈ claimSyms m ++ claimSyms l ++ claimSyms r ++ claimSyms t →
      b ∈ claimSyms m ++ claimSyms l ++ claimSyms r ++ claimSyms t → (σ a = σ b ↔ a = b) :=
    fun a b ha hb => guard_iff inj ha hb
  have iff : Substitute1Guard (renameClaim σ m) (renameClaim σ l) (renameClaim σ r) (renameClaim σ t) ↔
      Substitute1Guard m l r t := by
    simp only [Substitute1Guard, renameClaim]
    rw [g l.f m.x (by simp [claimSyms]) (by simp [claimSyms]), g r.f m.y (by simp [claimSyms]) (by simp [claimSyms]),
      g r.x l.x (by simp [claimSyms]) (by simp [claimSyms]), g r.y l.y (by simp [claimSyms]) (by simp [claimSyms]),
      g t.f m.out (by simp [claimSyms]) (by simp [claimSyms]), g t.x l.x (by simp [claimSyms]) (by simp [claimSyms]),
      g t.y l.y (by simp [claimSyms]) (by simp [claimSyms])]
  unfold substitute1?
  by_cases hg : Substitute1Guard m l r t
  · rw [ite_eq_left hg, ite_eq_left (iff.mpr hg)]; rfl
  · rw [ite_eq_right hg, ite_eq_right (fun h' => hg (iff.mp h'))]; rfl

theorem substitute2_rename (σ : Nat → Nat) (m l r t : Claim)
    (inj : ∀ a ∈ claimSyms m ++ claimSyms l ++ claimSyms r ++ claimSyms t,
      ∀ b ∈ claimSyms m ++ claimSyms l ++ claimSyms r ++ claimSyms t, σ a = σ b → a = b) :
    substitute2? (renameClaim σ m) (renameClaim σ l) (renameClaim σ r) (renameClaim σ t) =
      (substitute2? m l r t).map (renameClaim σ) := by
  have g : ∀ a b, a ∈ claimSyms m ++ claimSyms l ++ claimSyms r ++ claimSyms t →
      b ∈ claimSyms m ++ claimSyms l ++ claimSyms r ++ claimSyms t → (σ a = σ b ↔ a = b) :=
    fun a b ha hb => guard_iff inj ha hb
  have iff : Substitute2Guard (renameClaim σ m) (renameClaim σ l) (renameClaim σ r) (renameClaim σ t) ↔
      Substitute2Guard m l r t := by
    simp only [Substitute2Guard, renameClaim]
    rw [g l.f m.x (by simp [claimSyms]) (by simp [claimSyms]), g r.f m.y (by simp [claimSyms]) (by simp [claimSyms]),
      g r.x l.x (by simp [claimSyms]) (by simp [claimSyms]), g r.y l.y (by simp [claimSyms]) (by simp [claimSyms]),
      g t.f m.f (by simp [claimSyms]) (by simp [claimSyms]), g t.x l.out (by simp [claimSyms]) (by simp [claimSyms]),
      g t.y r.out (by simp [claimSyms]) (by simp [claimSyms])]
  unfold substitute2?
  by_cases hg : Substitute2Guard m l r t
  · rw [ite_eq_left hg, ite_eq_left (iff.mpr hg)]; rfl
  · rw [ite_eq_right hg, ite_eq_right (fun h' => hg (iff.mp h'))]; rfl

/-! ## Replaying the kept instructions -/

/-- A set of instructions closed under dependencies. -/
structure DepClosed (ops : Array Instr) (slots : Array Claim) (need : Std.HashSet Nat) : Prop where
  lt : ∀ x ∈ need, x < ops.size
  src : ∀ x ∈ need, ∀ (hx : x < ops.size), ∀ src ∈ (instrUses ops[x]).2, ∀ j (hj : j < ops.size),
    instrDest ops[j] = some src → j ∈ need
  sym : ∀ x ∈ need, ∀ (hx : x < ops.size), ∀ t ∈ instrSyms slots ops[x], ∀ a (ha : a < ops.size),
    instrAlloc ops[a] = some t → a ∈ need

/-- The dump's facts mention only its constants, which include `0` and `1`. -/
def DumpBounded (dump : Dump) : Prop :=
  1 ≤ dump.lastConst ∧ ∀ c ∈ dump.theorems, ∀ t ∈ claimSyms c, t ≤ dump.lastConst

/-- The kept instructions before `k`, renamed. -/
def keptBefore (ops : Array Instr) (need : Std.HashSet Nat) (σ : Nat → Nat) (k : Nat) : List Instr :=
  (List.range k).filterMap fun i => if i ∈ need then some (Instr.rename σ ops[i]!) else none

theorem keptBefore_succ (ops : Array Instr) (need : Std.HashSet Nat) (σ : Nat → Nat) (k : Nat) :
    keptBefore ops need σ (k + 1) = keptBefore ops need σ k ++ (if k ∈ need then [Instr.rename σ ops[k]!] else []) := by
  by_cases hk : k ∈ need <;> simp [keptBefore, List.range_succ, List.filterMap_append, hk]

/-- The replay of the kept instructions before `k` follows the proof. -/
structure Follows (dump : Dump) (ops : Array Instr) (slots : Array Claim) (need : Std.HashSet Nat) (k : Nat)
    (rK : RState) : Prop where
  wf : rK.Wf dump.theorems.size
  written : ∀ j (hj : j < ops.size), j < k → j ∈ need → ∀ d, instrDest ops[j] = some d →
    ∃ t c, rK.cur[d]? = some t ∧ slots[d]? = some c ∧
      rK.slots[t]? = some (renameClaim (renamed ops need dump.lastConst) c)
  keys : ∀ key t, rK.cur[key]? = some t → ∃ j, ∃ hj : j < ops.size, j < k ∧ j ∈ need ∧ instrDest ops[j] = some key
  frontier : rK.frontier = (renumberBefore ops need dump.lastConst k).1
  base : Extends (dump.theorems.push dummy) rK.slots
  recent : ∀ j (hj : j < ops.size), j < k → j ∈ need → ∀ d, instrDest ops[j] = some d →
    (∀ j' (hj' : j' < ops.size), j < j' → j' < k → j' ∈ need → instrDest ops[j'] = none) →
    rK.cur[d]? = some (rK.slots.size - 1) ∧ rK.last = some (rK.slots.size - 1)

section Follows
variable {dump : Dump} {ops : Array Instr} {slots : Array Claim} {need : Std.HashSet Nat}

theorem follows_start : Follows dump ops slots need 0 (RState.start dump) where
  wf := start_wf dump
  written := fun _ _ h => absurd h (by omega)
  keys := fun key t h => by simp [RState.start] at h
  frontier := by simp [RState.start, renumberBefore_zero]
  base := by simpa [RState.start] using Extends.refl (dump.theorems.push dummy)
  recent := fun _ _ h => absurd h (by omega)

theorem follows_skip {k : Nat} (hk : k < ops.size) (hn : k ∉ need) {rK : RState}
    (hs : Follows dump ops slots need k rK) : Follows dump ops slots need (k + 1) rK where
  wf := hs.wf
  written := fun j hj hjk hjn d hd => hs.written j hj (by
    rcases Nat.lt_succ_iff_lt_or_eq.mp hjk with h | h
    · exact h
    · subst h; exact absurd hjn hn) hjn d hd
  keys := fun key t h => by
    obtain ⟨j, hj, hjk, hjn, hd⟩ := hs.keys key t h
    exact ⟨j, hj, by omega, hjn, hd⟩
  frontier := by
    rw [hs.frontier, renumberBefore_fst_succ ops need dump.lastConst hk, ite_eq_right (fun h => hn h.1)]
  base := hs.base
  recent := fun j hj hjk hjn d hd hlater => by
    have hjk' : j < k := by
      rcases Nat.lt_succ_iff_lt_or_eq.mp hjk with h | h
      · exact h
      · subst h; exact absurd hjn hn
    exact hs.recent j hj hjk' hjn d hd (fun j' hj' h1 h2 h3 => hlater j' hj' h1 (by omega) h3)

theorem follows_nopush {k : Nat} (hk : k < ops.size) (hn : k ∈ need) (hd : instrDest ops[k] = none) {rK rK' : RState}
    (hs : Follows dump ops slots need k rK) (e1 : rK'.slots = rK.slots) (e2 : rK'.cur = rK.cur) (e3 : rK'.last = rK.last)
    (e4 : rK'.frontier = (renumberBefore ops need dump.lastConst (k + 1)).1) : Follows dump ops slots need (k + 1) rK' where
  wf := by
    obtain ⟨w1, w2⟩ := hs.wf
    exact ⟨by rw [e1]; exact w1, fun {s i} h => by rw [e2] at h; rw [e1]; exact w2 h⟩
  written := fun j hj hjk hjn d hd' => by
    rcases Nat.lt_succ_iff_lt_or_eq.mp hjk with h | h
    · rw [e1, e2]; exact hs.written j hj h hjn d hd'
    · subst h; rw [hd] at hd'; cases hd'
  keys := fun key t h => by
    rw [e2] at h
    obtain ⟨j, hj, hjk, hjn, hd'⟩ := hs.keys key t h
    exact ⟨j, hj, by omega, hjn, hd'⟩
  frontier := e4
  base := by rw [e1]; exact hs.base
  recent := fun j hj hjk hjn d hd' hlater => by
    rcases Nat.lt_succ_iff_lt_or_eq.mp hjk with h | h
    · rw [e1, e2, e3]
      exact hs.recent j hj h hjn d hd' (fun j' hj' h1 h2 h3 => hlater j' hj' h1 (by omega) h3)
    · subst h; rw [hd] at hd'; cases hd'

theorem follows_push (h : Ssa slots (dump.theorems.size + 1) dump.lastConst ops.toList) {k : Nat} (hk : k < ops.size)
    (hn : k ∈ need) {d : Nat} (hd : instrDest ops[k] = some d) {c c' : Claim} (hc : slots[d]? = some c)
    (hc' : c' = renameClaim (renamed ops need dump.lastConst) c) {rK rK' : RState} (o : Op)
    (hs : Follows dump ops slots need k rK) (e1 : rK'.slots = (rK.push d c' o).slots) (e2 : rK'.cur = (rK.push d c' o).cur)
    (e3 : rK'.last = (rK.push d c' o).last) (e4 : rK'.frontier = (renumberBefore ops need dump.lastConst (k + 1)).1) :
    Follows dump ops slots need (k + 1) rK' where
  wf := by
    obtain ⟨w1, w2⟩ := RState.push_wf hs.wf d c' o
    exact ⟨by rw [e1]; exact w1, fun {s i} h => by rw [e2] at h; rw [e1]; exact w2 h⟩
  written := fun j hj hjk hjn d' hd' => by
    rw [e1, e2]
    simp only [RState.push]
    rcases Nat.lt_succ_iff_lt_or_eq.mp hjk with hlt | heq
    · obtain ⟨t, c0', h1, h2, h3⟩ := hs.written j hj hlt hjn d' hd'
      have ne : d ≠ d' := fun e => by
        subst e
        have := dest_unique h hj hk hd' hd
        omega
      refine ⟨t, c0', ?_, h2, ?_⟩
      · rw [Std.HashMap.getElem?_insert, ite_eq_right (by simpa using ne)]; exact h1
      · have := hs.wf.2 h1
        rw [Array.getElem?_push, ite_eq_right (Nat.ne_of_lt this)]; exact h3
    · subst heq
      rw [hd] at hd'
      cases hd'
      exact ⟨rK.slots.size, c, by simp, hc, by simp [hc']⟩
  keys := fun key t h' => by
    rw [e2] at h'
    simp only [RState.push, Std.HashMap.getElem?_insert] at h'
    split at h'
    · rename_i e
      simp only [beq_iff_eq] at e
      subst e
      exact ⟨k, hk, by omega, hn, hd⟩
    · obtain ⟨j, hj, hjk, hjn, hd'⟩ := hs.keys key t h'
      exact ⟨j, hj, by omega, hjn, hd'⟩
  frontier := e4
  base := by rw [e1]; exact hs.base.trans (Extends.push _ _)
  recent := fun j hj hjk hjn d' hd' hlater => by
    rcases Nat.lt_succ_iff_lt_or_eq.mp hjk with hlt | heq
    · have := hlater k hk hlt (by omega) hn
      rw [hd] at this
      cases this
    · subst heq
      rw [hd] at hd'
      cases hd'
      rw [e1, e2, e3]
      simp [RState.push]

end Follows

section Facts
variable {dump : Dump} {ops : Array Instr} {slots : Array Claim} {need : Std.HashSet Nat}
  (h : Ssa slots (dump.theorems.size + 1) dump.lastConst ops.toList) (hc : DepClosed ops slots need)

include h in
theorem renamed_small {t : Nat} (ht : t ≤ dump.lastConst) : renamed ops need dump.lastConst t = t :=
  renamed_fix need (fun j hj _ ha => by
    have e := alloc_before h hj ha
    have m := (before_mono h (j := 0) (k := j) (by omega) (by omega)).2
    rw [before_zero] at m
    simp only at m
    omega)

include h in
theorem rename_small {c : Claim} (hcs : ∀ t ∈ claimSyms c, t ≤ dump.lastConst) :
    renameClaim (renamed ops need dump.lastConst) c = c := by
  obtain ⟨o, f, x, y⟩ := c
  simp only [claimSyms, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at hcs
  simp [renameClaim, renamed_small h hcs.1, renamed_small h hcs.2.1, renamed_small h hcs.2.2.1, renamed_small h hcs.2.2.2]

theorem concl_syms {j : Nat} (hj : j < ops.size) {d : Nat} (hd : instrDest ops[j] = some d) {c : Claim}
    (hcd : slots[d]? = some c) : ∀ t ∈ claimSyms c, t ∈ instrSyms slots ops[j] := by
  intro t ht
  simp only [instrSyms, hd, hcd, List.mem_append]
  exact Or.inr ht

include hc in
theorem good_of_sym {j : Nat} (hj : j < ops.size) (hjn : j ∈ need) {t : Nat} (ht : t ∈ instrSyms slots ops[j]) :
    Renamable ops need dump.lastConst t := by
  by_cases ha : ∃ a, ∃ ha : a < ops.size, instrAlloc ops[a] = some t
  · obtain ⟨a, ha, hat⟩ := ha
    exact Or.inr (Or.inl ⟨a, ha, hc.sym j hjn hj t ht a ha hat, hat⟩)
  · exact Or.inr (Or.inr (fun a ha' hat => ha ⟨a, ha', hat⟩))

include h hc in
theorem fact_sim (hbd : DumpBounded dump) (hext : Extends (dump.theorems.push dummy) slots) {k : Nat}
    (hk : k < ops.size) (hn : k ∈ need) {rK : RState} (hs : Follows dump ops slots need k rK) {src : Nat}
    (hsrc : src ∈ (instrUses ops[k]).2) :
    rK.fact dump.theorems.size src = renameClaim (renamed ops need dump.lastConst) (slots.getD src dummy) ∧
      ∀ t ∈ claimSyms (slots.getD src dummy), Renamable ops need dump.lastConst t := by
  have hlt := src_lt_before h hk hsrc
  by_cases hsn : src < dump.theorems.size + 1
  · have hnone : rK.cur[src]? = none := by
      cases e : rK.cur[src]? with
      | none => rfl
      | some t =>
        obtain ⟨j, hj, hjk, _, hd⟩ := hs.keys src t e
        have := dest_before h hj hd
        have m := (before_mono h (j := 0) (k := j) (by omega) (by omega)).1
        rw [before_zero] at m
        simp only at m
        omega
    have hread : rK.read dump.theorems.size src = src := by
      simp only [RState.read, hnone, Option.getD_none]
      split <;> omega
    have hsl : slots.getD src dummy = (dump.theorems.push dummy).getD src dummy := hext.getD (by simp; omega)
    have hrk : rK.slots.getD src dummy = (dump.theorems.push dummy).getD src dummy := hs.base.getD (by simp; omega)
    have hfact : rK.fact dump.theorems.size src = rK.slots.getD src dummy := by
      simp only [RState.fact, hread, Array.getD]
      split
      · rename_i hl; simp [hl]
      · rename_i hl; simp [hl]
    have hb : ∀ t ∈ claimSyms ((dump.theorems.push dummy).getD src dummy), t ≤ dump.lastConst := by
      by_cases hlt' : src < dump.theorems.size
      · have e : (dump.theorems.push dummy).getD src dummy = dump.theorems[src] := by
          simp [Array.getD, hlt', Array.getElem_push_lt, Nat.lt_succ_of_lt hlt']
        rw [e]
        exact hbd.2 _ (Array.getElem_mem hlt')
      · have e : src = dump.theorems.size := by omega
        subst e
        simp [Array.getD, dummy, claimSyms]
    rw [hfact, hrk, hsl]
    exact ⟨(rename_small h hb).symm, fun t ht => Or.inl (hb t ht)⟩
  · obtain ⟨j, hjk, hd⟩ := dest_cover h (k := k) (by omega) src (by omega) hlt
    have hj : j < ops.size := by omega
    have hjn := hc.src k hn hk src hsrc j hj hd
    obtain ⟨t, c, h1, h2, h3⟩ := hs.written j hj hjk hjn src hd
    have hread : rK.read dump.theorems.size src = t := by simp [RState.read, h1]
    have hlt2 : src < slots.size := by
      rcases Array.getElem?_eq_some_iff.mp h2 with ⟨hh, _⟩
      exact hh
    have hg : slots.getD src dummy = c := by
      simp only [Array.getD, hlt2, dite_true]
      rw [Array.getElem?_eq_getElem hlt2] at h2
      simpa using h2
    rw [hg]
    refine ⟨by simp [RState.fact, hread, h3], fun t' ht' => good_of_sym hc hj hjn (concl_syms hj hd h2 t' ht')⟩

include h hc in
theorem operand_renamed_le {k : Nat} (hk : k < ops.size) (hn : k ∈ need) {f : Nat}
    (hf : f ∈ (instrUses ops[k]).1) (hfle : f ≤ (before ops dump.theorems.size dump.lastConst k).2) :
    renamed ops need dump.lastConst f ≤ (renumberBefore ops need dump.lastConst k).1 := by
  have m0 := renumberBefore_mono ops need dump.lastConst (j := 0) (k := k) (by omega) (by omega)
  rw [renumberBefore_zero] at m0
  simp only at m0
  by_cases hf0 : f ≤ dump.lastConst
  · rw [renamed_small h hf0]; omega
  · obtain ⟨a, hak, ha⟩ := alloc_cover h (k := k) (by omega) f (by omega) hfle
    have ha' : a < ops.size := by omega
    have hfs : f ∈ instrSyms slots ops[k] := by simp only [instrSyms, List.mem_append]; exact Or.inl hf
    have han := hc.sym k hn hk f hfs a ha' ha
    rw [renamed_alloc need h ha' han ha]
    have e := renumberBefore_fst_succ ops need dump.lastConst ha'
    rw [ite_eq_left ⟨han, by simp [ha]⟩] at e
    have := renumberBefore_mono ops need dump.lastConst (j := a + 1) (k := k) (by omega) (by omega)
    omega

include h hc in
theorem follows_needed (hbd : DumpBounded dump) (hext : Extends (dump.theorems.push dummy) slots) {k : Nat}
    (hk : k < ops.size) (hn : k ∈ need) {rK : RState} (hs : Follows dump ops slots need k rK) :
    ∃ rK', replayStep dump.theorems.size rK (Instr.rename (renamed ops need dump.lastConst) ops[k]) = .ok rK' ∧
      Follows dump ops slots need (k + 1) rK' := by
  have st := step_of_ssa ops slots _ _ h hk
  have hfront := hs.frontier
  have hsucc := renumberBefore_fst_succ ops need dump.lastConst hk
  have halloc : ∀ s, instrAlloc ops[k] = some s →
      renamed ops need dump.lastConst s = (renumberBefore ops need dump.lastConst k).1 + 1 :=
    fun s ha => renamed_alloc need h hk hn ha
  have hops : ∀ f ∈ (instrUses ops[k]).1, f ≤ (before ops dump.theorems.size dump.lastConst k).2 →
      renamed ops need dump.lastConst f ≤ (renumberBefore ops need dump.lastConst k).1 :=
    fun f hf hle => operand_renamed_le h hc hk hn hf hle
  have hfacts : ∀ src ∈ (instrUses ops[k]).2,
      rK.fact dump.theorems.size src = renameClaim (renamed ops need dump.lastConst) (slots.getD src dummy) ∧
        ∀ t ∈ claimSyms (slots.getD src dummy), Renamable ops need dump.lastConst t :=
    fun src hsrc => fact_sim h hc hbd hext hk hn hs hsrc
  have h0 : renamed ops need dump.lastConst 0 = 0 := renamed_small h (Nat.zero_le _)
  have h1 : renamed ops need dump.lastConst 1 = 1 := renamed_small h hbd.1
  have push : ∀ {d : Nat}, instrDest ops[k] = some d → ∀ {c c' : Claim}, slots[d]? = some c →
      c' = renameClaim (renamed ops need dump.lastConst) c → ∀ {rK' : RState} (o : Op),
      rK'.slots = (rK.push d c' o).slots → rK'.cur = (rK.push d c' o).cur → rK'.last = (rK.push d c' o).last →
      rK'.frontier = (renumberBefore ops need dump.lastConst (k + 1)).1 → Follows dump ops slots need (k + 1) rK' :=
    fun {_} hd {_ _} hcd hc' {_} o e1 e2 e3 e4 => follows_push h hk hn hd hcd hc' o hs e1 e2 e3 e4
  have nopush : instrDest ops[k] = none → ∀ {rK' : RState}, rK'.slots = rK.slots → rK'.cur = rK.cur →
      rK'.last = rK.last → rK'.frontier = (renumberBefore ops need dump.lastConst (k + 1)).1 →
      Follows dump ops slots need (k + 1) rK' :=
    fun hd {_} e1 e2 e3 e4 => follows_nopush hk hn hd hs e1 e2 e3 e4
  generalize ops[k] = ins at st halloc hops hfacts hsucc push nopush ⊢
  have inj4 : ∀ {m l r t : Claim},
      (∀ a ∈ claimSyms m ++ claimSyms l ++ claimSyms r ++ claimSyms t, Renamable ops need dump.lastConst a) →
      ∀ a ∈ claimSyms m ++ claimSyms l ++ claimSyms r ++ claimSyms t,
        ∀ b ∈ claimSyms m ++ claimSyms l ++ claimSyms r ++ claimSyms t,
        renamed ops need dump.lastConst a = renamed ops need dump.lastConst b → a = b :=
    fun hg a ha b hb e => renamed_inj need h (hg a ha) (hg b hb) e
  cases ins with
  | «opaque» s =>
    have hs1 := halloc s rfl
    refine ⟨{ rK with
              frontier := renamed ops need dump.lastConst s
              ops := rK.ops.push (.opaque (renamed ops need dump.lastConst s)) }, ?_, ?_⟩
    · simp only [Instr.rename, replayStep]
      rw [ite_eq_left (by rw [hfront]; exact hs1)]
    · exact nopush rfl rfl rfl rfl (by rw [hsucc]; simp [instrAlloc, hn, hs1])
  | op o =>
    cases o with
    | define s f x y d =>
      simp only [SsaStep] at st
      have hs1 := halloc s rfl
      have hf := hops f (by simp [instrUses]) st.2.1
      have hx := hops x (by simp [instrUses]) st.2.2.1
      have hy := hops y (by simp [instrUses]) st.2.2.2.1
      refine ⟨{ rK with
                frontier := renamed ops need dump.lastConst s
                defs := rK.defs.insert (renamed ops need dump.lastConst s) rK.slots.size }.push d
                  ⟨renamed ops need dump.lastConst s, renamed ops need dump.lastConst f,
                    renamed ops need dump.lastConst x, renamed ops need dump.lastConst y⟩
                  (.define (renamed ops need dump.lastConst s) (renamed ops need dump.lastConst f)
                    (renamed ops need dump.lastConst x) (renamed ops need dump.lastConst y) rK.slots.size),
                ?_, ?_⟩
      · simp only [Instr.rename, replayStep]
        rw [ite_eq_left (by rw [hfront]; exact hs1),
          ite_eq_left (by rw [hfront]; exact ⟨hf, hx, hy⟩)]
      · exact push rfl st.2.2.2.2.2 rfl (.define (renamed ops need dump.lastConst s) (renamed ops need dump.lastConst f)
          (renamed ops need dump.lastConst x) (renamed ops need dump.lastConst y) rK.slots.size) rfl rfl rfl
          (by rw [hsucc]; simp [instrAlloc, hn, hs1, RState.push])
    | proj1 x y d =>
      simp only [SsaStep] at st
      refine ⟨rK.push d ⟨renamed ops need dump.lastConst x, 0, renamed ops need dump.lastConst x,
        renamed ops need dump.lastConst y⟩ (.proj1 (renamed ops need dump.lastConst x)
        (renamed ops need dump.lastConst y) rK.slots.size), rfl, ?_⟩
      exact push rfl st.2 (by simp [renameClaim, h0]) _ rfl rfl rfl (by rw [hsucc]; simp [instrAlloc, hfront, RState.push])
    | proj2 x y d =>
      simp only [SsaStep] at st
      refine ⟨rK.push d ⟨renamed ops need dump.lastConst y, 1, renamed ops need dump.lastConst x,
        renamed ops need dump.lastConst y⟩ (.proj2 (renamed ops need dump.lastConst x)
        (renamed ops need dump.lastConst y) rK.slots.size), rfl, ?_⟩
      exact push rfl st.2 (by simp [renameClaim, h1]) _ rfl rfl rfl (by rw [hsucc]; simp [instrAlloc, hfront, RState.push])
    | refl a d =>
      simp only [SsaStep] at st
      refine ⟨rK.push d ⟨renamed ops need dump.lastConst a, renamed ops need dump.lastConst a, 0, 1⟩
        (.refl (renamed ops need dump.lastConst a) rK.slots.size), rfl, ?_⟩
      exact push rfl st.2 (by simp [renameClaim, h0, h1]) _ rfl rfl rfl (by rw [hsucc]; simp [instrAlloc, hfront, RState.push])
    | sub1 i j k' l d =>
      simp only [SsaStep] at st
      obtain ⟨_, _, _, _, _, c, hsub, hcd⟩ := st
      have fi := hfacts i (by simp [instrUses])
      have fj := hfacts j (by simp [instrUses])
      have fk := hfacts k' (by simp [instrUses])
      have fl := hfacts l (by simp [instrUses])
      have hsub' : substitute1? (rK.fact dump.theorems.size i) (rK.fact dump.theorems.size j)
          (rK.fact dump.theorems.size k') (rK.fact dump.theorems.size l) =
            some (renameClaim (renamed ops need dump.lastConst) c) := by
        rw [fi.1, fj.1, fk.1, fl.1, substitute1_rename _ _ _ _ _ (inj4 (fun a ha => by
          simp only [List.mem_append] at ha
          rcases ha with ((ha | ha) | ha) | ha
          exacts [fi.2 a ha, fj.2 a ha, fk.2 a ha, fl.2 a ha])), hsub]
        rfl
      refine ⟨rK.push d (renameClaim (renamed ops need dump.lastConst) c)
        (.sub1 (rK.read dump.theorems.size i) (rK.read dump.theorems.size j) (rK.read dump.theorems.size k')
          (rK.read dump.theorems.size l) rK.slots.size), ?_, ?_⟩
      · simp only [Instr.rename, replayStep, hsub']
      · exact push rfl hcd rfl _ rfl rfl rfl (by rw [hsucc]; simp [instrAlloc, hfront, RState.push])
    | sub2 i j k' l d =>
      simp only [SsaStep] at st
      obtain ⟨_, _, _, _, _, c, hsub, hcd⟩ := st
      have fi := hfacts i (by simp [instrUses])
      have fj := hfacts j (by simp [instrUses])
      have fk := hfacts k' (by simp [instrUses])
      have fl := hfacts l (by simp [instrUses])
      have hsub' : substitute2? (rK.fact dump.theorems.size i) (rK.fact dump.theorems.size j)
          (rK.fact dump.theorems.size k') (rK.fact dump.theorems.size l) =
            some (renameClaim (renamed ops need dump.lastConst) c) := by
        rw [fi.1, fj.1, fk.1, fl.1, substitute2_rename _ _ _ _ _ (inj4 (fun a ha => by
          simp only [List.mem_append] at ha
          rcases ha with ((ha | ha) | ha) | ha
          exacts [fi.2 a ha, fj.2 a ha, fk.2 a ha, fl.2 a ha])), hsub]
        rfl
      refine ⟨rK.push d (renameClaim (renamed ops need dump.lastConst) c)
        (.sub2 (rK.read dump.theorems.size i) (rK.read dump.theorems.size j) (rK.read dump.theorems.size k')
          (rK.read dump.theorems.size l) rK.slots.size), ?_, ?_⟩
      · simp only [Instr.rename, replayStep, hsub']
      · exact push rfl hcd rfl _ rfl rfl rfl (by rw [hsucc]; simp [instrAlloc, hfront, RState.push])

end Facts

section Whole
variable {dump : Dump} {ops : Array Instr} {slots : Array Claim} {need : Std.HashSet Nat}
  (h : Ssa slots (dump.theorems.size + 1) dump.lastConst ops.toList) (hc : DepClosed ops slots need)

include h hc in
theorem follows_all (hbd : DumpBounded dump) (hext : Extends (dump.theorems.push dummy) slots) : ∀ k, k ≤ ops.size →
    ∃ rK, (keptBefore ops need (renamed ops need dump.lastConst) k).foldlM (replayStep dump.theorems.size)
      (RState.start dump) = .ok rK ∧ Follows dump ops slots need k rK
  | 0, _ => ⟨_, rfl, follows_start⟩
  | k + 1, hk => by
    obtain ⟨rK, e, hs⟩ := follows_all hbd hext k (by omega)
    rw [keptBefore_succ, List.foldlM_append, e]
    by_cases hn : k ∈ need
    · rw [ite_eq_left hn]
      obtain ⟨rK', e', hs'⟩ := follows_needed h hc hbd hext (by omega) hn hs
      refine ⟨rK', ?_, hs'⟩
      rw [getElem!_pos ops k (by omega)]
      simp [bind, Except.bind, List.foldlM_cons, e', pure, Except.pure]
    · rw [ite_eq_right hn]
      exact ⟨rK, rfl, follows_skip (by omega) hn hs⟩

end Whole

theorem find?_range_reverse (p : Nat → Bool) : ∀ (m x : Nat), (List.range m).reverse.find? p = some x →
    x < m ∧ p x = true ∧ ∀ y, x < y → y < m → p y = false
  | 0, x, h => by simp at h
  | m + 1, x, h => by
    rw [List.range_succ, List.reverse_append, List.reverse_singleton, List.singleton_append, List.find?_cons] at h
    cases hp : p m with
    | true =>
      rw [hp] at h
      cases h
      exact ⟨by omega, hp, fun y h1 h2 => absurd h2 (by omega)⟩
    | false =>
      rw [hp] at h
      obtain ⟨h1, h2, h3⟩ := find?_range_reverse p m x h
      refine ⟨by omega, h2, fun y hy1 hy2 => ?_⟩
      by_cases e : y = m
      · subst e; exact hp
      · exact h3 y hy1 (by omega)

theorem find?_range_reverse_isSome (p : Nat → Bool) : ∀ (m : Nat), (∃ y, y < m ∧ p y = true) →
    ((List.range m).reverse.find? p).isSome
  | 0, ⟨y, hy, _⟩ => absurd hy (by omega)
  | m + 1, ⟨y, hy, hp⟩ => by
    rw [List.range_succ, List.reverse_append, List.reverse_singleton, List.singleton_append, List.find?_cons]
    cases hm : p m with
    | true => rfl
    | false =>
      simp only
      apply find?_range_reverse_isSome p m
      refine ⟨y, ?_, hp⟩
      by_contra hc
      have : y = m := by omega
      subst this
      rw [hm] at hp
      cases hp

/-- Past the last result, the slot count stays. -/
theorem before_fst_const {ops : Array Instr} {n c0 : Nat} {a : Nat} :
    ∀ b, a ≤ b → b ≤ ops.size → (∀ j (hj : j < ops.size), a ≤ j → j < b → instrDest ops[j] = none) →
      (before ops n c0 b).1 = (before ops n c0 a).1
  | b, hab, hb, hnone => by
    induction b with
    | zero => have : a = 0 := by omega
              subst this; rfl
    | succ b ih =>
      by_cases e : a = b + 1
      · subst e; rfl
      · rw [before_succ_fst (by omega), hnone b (by omega) (by omega) (by omega)]
        simp only [Option.isSome_none, Bool.false_eq_true, ite_false]
        exact ih (by omega) (by omega) (fun j hj h1 h2 => hnone j hj h1 (by omega))

/-- **Slicing is complete.** On a dump whose facts mention only its constants,
slicing a replayed proof whose last fact mentions only the dump's constants
succeeds, and the kept proof replays to the same last fact. -/
theorem slice_complete {dump : Dump} {ops : Array Instr} {check : Replayed} (hbd : DumpBounded dump)
    (hr : replay dump ops = .ok check) {l : Nat} (hl : check.last = some l) {goal : Claim}
    (hg : check.slots[l]? = some goal) (hgs : ∀ t ∈ claimSyms goal, t ≤ dump.lastConst) :
    ∃ kept again l', slice dump check.ops check.slots = .ok kept ∧ replay dump kept = .ok again ∧
      again.last = some l' ∧ again.slots[l']? = some goal := by
  cases hrs : replayState dump ops with
  | error e => simp [replay, hrs, bind, Except.bind] at hr
  | ok r =>
    simp only [replay, hrs, bind, Except.bind, pure, Except.pure, Except.ok.injEq] at hr
    subst hr
    obtain ⟨hssa, hend, hext, hlast⟩ := replay_ssa hrs
    simp only at hl hg ⊢
    have hl' : l = r.slots.size - 1 := by
      rw [hlast] at hl
      split at hl
      · cases hl
      · exact (Option.some.inj hl).symm
    have hne : r.slots.size ≠ dump.theorems.size + 1 := by
      intro e
      rw [hlast, ite_eq_left e] at hl
      cases hl
    have hge : dump.theorems.size + 1 ≤ r.slots.size := by
      have := hext.1
      simpa using this
    have hpre : (before r.ops dump.theorems.size dump.lastConst r.ops.size).1 = r.slots.size := by
      have e := congrArg Prod.fst hend
      have t : r.ops.toList.take r.ops.size = r.ops.toList := List.take_of_length_le (by simp)
      simp only [before, t]
      exact e
    obtain ⟨j0, hj0, hd0⟩ := dest_cover hssa (k := r.ops.size) (le_refl _) l (by omega) (by omega)
    obtain ⟨last, hfind⟩ := Option.isSome_iff_exists.mp
      (find?_range_reverse_isSome (fun i => (instrDest r.ops[i]!).isSome) r.ops.size
        ⟨j0, hj0, by simp [getElem!_pos r.ops j0 hj0, hd0]⟩)
    obtain ⟨hlastlt, hplast, hafter⟩ := find?_range_reverse _ r.ops.size last hfind
    obtain ⟨dl, hdl⟩ : ∃ dl, instrDest r.ops[last] = some dl :=
      Option.isSome_iff_exists.mp (by simpa [getElem!_pos r.ops last hlastlt] using hplast)
    have hnone : ∀ j (hj : j < r.ops.size), last < j → instrDest r.ops[j] = none := fun j hj hlj => by
      have := hafter j hlj hj
      simpa [getElem!_pos r.ops j hj] using this
    have hdl_eq : dl = l := by
      have e1 := dest_before hssa hlastlt hdl
      have e2 := before_succ_fst (ops := r.ops) (n := dump.theorems.size) (c0 := dump.lastConst) hlastlt
      rw [hdl] at e2
      simp only [Option.isSome_some, ite_true] at e2
      have e3 := before_fst_const (ops := r.ops) (n := dump.theorems.size) (c0 := dump.lastConst) (a := last + 1)
        r.ops.size (by omega) (le_refl _) (fun j hj h1 _ => hnone j hj (by omega))
      omega
    subst hdl_eq
    obtain ⟨hin, hlt, hsrc, hsym⟩ := needed_closed last hssa hlastlt
    have hc : DepClosed r.ops r.slots (needed r.ops r.slots last) := ⟨hlt, hsrc, hsym⟩
    obtain ⟨rK, hfold, hs⟩ := follows_all hssa hc hbd hext r.ops.size (le_refl _)
    have hslice : slice dump r.ops r.slots = .ok (keptBefore r.ops (needed r.ops r.slots last)
        (renamed r.ops (needed r.ops r.slots last) dump.lastConst) r.ops.size).toArray := by
      simp only [slice, hfind]
      rfl
    obtain ⟨hcur, hlastK⟩ := hs.recent last hlastlt hlastlt hin dl hdl (fun j' hj' h1 _ _ => hnone j' hj' h1)
    obtain ⟨t, c, h1, h2, h3⟩ := hs.written last hlastlt hlastlt hin dl hdl
    rw [hcur] at h1
    cases h1
    rw [hg] at h2
    cases h2
    refine ⟨_, ⟨rK.slots, rK.frontier, rK.ops, rK.defs, rK.last⟩, rK.slots.size - 1, hslice, ?_, hlastK, ?_⟩
    · have e : replayState dump (keptBefore r.ops (needed r.ops r.slots last)
          (renamed r.ops (needed r.ops r.slots last) dump.lastConst) r.ops.size).toArray = .ok rK := by
        simp only [replayState]
        rw [← Array.foldlM_toList]
        simpa using hfold
      simp [replay, e, bind, Except.bind, pure, Except.pure]
    · rw [h3, rename_small hssa hgs]

/-- The Bool check of a question dump establishes the hypotheses of slicing
completeness. -/
theorem dumpBounded_sound {dump : Dump} (h : dumpBounded dump = true) :
    DumpBounded dump ∧ dump.truth ≤ dump.lastConst ∧ dump.challenge ≤ dump.lastConst := by
  unfold dumpBounded at h
  rw [Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true] at h
  obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := h
  refine ⟨⟨of_decide_eq_true h1, fun c hc t ht => ?_⟩, of_decide_eq_true h2, of_decide_eq_true h3⟩
  have hc' := Array.all_eq_true_iff_forall_mem.mp h4 c hc
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hc'
  obtain ⟨⟨⟨e1, e2⟩, e3⟩, e4⟩ := hc'
  simp only [claimSyms, List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact e1
  · exact e2
  · exact e3
  · exact e4

/-- Slicing never breaks a compiled proof: on a question dump that passes
`dumpBounded`, a proof that replays to `true = challenge` is sliced into a
proof that replays to `true = challenge`. -/
theorem slice_complete_question {dump : Dump} {ops : Array Instr} {check : Replayed}
    (hd : dumpBounded dump = true) (hr : replay dump ops = .ok check) {l : Nat} (hl : check.last = some l)
    (hg : check.slots[l]? = some ⟨dump.truth, dump.challenge, 0, 1⟩) :
    ∃ kept again l', slice dump check.ops check.slots = .ok kept ∧ replay dump kept = .ok again ∧
      again.last = some l' ∧ again.slots[l']? = some ⟨dump.truth, dump.challenge, 0, 1⟩ := by
  obtain ⟨hb, ht, hc⟩ := dumpBounded_sound hd
  have h1 := hb.1
  exact slice_complete hb hr hl hg (fun t h => by
    simp only [claimSyms, List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl <;> omega)

/-! ## Controls -/

/-- A dump with the constants `0` and `1` and no facts. -/
def tinyDump : Dump := ⟨1, #[], 0, 0, 0, [], []⟩

theorem tinyDump_bounded : dumpBounded tinyDump = true := by simp [dumpBounded, tinyDump]

/-- Positive control: the hypotheses of slicing completeness hold for a proof
that allocates a symbol its result does not need. -/
example : ∃ check kept again l', replay tinyDump #[.opaque 2, .op (.refl 1 7)] = .ok check ∧
    slice tinyDump check.ops check.slots = .ok kept ∧ replay tinyDump kept = .ok again ∧
    again.last = some l' ∧ again.slots[l']? = some ⟨1, 1, 0, 1⟩ := by
  obtain ⟨check, hr, hl, hg⟩ : ∃ check, replay tinyDump #[.opaque 2, .op (.refl 1 7)] = .ok check ∧
      check.last = some 1 ∧ check.slots[1]? = some ⟨1, 1, 0, 1⟩ := ⟨_, rfl, rfl, rfl⟩
  obtain ⟨kept, again, l', h1, h2, h3, h4⟩ :=
    slice_complete (dumpBounded_sound tinyDump_bounded).1 hr hl hg (by simp [claimSyms, tinyDump])
  exact ⟨check, kept, again, l', hr, h1, h2, h3, h4⟩

/-- Negative controls: the check refuses a dump without the constant `1`, and a
dump with a fact above its last constant. -/
example : dumpBounded ⟨0, #[], 0, 0, 0, [], []⟩ = false := by simp [dumpBounded]

example : dumpBounded ⟨1, #[⟨2, 0, 0, 0⟩], 0, 0, 0, [], []⟩ = false := by simp [dumpBounded]

end Mettapedia.Validation.Micromath.StreamReplay
