module

public import Mettapedia.Machines.TIsa.RegionWordsRegisters

/-!
# Lowering region reads and writes

One addressing plan serves both operations. The constant case loads
a base and uses a signed displacement. The dynamic case checks its
scaled pointer before using it. Both expose the same failure convention.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Machines.TIsa.RegionWords

open SourceSyntax WordExecution FundedLoop

/-! ## Address formation and access bounds -/

section

namespace View

def scale (a : View) : Fin 4 :=
  match a.width with
  | .byte => 0
  | .word32 => 2
  | .word64 => 3

theorem pow_scale (a : View) : 2 ^ a.scale.val = a.width.bytes := by
  unfold scale
  cases a.width <;> rfl

theorem count_eq (a : View) (h : Heap) :
    (h.regions a.region).length >>> a.scale.val = h.count a := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, pow_scale, Heap.count,
      BitVec.toNat_ofNat, Nat.mod_eq_of_lt]
  exact lt_of_le_of_lt (Nat.div_le_self _ _) (h.regions a.region).length.isLt

def pointer (a : View) (cap : Capability) (i : Word) : Option Word :=
  (MemoryInstructions.address? ⟨cap.base.toNat, cap.length.toNat⟩ cap.base.toNat i.toNat
    a.scale.val 0).map (BitVec.ofNat 64)

/-- Scaling the index at a region base admits exactly the positions up
through the one-past pointer. No modular multiplication can wrap a failed
index back into the region. -/
theorem pointer_eq (a : View) (c : Capability) (i : Word)
    (fits : c.base.toNat + c.length.toNat < 2 ^ 64) :
    a.pointer c i = if i.toNat * a.width.bytes ≤ c.length.toNat then
      some (BitVec.ofNat 64 (c.base.toNat + i.toNat * a.width.bytes)) else none := by
  have scaleBound := a.scale.isLt
  have valid : (ByteRange.mk c.base.toNat c.length.toNat).valid64 = true := by
    change decide (c.base.toNat < 2 ^ 64 ∧ c.base.toNat + c.length.toNat ≤ 2 ^ 64) = true
    exact decide_eq_true ⟨c.base.isLt, fits.le⟩
  have step : checkedAddress? ⟨c.base.toNat, c.length.toNat⟩ c.base.toNat i.toNat a.scale.val 0 =
      if i.toNat * a.width.bytes ≤ c.length.toNat then
        some (c.base.toNat + i.toNat * a.width.bytes) else none := by
    simp only [checkedAddress?, AddressAdmitted, valid, true_and,
      ByteRange.stop, addressTarget, addressSum, pow_scale, add_zero, Int.toNat_natCast]
    split_ifs <;> first | rfl | omega
  simp only [pointer, MemoryInstructions.address?, step, Option.bind_eq_bind]
  split
  · rename_i within
    simp only [Option.bind_some, checkedAddress?, AddressAdmitted, valid, true_and,
      ByteRange.stop, addressTarget, addressSum, zero_mul, add_zero,
      Int.toNat_natCast]
    split <;> first | rfl | omega
  · rfl

theorem access_at (c : Capability) (ptr : Word) (width : ℕ) (d : BitVec 32)
    (fits : c.base.toNat + c.length.toNat < 2 ^ 64)
    (lo : c.base.toNat ≤ ptr.toNat) (hi : ptr.toNat ≤ c.base.toNat + c.length.toNat)
    (off : ℕ) (amount : (ptr.toNat : ℤ) + d.toInt = ↑(c.base.toNat + off)) :
    c.access? ptr d width = if off + width ≤ c.length.toNat then
      some (c.base.toNat + off) else none := by
  have iff (address : ℕ) := MemoryInstructions.access?_iff_inside c.base c.length ptr d width address fits lo hi
  unfold Capability.access?
  split
  · rw [iff, amount]
    omega
  · rename_i outside
    cases read : Memory.access? c.base c.length ptr d.toInt width with
    | none => rfl
    | some address =>
      rw [iff, amount] at read
      omega

theorem pointer_access (a : View) (h : Heap) (i : Word)
    (fits : (h.regions a.region).base.toNat + (h.regions a.region).length.toNat < 2 ^ 64) :
    ((a.pointer (h.regions a.region) i).bind fun ptr =>
      (h.regions a.region).access? ptr 0 a.width.bytes) = h.address a i := by
  rw [pointer_eq a _ i fits]
  unfold Heap.address
  split
  · rename_i within
    rw [Option.bind_some]
    apply access_at _ _ _ _ fits
    all_goals
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
      first | omega | simp
  · rename_i outside
    simp only [Option.bind_none]
    split <;> first | rfl | omega

def fixed (a : View) (i : Word) := BitVec.ofNat 32 (i.toNat * a.width.bytes)

theorem fixed_access (a : View) (h : Heap) (i : Word)
    (fits : (h.regions a.region).base.toNat + (h.regions a.region).length.toNat < 2 ^ 64)
    (small : i.toNat * a.width.bytes < 2 ^ 31) :
    (h.regions a.region).access? (h.regions a.region).base (a.fixed i) a.width.bytes = h.address a i := by
  have signed : (a.fixed i).toInt = (i.toNat * a.width.bytes : ℕ) := by
    rw [fixed, BitVec.toInt, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    split <;> omega
  apply access_at _ _ _ _ fits le_rfl (Nat.le_add_right _ _)
  rw [signed, Nat.cast_add]

end View

end

/-! ## Word-machine reads and writes -/

variable {m n : ℕ} {a : View} {ρ : Places n} {x : Store n} {s : State}

/-- An expression writes its value to d, or stops with invalid input.
Even on a fault no other live register and no byte can change. -/
def Produced (s : State) (d : Reg) (temps : List Reg) (result : Option Word) (out : Flow) : Prop :=
  ∃ t, Writes (d :: temps) s t ∧
    match result with
    | none => out = fail .invalidInput t
    | some w => out = .continuing t ∧ t.registers d = w

theorem Produced.write (d : Reg) (temps : List Reg) (value : Word) (s : State) :
    Produced s d temps (some value) (.continuing (s.write d value)) :=
  ⟨_, Writes.refl.head value, rfl, Function.update_self ..⟩

/-- A store may change memory. A failed store changes neither the
lexical bindings nor the store, including the receipt. -/
def Stored (ρ : Places n) (x : Store n) (result : Option Heap) (out : Flow) : Prop :=
  ∃ t, match result with
    | none => Realizes ρ x t ∧ out = fail .invalidInput t
    | some h => Realizes ρ {x with heap := h} t ∧ out = .continuing t

inductive Index (a : View) where
  | fixed (k : Word) (fits : k.toNat * a.width.bytes < 2 ^ 31)
  | scaled (r : Reg)

namespace Index

def reads : Index a → List Reg
  | .fixed .. => []
  | .scaled i => [i]

def value (s : State) : Index a → Word
  | .fixed k _ => k
  | .scaled r => s.registers r

def displacement : Index a → BitVec 32
  | .fixed k _ => a.fixed k
  | .scaled _ => 0

def pointer (h : Heap) (s : State) : Index a → Option Word
  | .fixed _ _ => some (h.regions a.region).base
  | .scaled i =>
    if (h.regions a.region).mode = .absent then none
    else a.pointer (h.regions a.region) (s.registers i)

def base (a : View) (dst : Reg) : Code :=
  Code.basic (.loadFrame .pointer dst (FrameWords.pointerSlot a.region))

def setup (dst : Reg) : Index a → Code
  | .fixed .. => base a dst
  | .scaled i => .seq (base a dst)
      (Code.basic (.address a.region dst dst (some i) a.scale 0))

def get (p : Index a) (dst ptr : Reg) : Code :=
  .seq (p.setup ptr) (Code.basic (.load .u64 a.width a.region dst ptr p.displacement))

def put (p : Index a) (val ptr : Reg) : Code :=
  .seq (p.setup ptr) (Code.basic (.store a.width a.region ptr p.displacement val))

theorem access (p : Index a) (h : Realizes ρ x s)
    (live : (x.heap.regions a.region).mode ≠ .absent) :
    ((p.pointer x.heap s).bind fun ptr =>
      (x.heap.regions a.region).access? ptr p.displacement a.width.bytes) =
      x.heap.address a (p.value s) := by
  cases p with
  | fixed k fits => exact a.fixed_access x.heap k (h.fits a.region) fits
  | scaled i =>
    rw [pointer, ite_eq_right live]
    exact a.pointer_access x.heap (s.registers i) (h.fits a.region)

theorem setup_run (p : Index a) (h : Realizes ρ x s) (ptr : Reg) (fresh : ptr ∉ p.reads) :
    Code.run (p.setup ptr) s =
      match p.pointer x.heap s with
      | none => fail .invalidInput (s.write ptr (x.heap.regions a.region).base)
      | some address => .continuing (s.write ptr address) := by
  cases p with
  | fixed k fits =>
    rw [setup, base, Code.frame_run _ _ _ _ (.inr rfl), h.base a]
    rfl
  | scaled i =>
    have ne : i ≠ ptr := by simpa [reads, ne_comm] using fresh
    rw [setup, Code.seq_run, base, Code.frame_run _ _ _ _ (.inr rfl), h.base a,
      Structured.Flow.thenContinue, Code.basic_run, execute_instruction, instruction, pointer]
    simp only [State.write, h.regions, Function.update_self, Function.update_of_ne ne,
      Option.map_some, Option.getD_some, Function.update_idem, View.pointer]
    by_cases absent : (x.heap.regions a.region).mode = .absent
    · rw [ite_eq_left absent, ite_eq_left absent]
    · simp only [absent, ↓reduceIte]
      rw [show (0 : BitVec 32).toInt = 0 by decide]
      cases MemoryInstructions.address? _ _ _ _ _ <;> rfl

end Index

namespace Heap

def readAt (h : Heap) (a : View) (base : Word) (disp : BitVec 32) : Option Word :=
  let c := h.regions a.region
  if c.mode = .absent then none
  else (c.access? base disp a.width.bytes).bind fun addr => readNumber h.memory addr a.width.bytes

def writeAt (h : Heap) (a : View) (base : Word) (disp : BitVec 32) (value : Word) : Option Heap :=
  let c := h.regions a.region
  if c.mode = .readWrite then
    (c.access? base disp a.width.bytes).map fun addr =>
      {h with memory := writeBytes h.memory addr (unpackBytes a.width.bytes value)}
  else none

theorem get_index (p : Index a) (h : Realizes ρ x s) :
    x.heap.get a (p.value s) =
      ((p.pointer x.heap s).bind fun ptr => x.heap.readAt a ptr p.displacement) := by
  by_cases live : (x.heap.regions a.region).mode = .absent
  · cases p.pointer x.heap s <;> simp [get, readAt, live]
  · rw [get, ite_eq_right live, ← p.access h live]
    cases p.pointer x.heap s <;> simp [readAt, live]

theorem put_index (p : Index a) (h : Realizes ρ x s) (v : Word) :
    x.heap.put a (p.value s) v =
      ((p.pointer x.heap s).bind fun ptr => x.heap.writeAt a ptr p.displacement v) := by
  by_cases writable : (x.heap.regions a.region).mode = .readWrite
  · have live : (x.heap.regions a.region).mode ≠ .absent := by simp [writable]
    rw [put, ite_eq_left writable, ← p.access h live]
    cases p.pointer x.heap s <;> simp [writeAt, writable]
  · cases p.pointer x.heap s <;> simp [put, writeAt, writable]

end Heap

namespace Code

theorem load_run (h : Realizes ρ x s) (a : View) (dst ptr : Reg) (disp : BitVec 32) :
    run (basic (.load .u64 a.width a.region dst ptr disp)) s =
      match x.heap.readAt a (s.registers ptr) disp with
      | none => fail .invalidInput s
      | some v => .continuing (s.write dst v) := by
  rw [basic_run, execute_instruction, instruction]
  simp only [h.regions, State.read, h.bytes, Heap.readAt]
  by_cases absent : (x.heap.regions a.region).mode = .absent
  · rw [ite_eq_left absent, ite_eq_left absent]
  · simp only [absent, ↓reduceIte]
    cases (x.heap.regions a.region).access? (s.registers ptr) disp a.width.bytes with
    | none => rfl
    | some addr =>
      simp only [Option.bind_some]
      cases readNumber x.heap.memory addr a.width.bytes <;> rfl

theorem store_run (h : Realizes ρ x s) (a : View) (ptr val : Reg) (disp : BitVec 32) :
    Stored ρ x (x.heap.writeAt a (s.registers ptr) disp (s.registers val))
      (run (basic (.store a.width a.region ptr disp val)) s) := by
  rw [basic_run, execute_instruction, instruction]
  simp only [h.regions, Heap.writeAt]
  by_cases writable : (x.heap.regions a.region).mode = .readWrite
  · simp only [writable, ne_eq, not_true_eq_false, ↓reduceIte]
    cases (x.heap.regions a.region).access? (s.registers ptr) disp a.width.bytes with
    | none => exact ⟨s, h, rfl⟩
    | some addr =>
      let bytes := unpackBytes a.width.bytes (s.registers val)
      refine ⟨s.storeBytes addr bytes, ⟨h.vars, h.regions, ?_, h.budget, h.receipt, h.coherent, h.valid, h.fits⟩, rfl⟩
      exact congrArg (fun mem => writeBytes mem addr bytes) h.bytes
  · simp only [ite_eq_left writable, ite_eq_right writable]
    exact ⟨s, h, rfl⟩

end Code

namespace Index

theorem get_run (p : Index a) (h : Realizes ρ x s) (dst ptr : Reg) (free : List Reg)
    (l : Layout ρ (dst :: free)) (fresh : ptr ∉ p.reads) (scratch : ptr ∈ dst :: free) :
    Produced s dst free (x.heap.get a (p.value s)) (Code.run (p.get dst ptr) s) := by
  rw [get, Code.seq_run, p.setup_run h ptr fresh, Heap.get_index p h]
  cases p.pointer x.heap s with
  | none => exact ⟨_, Writes.refl.write _ _ scratch, rfl⟩
  | some addr =>
    let t := s.write ptr addr
    have saved : Writes (dst :: free) s t := Writes.refl.write _ _ scratch
    have read : Code.run (Code.basic (.load .u64 a.width a.region dst ptr p.displacement)) t =
        match x.heap.readAt a addr p.displacement with
        | none => fail .invalidInput t
        | some v => .continuing (t.write dst v) := by
      simpa only [t, State.write, Function.update_self] using
        Code.load_run (h.scratch l saved) a dst ptr p.displacement
    rw [Structured.Flow.thenContinue, Option.bind_some, read]
    cases x.heap.readAt a addr p.displacement with
    | none => exact ⟨_, saved, rfl⟩
    | some v => exact ⟨_, saved.head v, rfl, Function.update_self ..⟩

theorem put_run (p : Index a) (h : Realizes ρ x s) (val ptr : Reg) {free : List Reg}
    (l : Layout ρ (ptr :: free)) (fresh : ptr ∉ p.reads) (ne : val ≠ ptr) :
    Stored ρ x (x.heap.put a (p.value s) (s.registers val)) (Code.run (p.put val ptr) s) := by
  rw [put, Code.seq_run, p.setup_run h ptr fresh, Heap.put_index p h]
  cases p.pointer x.heap s with
  | none => exact ⟨_, h.scratch l (Writes.refl.head _), rfl⟩
  | some addr =>
    rw [Structured.Flow.thenContinue, Option.bind_some]
    have ready := h.scratch l (Writes.refl.head addr)
    simpa only [State.write, Function.update_self, Function.update_of_ne ne] using
      Code.store_run ready a ptr val p.displacement

end Index

end Mettapedia.Machines.TIsa.RegionWords
