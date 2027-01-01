module

public import Mettapedia.Machines.TIsa.Places.Access
public import Mettapedia.Machines.TIsa.BinaryOperand

/-!
# Stores and delayed loads

Physical byte ranges determine interference, independently of the
region name used by a capability check. A partially overlapping
store can destroy a pending load even when the start addresses differ.
The value to store can also be supplied as a constant.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Machines.TIsa.Places

open SourceSyntax WordExecution

variable {P F : Type*} [DecidableEq P] [DecidableEq F]

def Machine.putBytes (m : Machine P F) (a : ℕ) (bs : List (BitVec 8)) : Machine P F :=
  {m with memory := writeBytes m.memory a bs}

theorem putBytes_writes (m : Machine P F) (a : ℕ) (bs : List (BitVec 8)) :
    Writes m (m.putBytes a bs) (byteKeys a bs.length) := by
  intro k outside
  cases k with
  | byte i =>
    have bar := mt byte_mem.mpr outside
    exact (writeBytes_outside _ _ _ _ (by omega)).symm
  | reg | flag => rfl

theorem byte_disjoint {a b k n : ℕ} (hk : 0 < k) (hn : 0 < n) :
    Disjoint (byteKeys (P := P) (F := F) a k) (byteKeys b n) ↔
      a + k ≤ b ∨ b + n ≤ a := by
  rw [Finset.disjoint_left]
  constructor
  · intro h
    by_contra clash
    exact h (a := Key.byte (max a b)) (byte_mem.mpr (by omega)) (byte_mem.mpr (by omega))
  · intro away key left right
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp left
    rw [Finset.mem_Ico] at hi
    rw [byte_mem] at right
    omega

/-- For an address formed in registers the interval test is exact.
A pointer loaded indirectly can additionally depend on its own bytes. -/
theorem memory_disjoint {a : View P F Word} (m : Machine P F)
    (ty : TypeTag) (w : Width) (dst len : ℕ)
    (direct : ∀ i, Key.byte i ∉ a.uses m) (positive : 0 < len) :
    Disjoint ((memory ty w a).uses m) (byteKeys dst len) ↔
      (a.get m).toNat + w.bytes ≤ dst ∨ dst + len ≤ (a.get m).toNat := by
  have separate : Disjoint (a.uses m) (byteKeys dst len) := by
    refine Finset.disjoint_left.mpr ?_
    intro k hv hk
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hk
    exact direct i hv
  rw [memory_uses, Finset.disjoint_union_left, and_iff_right separate,
    byte_disjoint (by cases w <;> decide) positive]

def destination (cap : Capability) (p : Word) (d : BitVec 32) (width : Width) : Option ℕ :=
  if cap.mode = .readWrite then cap.access? p d width.bytes else none

/-- Register and immediate stores share the authority test. -/
def store (s : State) (width : Width) (region : Region) (base : Reg) (d : BitVec 32)
    (value : Operand) : Except ExitStatus State :=
  match destination (s.regions region) (s.registers base) d width with
  | some addr => .ok (s.storeBytes addr (unpackBytes width.bytes (BinaryOperand.value s value)))
  | none => .error .invalidInput

theorem store_register (s : State) (width : Width) (region : Region) (base : Reg)
    (d : BitVec 32) (v : Reg) :
    store s width region base d (.register v) = instruction s (.store width region base d v) := by
  by_cases ok : (s.regions region).mode = .readWrite <;>
    simp [store,destination,instruction,ok,BinaryOperand.value]
  cases (s.regions region).access? (s.registers base) d width.bytes <;> rfl

/-- A stored register whose value is known needs no physical register
for this access. This includes refusals and aliasing with the pointer. -/
theorem store_immediate (s : State) (width : Width) (region : Region) (base : Reg)
    (d : BitVec 32) (v : Reg) (x : Word) (known : s.registers v = x) :
    store s width region base d (.immediate x) =
      instruction s (.store width region base d v) := by
  rw [← store_register]
  simp [store,BinaryOperand.value,known]

variable {L : Layout P F} {s : State} {m : Machine P F} {live : Finset Reg}

theorem Holds.storeBytes (h : Holds L s m live) {a : ℕ} {bs : List (BitVec 8)}
    (safe : Protected L m live (byteKeys a bs.length)) :
    Holds L (s.storeBytes a bs) (m.putBytes a bs) live :=
  fun _ hr => h.after (putBytes_writes _ _ _) safe _ hr

/-- A concrete implementation order. First check the destination, then
save the endangered survivors, then perform the store. A failure at the
first step makes no demand on the source value or scratch registers. -/
theorem store_survivors {width : Width} {region : Region} {base : Reg} {d : BitVec 32}
    {a : ℕ} {toReg : Reg → P} (src : Operand)
    (h : Holds L s m live) (data : m.memory = s.memory)
    (ok : destination (s.regions region) (s.registers base) d width = some a)
    (distinct : Set.InjOn toReg (risk L m live (byteKeys a width.bytes) : Set Reg))
    (fresh : ∀ r ∈ risk L m live (byteKeys a width.bytes),
      ∀ v ∈ live, Key.reg (toReg r) ∉ (L v).uses m) :
    let bytes := unpackBytes width.bytes (BinaryOperand.value s src)
    ∃ B n t, save toReg (order (risk L m live (byteKeys a width.bytes))) L m = some (B,n) ∧
      store s width region base d src = .ok t ∧
      (n.putBytes a bytes).memory = t.memory ∧
      Holds B t (n.putBytes a bytes) live := by
  intro bytes
  have clear (r : Reg) (_ : r ∈ risk L m live (byteKeys a width.bytes)) :
      Key.reg (toReg r) ∉ byteKeys (F := F) a width.bytes := by simp [byteKeys]
  obtain ⟨B,n,issued,mem,ready,kept,_⟩ := save_risk h distinct fresh clear
  refine ⟨B,n,s.storeBytes a bytes,issued,?_,?_,ready.storeBytes ?_⟩
  · simp [store,ok,bytes]
  · simp [Machine.putBytes,State.storeBytes,mem,data]
  · simpa only [bytes,unpackBytes_length] using kept

end Mettapedia.Machines.TIsa.Places
