module

public import Mettapedia.Machines.TIsa.WordLiveness

/-!
# Where a live word can be read

A t-ISA word may already be available in a register, in a condition
code, in memory, or as the result of a pure addressing expression.
A view tells the selector which physical resources keep that word
available. Reads compose, including data-dependent addresses. The
resource set may itself depend on the machine state.

Only pure reads belong here. Whether an access is allowed, and at which
point its failure is observed, remains a question for the source step.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Machines.TIsa.Places

open SourceSyntax WordExecution

/-- Target-specific register and flag names. Memory uses physical byte
addresses, so two capabilities that overlap have shared byte keys. -/
inductive Key (P F : Type*) where
  | reg (p : P)
  | flag (f : F)
  | byte (address : ℕ)
  deriving DecidableEq

structure Machine (P F : Type*) where
  reg : P → Word
  flag : F → Bool
  memory : ByteMemory

variable {P F : Type*} [DecidableEq P] [DecidableEq F]

def Same (m n : Machine P F) : Key P F → Prop
  | .reg p => m.reg p = n.reg p
  | .flag f => m.flag f = n.flag f
  | .byte i => m.memory i = n.memory i

def Fixed (m n : Machine P F) (ks : Finset (Key P F)) : Prop :=
  ∀ k ∈ ks, Same m n k

/-- A view must preserve both its answer and the next dependency set.
This permits reasoning about an arbitrary number of later writes. -/
structure View (P F A : Type*) where
  get : Machine P F → A
  uses : Machine P F → Finset (Key P F)
  frame : ∀ {m n}, Fixed m n (uses m) → get m = get n ∧ uses m = uses n

abbrev Place (P F : Type*) := View P F (Option Word)
abbrev Layout (P F : Type*) := Reg → Place P F

namespace View

variable {A B : Type*}

def pure (x : A) : View P F A where
  get _ := x
  uses _ := ∅
  frame _ := ⟨rfl,rfl⟩

def reg (p : P) : View P F Word where
  get m := m.reg p
  uses _ := {.reg p}
  frame h := ⟨h (.reg p) (Finset.mem_singleton_self _), rfl⟩

def flag (f : F) : View P F Bool where
  get m := m.flag f
  uses _ := {.flag f}
  frame h := ⟨h (.flag f) (Finset.mem_singleton_self _), rfl⟩

def map (f : A → B) (v : View P F A) : View P F B where
  get m := f (v.get m)
  uses := v.uses
  frame h := ⟨congrArg f (v.frame h).1,(v.frame h).2⟩

/-- The later footprint is chosen by the first value. Preserving an
old memory interval alone cannot justify reusing an address register. -/
def bind (v : View P F A) (f : A → View P F B) : View P F B where
  get m := (f (v.get m)).get m
  uses m := v.uses m ∪ (f (v.get m)).uses m
  frame := by
    intro m n h
    obtain ⟨first,keys⟩ := v.frame (n := n) (m := m)
      (fun k hk => h k (Finset.mem_union.mpr (.inl hk)))
    obtain ⟨second,more⟩ := (f (v.get m)).frame (n := n) (m := m)
      (fun k hk => h k (Finset.mem_union.mpr (.inr hk)))
    rw [← first, keys, more]
    exact ⟨second, rfl⟩

/-- The target may consume a predicate on several flag bits, such as a
signed comparison. Only demanded bits enter the footprint. -/
def flags : List F → View P F (List Bool)
  | [] => pure []
  | f :: fs => (flag f).bind (fun b => (flags fs).map (b :: ·))

theorem flags_get (fs : List F) (m : Machine P F) :
    (flags fs).get m = fs.map m.flag := by
  induction fs with
  | nil => rfl
  | cons f fs ih => simp [flags,bind,map,flag,ih]

theorem flags_uses (fs : List F) (m : Machine P F) :
    (flags fs).uses m = (fs.map Key.flag).toFinset := by
  induction fs with
  | nil => simp [flags,pure]
  | cons f fs ih => simp [flags,bind,map,flag,ih]

end View

def byteKeys (start count : ℕ) : Finset (Key P F) :=
  (Finset.Ico start (start + count)).image Key.byte

@[simp] theorem byte_mem {i start count : ℕ} :
    (Key.byte i : Key P F) ∈ byteKeys start count ↔ start ≤ i ∧ i < start + count := by
  simp [byteKeys]

def bytesAt (addr : ℕ) (size : ℕ) : Place P F where
  get m := readNumber m.memory addr size
  uses _ := byteKeys addr size
  frame := by
    intro m n h
    have same := readBytes_congr (left := m.memory) (right := n.memory) addr size
      (fun i hi => h (.byte (addr + i)) (byte_mem.mpr (by omega)))
    exact ⟨congrArg (Option.map packBytes) same, rfl⟩

def literal (x : Word) : Place P F := View.pure (some x)

def register (p : P) : Place P F := (View.reg p).map some

def condition (fs : List F) (truth : List Bool → Bool) : Place P F :=
  (View.flags fs).map (fun bits => some (booleanWord (truth bits)))

/-- Address vocabulary of the word machine. The two capability checks
of address formation still take place at the source instruction. -/
def address (base index : View P F Word) (scale : Fin 4) (disp : BitVec 32) :
    View P F Word :=
  base.bind fun b => index.map fun i =>
    BitVec.ofInt 64 (b.toNat + (i.toNat : Int) * 2 ^ scale.val + disp.toInt)

def memory (ty : TypeTag) (width : Width) (addr : View P F Word) : Place P F :=
  addr.bind fun a => (bytesAt a.toNat width.bytes).map
    (fun raw => raw.bind (MemoryInstructions.checkedWord ty))

theorem memory_uses (ty : TypeTag) (width : Width) (addr : View P F Word) (m : Machine P F) :
    (memory ty width addr).uses m =
      addr.uses m ∪ byteKeys (addr.get m).toNat width.bytes := rfl

theorem memory_get (ty : TypeTag) (width : Width) (addr : View P F Word) (m : Machine P F) :
    (memory ty width addr).get m =
      (readNumber m.memory (addr.get m).toNat width.bytes).bind (MemoryInstructions.checkedWord ty) :=
  rfl

end Mettapedia.Machines.TIsa.Places
