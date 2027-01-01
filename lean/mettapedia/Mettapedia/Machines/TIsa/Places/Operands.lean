module

public import Mettapedia.Machines.TIsa.Places.Store
public import Mettapedia.Machines.TIsa.MaskedBranch

/-!
# Reading physical operands

The target obtains the pointer and the stored value from their current
places. A refused capability check stops before requesting the data operand.
A bit test writes a flag while the source program writes a masked word and
a Boolean. The Boolean can stay live as a flag condition through the branch
and through later instructions preserving the needed flag.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Machines.TIsa.Places

open SourceSyntax WordExecution WordLiveness

variable {P F : Type*}

def operand (L : Layout P F) : Operand → Place P F
  | .register r => L r
  | .immediate k => literal k

def needed : Operand → Finset Reg
  | .register r => {r}
  | .immediate _ => ∅

theorem operand_read {L : Layout P F} {s : State} {m : Machine P F} {src : Operand}
    (h : Holds L s m (needed src)) :
    (operand L src).get m = some (BinaryOperand.value s src) := by
  cases src with
  | immediate => rfl
  | register r => exact h r (Finset.mem_singleton_self _)

inductive StoreAction where
  | unplaced
  | refused
  | put (address : ℕ) (bytes : List (BitVec 8))

def prepare (cap : Capability) (width : Width) (d : BitVec 32)
    (pointer src : Place P F) (m : Machine P F) : StoreAction :=
  match pointer.get m with
  | none => .unplaced
  | some p =>
    match destination cap p d width with
    | none => .refused
    | some a =>
      match src.get m with
      | none => .unplaced
      | some x => .put a (unpackBytes width.bytes x)

theorem refused_before_data {cap : Capability} {width : Width} {d : BitVec 32}
    {pointer : Place P F} {m : Machine P F} {p : Word} (read : pointer.get m = some p)
    (bad : destination cap p d width = none) (src : Place P F) :
    prepare cap width d pointer src m = .refused := by
  simp [prepare,read,bad]

variable {L : Layout P F} {s : State} {m : Machine P F} {live : Finset Reg}

theorem store_action (width : Width) (region : Region) (base : Reg) (d : BitVec 32) (src : Operand)
    (inputs : Holds L s m (insert base (needed src))) :
    match prepare (s.regions region) width d (L base) (operand L src) m with
    | .unplaced => False
    | .refused => store s width region base d src = .error .invalidInput
    | .put a bs => store s width region base d src = .ok (s.storeBytes a bs) := by
  have ptr := inputs base (Finset.mem_insert_self ..)
  have read := operand_read (src := src) (inputs.restrict (Finset.subset_insert ..))
  cases h : destination (s.regions region) (s.registers base) d width <;>
    simp [prepare,ptr,h,read,store]

variable [DecidableEq P] [DecidableEq F]

/-- The clobber list is chosen *after* computing the physical address.
A store cannot invalidate its own operands during their capture. -/
theorem commit_store {a : ℕ} {bs : List (BitVec 8)}
    {width : Width} {region : Region} {base : Reg} {d : BitVec 32} {src : Operand}
    {toReg : Reg → P}
    (inputs : Holds L s m (insert base (needed src)))
    (data : m.memory = s.memory) (h : Holds L s m live)
    (selected : prepare (s.regions region) width d (L base) (operand L src) m = .put a bs)
    (distinct : Set.InjOn toReg (risk L m live (byteKeys a bs.length) : Set Reg))
    (fresh : ∀ r ∈ risk L m live (byteKeys a bs.length),
      ∀ v ∈ live, Key.reg (toReg r) ∉ (L v).uses m) :
    ∃ B n t, save toReg (order (risk L m live (byteKeys a bs.length))) L m = some (B,n) ∧
      store s width region base d src = .ok t ∧
      (n.putBytes a bs).memory = t.memory ∧ Holds B t (n.putBytes a bs) live := by
  have ptr := inputs base (Finset.mem_insert_self ..)
  have read := operand_read (src := src) (inputs.restrict (Finset.subset_insert ..))
  cases ok : destination (s.regions region) (s.registers base) d width with
  | none => simp [prepare,ptr,ok] at selected
  | some addr =>
    simp [prepare,ptr,ok,read] at selected
    obtain ⟨rfl,rfl⟩ := selected
    simp only [unpackBytes_length] at fresh distinct ⊢
    exact store_survivors src h data ok distinct fresh

def Machine.putFlag (m : Machine P F) (f : F) (b : Bool) : Machine P F :=
  {m with flag := Function.update m.flag f b}

omit [DecidableEq P] in
theorem flag_write (m : Machine P F) (f : F) (b : Bool) :
    Writes m (m.putFlag f b) {.flag f} := by
  intro k outside
  cases k with
  | flag g =>
    have diff : g ≠ f := by simpa using outside
    simp [Same,Machine.putFlag,diff]
  | reg | byte => rfl

open MaskedBranch

def branchBit (sense : Sense) (f : F) : Place P F :=
  (View.flag f).map fun bit => some (booleanWord (sense.taken bit))

omit [DecidableEq P] in
/-- Keep the flag as the logical Boolean, including across a gap in
which the consumers of that Boolean have not yet executed. -/
theorem bit_test {tmp dst : Reg} (sense : Sense) (f : F) (x mask : Word)
    (before : Holds L s m (live.erase dst)) (dead : tmp ∉ live.erase dst)
    (kept : Protected L m (live.erase dst) {.flag f}) :
    let bit := test x mask
    Holds (Function.update L dst (branchBit sense f))
      ((s.write tmp (x &&& mask)).write dst (booleanWord (sense.taken bit)))
      (m.putFlag f bit) live := by
  intro bit
  have base : Holds L (s.write tmp (x &&& mask)) m (live.erase dst) := by
    intro v hv
    have away : v ≠ tmp := fun e => dead (e ▸ hv)
    simpa only [State.write,Function.update_of_ne away] using before v hv
  apply assign base (flag_write m f bit) kept
  simp [branchBit,View.map,View.flag,Machine.putFlag]

omit [DecidableEq P] in
/-- The Boolean can be live at the selected continuation. Only the
discarded masked word needs to be dead there. -/
theorem bit_branch (sense : Sense) (f : F) (x : Reg) (k : Operand) (tmp dst : Reg)
    (yes no : Stmt) (out : Finset Reg)
    (before : Holds L s m ((liveBefore yes out ∪ liveBefore no out).erase dst))
    (dead : tmp ∉ (liveBefore yes out ∪ liveBefore no out).erase dst)
    (kept : Protected L m ((liveBefore yes out ∪ liveBefore no out).erase dst) {.flag f})
    (data : m.memory = s.memory) :
    let a := s.registers x
    let b := BinaryOperand.value s k
    let bit := test a b
    let t := (s.write tmp (a &&& b)).write dst (booleanWord (sense.taken bit))
    let state := readback t (Function.update L dst (branchBit sense f)) (m.putFlag f bit)
    Observes out (ordinary sense x k tmp dst yes no s)
      (execute state (if sense.taken bit then yes else no)) := by
  intro a b bit t state
  change Observes out (execute (s.write tmp (a &&& b)) (compare sense tmp dst yes no))
    (execute state _)
  rw [compare_exec sense tmp dst yes no s a b]
  have holds := bit_test sense f a b before dead kept
  exact continue_at _ out (holds.restrict (by split <;> simp)) data

end Mettapedia.Machines.TIsa.Places
