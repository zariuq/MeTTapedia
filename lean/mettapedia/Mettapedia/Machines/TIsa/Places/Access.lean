module

public import Mettapedia.Machines.TIsa.Places.Save
public import Mettapedia.Machines.TIsa.EntryValidity

/-!
# Address arithmetic and the time of a load

The source checks region mode and bounds in program order. In backed
memory this suffices for deferring a non-Boolean load. A Boolean word
can also fail its value check, so it must be inspected at the issue point
unless a separate argument already rules that out. A successful delayed
read remains a dependency on both the address calculation and the bytes.

An address with a negative displacement is subject to both source checks.
A final address in range cannot excuse an invalid intermediate pointer.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Machines.TIsa.Places

open SourceSyntax WordExecution EntryValidity

variable {P F : Type*} [DecidableEq P] [DecidableEq F]

private theorem formed_int {r : ByteRange} {p i s n : ℕ} {d : Int}
    (h : checkedAddress? r p i s d = some n) : (n : Int) = addressTarget p i s d := by
  obtain ⟨ok,rfl⟩ := (checkedAddress?_iff _ _ _ _ _ _).mp h
  rcases ok with ⟨_,_,_,_,_,_,_,_,pos,_⟩
  exact Int.toNat_of_nonneg pos

theorem formed {r : ByteRange} {p i s n : ℕ} {d : Int}
    (h : MemoryInstructions.address? r p i s d = some n) :
    (n : Int) = p + (i : Int) * 2 ^ s + d := by
  obtain ⟨middle,a,b⟩ := (MemoryInstructions.address?_iff _ _ _ _ _ _).mp h
  have x := formed_int a
  have y := formed_int b
  simp [addressTarget,addressSum] at x y
  rw [y,x]

theorem address_get {r : ByteRange} {base idx : View P F Word}
    {m : Machine P F} {scale : Fin 4} {d : BitVec 32} {n : ℕ}
    (h : MemoryInstructions.address? r (base.get m).toNat (idx.get m).toNat scale.val
      d.toInt = some n) :
    (address base idx scale d).get m = BitVec.ofNat 64 n := by
  change BitVec.ofInt 64 _ = _
  rw [← formed h, BitVec.ofInt_natCast]

def displaced (pointer : View P F Word) (d : BitVec 32) : View P F Word :=
  pointer.map fun v => BitVec.ofInt 64 ((v.toNat : Int) + d.toInt)

omit [DecidableEq P] [DecidableEq F] in
theorem displaced_get {cap : Capability} {pointer : View P F Word}
    {m : Machine P F} {d : BitVec 32} {width n : ℕ}
    (h : cap.access? (pointer.get m) d width = some n) :
    ((displaced pointer d).get m).toNat = n := by
  simp only [Capability.access?,Memory.access?, Option.bind_eq_bind,Option.bind_eq_some_iff] at h
  obtain ⟨i,step,offset⟩ := h
  have low := (checkedAddress_in_capability _ _ _ _ _ _ step).1
  have limit := (checkedAddress_no_wrap _ _ _ _ _ _ step).2.2
  have exactAddr := formed_int step
  have parsed := (ByteRange.access?_iff _ _ _ _).mp offset
  have eq : n = i := by
    rw [parsed.2.2.2, Nat.add_sub_of_le low]
  simp [addressTarget,addressSum] at exactAddr
  change (BitVec.ofInt 64 _).toNat = n
  rw [← exactAddr,BitVec.ofInt_natCast,BitVec.toNat_ofNat,Nat.mod_eq_of_lt limit,eq]

inductive Issue (P F : Type*) where
  | refused
  | now (checked : Word)
  | later (v : Place P F)

/-- Non-Boolean selection examines the pointer and capability alone.
In particular, no dummy read of the value is needed to form its place. -/
def issue (cap : Capability) (ty : TypeTag) (width : Width) (d : BitVec 32)
    (pointer : View P F Word) (m : Machine P F) : Issue P F :=
  if cap.mode = .absent then .refused else
  match cap.access? (pointer.get m) d width.bytes with
  | none => .refused
  | some _ =>
    let v := memory ty width (displaced pointer d)
    if ty = .boolean then
      match v.get m with
      | none => .refused
      | some x => .now x
    else .later v

/-- At the instruction boundary, a delayed place is already readable.
This is stronger than allowing a failed read later in the continuation. -/
def Issued (s : State) (dst : Reg) (m : Machine P F) (action : Issue P F)
    (actual : Except ExitStatus State) : Prop :=
  match action with
  | .refused => actual = .error .invalidInput
  | .now x => actual = .ok (s.write dst x)
  | .later v => ∃ x, v.get m = some x ∧ actual = .ok (s.write dst x)

theorem ordered_load (s : State) (m : Machine P F) (pointer : View P F Word)
    (ty : TypeTag) (width : Width) (region : Region) (dst base : Reg) (d : BitVec 32)
    (backed : Backed s) (data : m.memory = s.memory)
    (addr : pointer.get m = s.registers base) :
    Issued s dst m (issue (s.regions region) ty width d pointer m)
      (instruction s (.load ty width region dst base d)) := by
  by_cases absent : (s.regions region).mode = .absent
  · simp [issue, absent, Issued, instruction]
  cases access : (s.regions region).access? (s.registers base) d width.bytes with
  | none => simp [issue,absent,addr,access,Issued,instruction]
  | some a =>
    have actual : (s.regions region).access? (pointer.get m) d width.bytes = some a := by
      rwa [addr]
    obtain ⟨word,loaded,step⟩ := load_backed s backed ty width region dst base d a absent access
    have read : (memory ty width (displaced pointer d)).get m =
        MemoryInstructions.checkedWord ty word := by
      rw [memory_get,displaced_get actual,data]
      change (s.read a width.bytes).bind _ = _
      rw [loaded]
      rfl
    by_cases isBool : ty = .boolean
    · simp only [issue,absent,↓reduceIte,actual, isBool]
      subst ty
      cases checked : MemoryInstructions.checkedWord .boolean word <;>
        simp [read, checked, step, Issued]
    · have good : MemoryInstructions.checkedWord ty word ≠ none := by
        simp [MemoryInstructions.checkedWord_none_iff, isBool]
      obtain ⟨x,ok⟩ := Option.ne_none_iff_exists'.mp good
      simp [issue,absent,actual,isBool,Issued,read,ok,step]

omit [DecidableEq P] [DecidableEq F] in
/-- Selection of the very same delayed view remains valid at the next
operation, even if the pointer register was also the destination. -/
theorem later_holds {s t : State} {m : Machine P F} {L : Layout P F}
    {live : Finset Reg} {dst : Reg} {v : Place P F}
    (before : Holds L s m (live.erase dst)) (issued : Issued s dst m (.later v) (.ok t)) :
    Holds (Function.update L dst v) t m live := by
  obtain ⟨x,read,eq⟩ := issued
  cases eq
  exact delay before read

end Mettapedia.Machines.TIsa.Places
