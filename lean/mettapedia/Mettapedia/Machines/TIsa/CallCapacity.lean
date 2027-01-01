module

public import Mettapedia.Machines.TIsa.Footprint

/-!
# The capacity of a call is independent of the high-water mark

A cached region may be larger than this call is allowed to use. The length
exported to the target is bounded by the backing allocation, the program
limit and the call limit. A growth policy may ask for more room to reduce
future allocations. That request cannot change which accesses are legal.

Sizes in the proofs are naturals. `room_iff` supplies the subtraction form
of the guard to avoid even a temporary overflowing addition. The result
about retry assumes a successful allocator, not unlimited physical memory.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Machines.TIsa.CallCapacity

/-- Absence and a hard zero allowance are different. -/
def bound (limit : Option ℕ) (size : ℕ) :=
  match limit with
  | none => size
  | some cap => min size cap

def Allows (limit : Option ℕ) (n : ℕ) : Prop := ∀ cap, limit = some cap → n ≤ cap

@[simp] theorem bound_iff (limit : Option ℕ) (size n : ℕ) :
    n ≤ bound limit size ↔ n ≤ size ∧ Allows limit n := by
  cases limit <;> simp [bound,Allows,le_min_iff]

structure Policy where
  program : Option ℕ
  invocation : Option ℕ

namespace Policy

variable (p : Policy)

def permits (n : ℕ) := Allows p.program n ∧ Allows p.invocation n
def expose (backing : ℕ) := bound p.invocation (bound p.program backing)

theorem maximal (b n : ℕ) : n ≤ p.expose b ↔ n ≤ b ∧ p.permits n := by
  simp [expose, permits, and_assoc]

theorem within (b : ℕ) : p.expose b ≤ b ∧ p.permits (p.expose b) :=
  (p.maximal _ _).mp le_rfl

theorem idempotent (b : ℕ) : p.expose (p.expose b) = p.expose b := by
  exact Nat.le_antisymm (p.within _).1 ((p.maximal _ _).mpr ⟨le_rfl,(p.within b).2⟩)

def window (physical : ByteRange) : ByteRange :=
  ⟨physical.base,p.expose physical.length⟩

theorem window_valid (physical : ByteRange) (ok : physical.valid64) :
    (p.window physical).valid64 := by
  have within := (p.within physical.length).1
  have bounds : physical.base < 2 ^ 64 ∧ physical.stop ≤ 2 ^ 64 := of_decide_eq_true ok
  apply decide_eq_true
  refine ⟨bounds.1,?_⟩
  exact Nat.le_trans (Nat.add_le_add_left within physical.base) bounds.2

/-- Exact, including a zero-length access at the region's end. -/
theorem access (physical : ByteRange) (ok : physical.valid64) (offset width a : ℕ) :
    (p.window physical).access? offset width = some a ↔
      physical.access? offset width = some a ∧ p.permits (offset + width) := by
  have ok' := p.window_valid physical ok
  simp only [ByteRange.valid64, decide_eq_true_eq] at ok ok'
  rw [ByteRange.access?_iff,ByteRange.access?_iff]
  change _ ∧ _ ∧ offset + width ≤ p.expose physical.length ∧ a = physical.base + offset ↔ _
  rw [p.maximal]
  tauto

/-- Every load and every store is protected. A check on allocation
growth alone leaves an already allocated region unconstrained. -/
theorem safe (physical : ByteRange) (offset width a : ℕ)
    (accepted : (p.window physical).access? offset width = some a) :
    offset + width ≤ physical.length ∧ p.permits (offset + width) :=
  (p.maximal _ _).mp ((ByteRange.access?_iff _ _ _ _).mp accepted).2.2.1

theorem room_iff (backing used next : ℕ) :
    used ≤ p.expose backing ∧ next ≤ p.expose backing - used ↔
      used + next ≤ backing ∧ p.permits (used + next) := by
  rw [← p.maximal]
  omega

/-- Grow only when needed. The allocator can round up, preallocate
or reuse its current buffer. Its private capacity need not be visible. -/
def reserve (grow : ℕ → ℕ) (backing requested : ℕ) : ℕ :=
  if requested ≤ backing then backing else grow requested

theorem enough (grow : ℕ → ℕ) (success : ∀ req, req ≤ grow req) (b n : ℕ) :
    n ≤ reserve grow b n := by
  unfold reserve
  split
  · assumption
  · exact success _

theorem after_reserve (grow : ℕ → ℕ) (success : ∀ req, req ≤ grow req)
    (backing requested : ℕ) :
    requested ≤ p.expose (reserve grow backing requested) ↔ p.permits requested := by
  rw [p.maximal, and_iff_right (enough _ success _ _)]

/-- A trace lists successive *required extents*, which may shrink after
popping a frame or collecting dead cells. Retry the current request once
after successful growth, keeping the prior backing for the next turn. -/
def admitted (grow : ℕ → ℕ) : ℕ → List ℕ → Bool
  | _, [] => true
  | b, n :: ns =>
    let next := reserve grow b n
    decide (n ≤ p.expose next) && admitted grow next ns

theorem all_steps (grow : ℕ → ℕ) (success : ∀ req, req ≤ grow req)
    (b : ℕ) (needs : List ℕ) :
    p.admitted grow b needs = true ↔ ∀ n ∈ needs, p.permits n := by
  induction needs generalizing b with
  | nil => simp [admitted]
  | cons n ns ih =>
    simp only [admitted,Bool.and_eq_true,decide_eq_true_eq,p.after_reserve grow success,
      ih,List.forall_mem_cons]

theorem warm_cold (g h : ℕ → ℕ) (alloc : ∀ n, n ≤ g n) (alloc' : ∀ n, n ≤ h n)
    (b c : ℕ) (needs : List ℕ) :
    p.admitted g b needs = p.admitted h c needs := by
  apply Bool.eq_iff_iff.mpr
  rw [p.all_steps g alloc,p.all_steps h alloc']

end Policy

namespace Controls

def first : Policy := ⟨none,some 4096⟩

/-- A grow-only test is bypassed by a previously cached allocation. -/
def growthOnly (b n cap : ℕ) : Bool := decide (n ≤ b ∨ n ≤ cap)

theorem cached :
    growthOnly 0 24600 4096 = false ∧ growthOnly 32768 24600 4096 = true ∧
    first.admitted (fun n => 2 * n) 32768 [4096,24600] = false ∧
    first.admitted (fun n => 2 * n) 0 [4096,24600] = false := by decide

theorem round_up :
    first.admitted (fun _ => 8192) 0 [4095,4096] = true ∧
    first.admitted (fun _ => 8192) 0 [4095,4097] = false ∧
    (Policy.mk (some 512) (some 4096)).expose 8192 = 512 ∧
    (Policy.mk none (some 0)).expose 8192 = 0 := by decide

end Controls
end Mettapedia.Machines.TIsa.CallCapacity
