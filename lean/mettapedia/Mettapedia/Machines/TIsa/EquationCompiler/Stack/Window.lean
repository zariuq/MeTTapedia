module

public import Mettapedia.Machines.TIsa.EquationCompiler.Stack.Growth
public import Mettapedia.Machines.TIsa.EquationCompiler.WordSpan

/-!
# A single check for each pushed entry

The last word is the destination. It is always written, even if the
entire lexical prefix is retained. The same check as for that last
word therefore suffices for every new local. On return a nonempty
well-packed stack justifies the whole preceding record.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Machines.TIsa.EquationCompiler.Stack

open WordSpan WordExecution

variable {m : Nat} {f : FunctionBody m} {r : Route}
  {cap : Capability} {limit base : Nat} {z : Bank m}

def allowed (cap : Capability) (base i : Nat) :=
  Access cap (pointer cap base) (offset i) 8 (addr cap (base+i))

/-- The order or sparsity of the local writes does not matter. -/
theorem push_window (region : RegionFits cap limit) (small : 8 * stride f ≤ 2^31)
    {d : Nat} (fits : d ≤ capacity f) (old : Nat) :
    form cap base (stride f) = some (addr cap base) ↔
      (∀ i ∈ fresh d old, allowed cap base i.val) ∧ allowed cap base (capacity f) := by
  constructor
  · intro formed
    have access := (one_check region small).mp formed
    exact ⟨fun i _ => access _ ((Nat.le_of_lt i.isLt).trans fits),access _ le_rfl⟩
  · rintro ⟨_,tag⟩
    exact (form_iff region small).mpr ((last_iff region small).mp tag)

theorem push_test (region : RegionFits cap limit) (small : 8 * stride f ≤ 2^31) :
    form cap base (stride f) = some (addr cap base) ↔ base + stride f ≤ limit :=
  form_iff region small

theorem pop_window (region : RegionFits cap limit) (small : 8 * stride f ≤ 2^31)
    {k : Pending m} {ks : List (Pending m)} {mem : Memory}
    (stored : Packed r f (k::ks) base mem) (high : base ≤ limit) :
    let start := base - stride f
    start + capacity f = base - 1 ∧ allowed cap start (capacity f) ∧
      ∀ i : Fin k.site.depth, allowed cap start i.val := by
  have height := stored.height
  rw [List.length_cons,Nat.succ_mul] at height
  have fits := (listed stored.target).2
  have cover : base - stride f + stride f ≤ limit := by omega
  have all := (one_check region small).mp ((form_iff region small).mpr cover)
  exact ⟨by unfold stride at *; omega,all _ le_rfl,fun i =>
    all _ ((Nat.le_of_lt i.isLt).trans fits)⟩

/-- At each paid entry the public headroom test is strong enough for
the entire sequence of pushes on the chosen path. -/
theorem all_pushes (region : RegionFits cap limit) (small : 8 * stride f ≤ 2^31)
    (room : z.next + allowance f ≤ limit) (i : Nat) (here : i < demand f) :
    let start := z.next + i * stride f
    form cap start (stride f) = some (addr cap start) ∧
      ∀ j ≤ capacity f, allowed cap start j := by
  have upper := Nat.mul_le_mul_right (stride f) here
  rw [Nat.succ_mul] at upper
  have enough : z.next + i * stride f + stride f ≤ limit := by
    unfold allowance at room
    omega
  have first := (form_iff region small).mpr enough
  exact ⟨first,(one_check region small).mp first⟩

end Mettapedia.Machines.TIsa.EquationCompiler.Stack
