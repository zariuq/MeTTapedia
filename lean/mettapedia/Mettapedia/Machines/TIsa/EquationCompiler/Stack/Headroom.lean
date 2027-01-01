module

public import Mettapedia.Machines.TIsa.EquationCompiler.Stack.Execution

/-!
# A finite headroom bound for suspended calls

Each turn can push several continuations before reaching a back edge.
An arm that starts after a return can require a different number of
entries. The maximum here includes the code reached on return.
It is an upper bound for capacity planning. The executor checks space
at each actual push, so a shorter arm can run with less.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Machines.TIsa.EquationCompiler.Stack

variable {m d : Nat} {J : Nat → Type}

def demand : {d : Nat} → Tree J d → Nat
  | _, .choose _ _ a b => max (demand a) (demand b)
  | _, .assign _ b => demand b
  | _, .wait a b => max (demand a + 1) (demand b)
  | _, _ => 0

theorem return_demand {b : Tree J d} {p : Path} {k : ReturnSite J}
    (hit : lookup b p = some k) : demand k.body ≤ demand b := by
  induction b generalizing p with
  | answer | other | again => cases p <;> simp [lookup] at hit
  | assign a b ih =>
    rcases p with _|⟨_|_,p⟩ <;> simp only [lookup,reduceCtorEq] at hit
    exact ih hit
  | choose _ _ a b ha hb =>
    rcases p with _|⟨_|_,p⟩ <;> simp only [lookup,reduceCtorEq] at hit
    · exact le_max_of_le_left (ha hit)
    · exact le_max_of_le_right (hb hit)
  | wait a b ha hb =>
    rcases p with _|⟨_|_,p⟩ <;> simp only [lookup] at hit
    · cases hit; exact le_max_right ..
    · exact le_max_of_le_left (Nat.le_succ_of_le (ha hit))
    · exact le_max_of_le_right (hb hit)

def Within (top : Nat) (e : Event m) :=
  e ≠ .full ∧ ∀ z, e = .next z → z.next ≤ top

theorem Within.weaken {a b : Nat} {e : Event m} (small : Within a e) (le : a ≤ b) :
    Within b e := ⟨small.1,fun z hit => (small.2 z hit).trans le⟩

theorem Within.send {z : Bank m} (v : Word) (k : Nat) :
    Within (z.next + k) (Stack.send z v) := by
  rw [Stack.send]
  split <;> simp [Within]

theorem execute_bound (r : Route) (f : FunctionBody m) (limit : Nat)
    (b : Phrase m d) (p : Path) (x : Env d) (old : Nat) (z : Bank m)
    (room : z.next + demand b * stride f ≤ limit) :
    Within (z.next + demand b * stride f) (execute r f limit b p x old z) := by
  induction b generalizing p old z with
  | answer e =>
    rw [execute]
    cases e.eval x with
    | none => simp [Within]
    | some v => exact Within.send v _
  | other => simp [execute,Within]
  | choose t truth a b yes no =>
    rw [execute]
    rw [demand] at room ⊢
    cases t.eval x with
    | none => simp [Within]
    | some v =>
      cases h : truth v with
      | false =>
        simp only [h,Bool.false_eq_true,↓reduceIte]
        have le := Nat.add_le_add_left (Nat.mul_le_mul_right (stride f)
          (le_max_right (demand a) (demand b))) z.next
        exact (no _ _ _ _ (le.trans room)).weaken le
      | true =>
        simp only [h,↓reduceIte]
        have le := Nat.add_le_add_left (Nat.mul_le_mul_right (stride f)
          (le_max_left (demand a) (demand b))) z.next
        exact (yes _ _ _ _ (le.trans room)).weaken le
  | assign a b ih =>
    rw [execute]
    cases a.eval x with
    | none => simp [Within]
    | some v => exact ih _ _ _ _ room
  | again args =>
    rw [execute]
    cases operands args x <;> simp [Within,demand]
  | wait a b ih _ =>
    rw [demand] at room ⊢
    have le := Nat.mul_le_mul_right (stride f) (le_max_left (demand a+1) (demand b))
    rw [Nat.succ_mul] at le
    rw [execute,ite_eq_left (show z.next + stride f ≤ limit by omega)]
    have fits : (save r f z p x old).next + demand a * stride f ≤
        z.next + max (demand a+1) (demand b) * stride f := by
      change z.next + stride f + demand a * stride f ≤ _
      omega
    exact (ih _ _ _ _ (fits.trans room)).weaken fits

def allowance (f : FunctionBody m) := demand f * stride f

theorem Packed.target {r : Route} {f : FunctionBody m} {k : Pending m}
    {ks : List (Pending m)} {base : Nat} {mem : Memory}
    (stored : Packed r f (k :: ks) base mem) :
    lookup f k.place.reverse = some k.site := by
  cases stored; assumption

theorem tick_bound {r : Route} {f : FunctionBody m} {job : Job m} {z : Bank m}
    (safe : Admitted r f) (here : Holds r f job z) (limit : Nat)
    (room : z.next + allowance f ≤ limit) :
    Within (z.next + allowance f) (tick r f limit z) := by
  cases here with
  | call _ dst _ =>
    rw [tick,ite_eq_left dst]
    exact execute_bound _ _ _ _ _ _ _ _ room
  | @resume k v ks z stored dst _ =>
    obtain ⟨_,nz,found,_,_,_⟩ := stored.pop safe
    have le : z.next - stride f + demand k.site.body * stride f ≤ z.next + allowance f :=
      Nat.add_le_add (Nat.sub_le ..) (Nat.mul_le_mul_right _ (return_demand stored.target))
    simp only [tick,dst,nz,↓reduceIte,found]
    exact (execute_bound r f limit k.site.body (true::k.place)
      (extend (load z.data (z.next-stride f) k.site.depth) z.value) k.site.depth
      {z with dest := r.tag f k.place, next := z.next-stride f} (le.trans room)).weaken le

end Mettapedia.Machines.TIsa.EquationCompiler.Stack
