module

public import Mettapedia.Machines.TIsa.EquationCompiler.Groups.WordTurns
public import Mettapedia.Machines.TIsa.EquationCompiler.Stack.Headroom

/-!
# A bound for the whole family

Each turn begins either in one of the source definitions or after
one of its waiting calls. Depth measures the largest lexical record.
Demand bounds the additional number of records on one path.
Tail calls by themselves require no stack at all.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Machines.TIsa.EquationCompiler.Groups

open Stack (Env Path Bank Within demand operands)

variable {F : Type} [DecidableEq F] {sig : Signature F} {code : Family sig} {d : Nat}

theorem execute_bound (table : Table code) (f : F) (limit : Nat)
    (b : Code sig d) (p : Path) (x : Env d) (old : Nat) (z : Bank (width sig))
    (room : z.next + demand b * stride code ≤ limit) :
    Within (z.next + demand b * stride code) (execute table limit f b p x old z) := by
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
        have le := Nat.add_le_add_left (Nat.mul_le_mul_right (stride code)
          (le_max_right (demand a) (demand b))) z.next
        exact (no _ _ _ _ (le.trans room)).weaken le
      | true =>
        simp only [h,↓reduceIte]
        have le := Nat.add_le_add_left (Nat.mul_le_mul_right (stride code)
          (le_max_left (demand a) (demand b))) z.next
        exact (yes _ _ _ _ (le.trans room)).weaken le
  | assign a b ih =>
    rw [execute]
    cases a.eval x with
    | none => simp [Within]
    | some v => exact ih _ _ _ _ room
  | again args =>
    rw [execute]
    cases operands args.args x <;> simp [Within,demand]
  | wait a b ih _ =>
    rw [demand] at room ⊢
    have le := Nat.mul_le_mul_right (stride code) (le_max_left (demand a+1) (demand b))
    rw [Nat.succ_mul] at le
    rw [execute,ite_eq_left (show z.next + stride code ≤ limit by omega)]
    have fits : (save table z f p x old).next + demand a * stride code ≤
        z.next + max (demand a+1) (demand b) * stride code := by
      change z.next + stride code + demand a * stride code ≤ _
      omega
    exact (ih _ _ _ _ (fits.trans room)).weaken fits

def pushes (code : Family sig) := maximum (fun f => demand (code f)) sig.names

def perTurn (code : Family sig) := pushes code * stride code

omit [DecidableEq F] in
theorem no_stack :
    perTurn code = 0 ↔ ∀ f, demand (code f) = 0 := by
  have eq := maximum_iff (fun f => demand (code f)) sig.names 0
  rw [perTurn,stride,Nat.mul_eq_zero]
  simp only [Nat.succ_ne_zero,or_false,pushes]
  rw [← Nat.le_zero,eq]
  exact ⟨fun h f => Nat.eq_zero_of_le_zero (h f (sig.defined f)),
    fun h f _ => (h f).le⟩

omit [DecidableEq F] in
theorem need_le (f : F) : demand (code f) ≤ pushes code :=
  (maximum_iff (fun f => demand (code f)) sig.names (pushes code)).mp le_rfl _ (sig.defined f)

theorem tick_bound {table : Table code} {job : Job sig} {z : Bank (width sig)}
    (here : Represents table job z) (limit : Nat) (room : z.next + perTurn code ≤ limit) :
    Within (z.next + perTurn code) (tick table limit z) := by
  cases here with
  | @start c ks z _ tag _ =>
    rw [tick,tag,table.dispatch (entry code c.name)]
    have le := Nat.add_le_add_left (Nat.mul_le_mul_right (stride code)
      (need_le (code := code) c.name)) z.next
    exact (execute_bound table c.name limit (code c.name) [] _ 0 z (le.trans room)).weaken le
  | @resume k v ks z packed dst value =>
    obtain ⟨f,p,hit,name,_,_,_⟩ := packed.pop
    have le : z.next - stride code + demand k.body * stride code ≤ z.next + perTurn code :=
      Nat.add_le_add (Nat.sub_le ..)
        (Nat.mul_le_mul_right _ ((Stack.return_demand name).trans (need_le f)))
    simp only [tick,dst,hit,name]
    exact (execute_bound table f limit k.body (true::p)
      (Stack.extend (Stack.load z.data (z.next-stride code) k.depth) z.value) k.depth
      {z with dest := z.data (z.next-1), next := z.next-stride code} (le.trans room)).weaken le

end Mettapedia.Machines.TIsa.EquationCompiler.Groups
