module

public import Mettapedia.Languages.Lean.Spec.NestedProbeBound
public import Mettapedia.Languages.Lean.Spec.NestedNameAdmission
import all Init.Meta.Defs
import all Init.Data.Repr

/-!
# Four independent stopping points on one declared history

The suffix loop and queue keep their common exhausted outcome.
Row inference and replay retain their distinct existing outcomes.
Increasing just the suffix allowance leaves the three other
bounds small and recovers the actual accepted declaration.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.Lean.Spec.Nested

theorem Budget.requests_exact {a : Budget} {E : Env} {src : InductDecl} {rs : List Request} :
    a.requests E src = .ok rs ↔
      (∃ q, scan E src a.probes ((src.types.map (sourceRow src)).flatMap Row.ctors) {} = .ok q ∧
        Visits E src a.probes 0 q rs) ∧ rs.length ≤ a.visits := by
  rw [Budget.requests]
  constructor
  · intro ok
    obtain ⟨q,front,tail⟩ := bind_ok.mp ok
    obtain ⟨steps,capacity⟩ := (close_exact (Nat.zero_le _)).mp tail
    exact ⟨⟨q,front,steps⟩,by simpa using capacity⟩
  · rintro ⟨⟨q,front,steps⟩,capacity⟩
    exact bind_ok.mpr ⟨q,front,steps.run (by simpa using capacity)⟩

namespace NameControl

def run (a : Budget) := a.run (base 256) [] [emptyDecl] tree true .strictNeverZero

theorem first_probe (f r : Nat) :
    run ⟨256,256,f,r⟩ = .error .exhausted := by
  have blocked : (Budget.mk 256 256 f r).requests (base 256) tree = .error .exhausted :=
    gather_blocked 256
  rw [run,Budget.run,Budget.generate,ite_eq_left source_shape,blocked]
  rfl

theorem queue_stop (f r : Nat) :
    run ⟨257,0,f,r⟩ = .error .exhausted := by
  obtain ⟨⟨q,initial,path⟩,_⟩ := gather_exact.mp (gather_enough 256)
  have nonempty : q.requests ≠ [] := by
    intro bad
    have answer := path.run (remaining := 1) (Nat.le_refl _)
    rw [close,bad] at answer
    cases answer
  have inactive : 0 ≠ q.requests.length := fun eq =>
    nonempty (List.length_eq_zero_iff.mp eq.symm)
  have blocked : (Budget.mk 257 0 f r).requests (base 256) tree = .error .exhausted := by
    rw [Budget.requests]
    change (do
      let q ← scan (base 256) tree 257 ((tree.types.map (sourceRow tree)).flatMap Row.ctors) {}
      close (base 256) tree 257 0 0 q) = _
    rw [initial]
    exact (show close (base 256) tree 257 0 0 q = _ by
      rw [close,ite_eq_right inactive])
  rw [run,Budget.run,Budget.generate,ite_eq_left source_shape,blocked]
  rfl

private theorem queue (f r : Nat) :
    (Budget.mk 257 1 f r).requests (base 256) tree = .ok [requested 256] :=
  Budget.requests_exact.mpr ⟨(gather_exact.mp (gather_enough 256)).start,Nat.le_refl _⟩

theorem row_stop (r : Nat) :
    run ⟨257,1,0,r⟩ = .error .inference := by
  rw [run,Budget.run,Budget.generate,ite_eq_left source_shape,queue]
  with_unfolding_all rfl

set_option maxRecDepth 8192 in
private theorem enoughRows (r : Nat) :
    (Budget.mk 257 1 24 r).generate (base 256) tree true [] .strictNeverZero = .ok (result 256) := by
  rw [Budget.generate,ite_eq_left source_shape,queue]
  with_unfolding_all rfl

set_option maxRecDepth 8192 in
theorem replay_stop : run ⟨257,1,24,0⟩ = .ok .out := by
  rw [run,Budget.run,enoughRows]
  with_unfolding_all rfl

set_option maxRecDepth 8192 in
theorem success : run ⟨257,1,24,24⟩ = .ok (.ok (result 256)) := by
  rw [run,Budget.run,enoughRows]
  with_unfolding_all rfl

theorem recovered :
    check (base 256) [] [emptyDecl] tree 257 true .strictNeverZero = .ok (.ok (result 256)) :=
  Budget.recovery (a := ⟨257,1,24,24⟩) (E := base 256) (eqL := [])
    (prior := [emptyDecl]) (src := tree) (ext := true) (pg := .strictNeverZero)
    (x := .ok (.ok (result 256))) success (by simp [Settled])

end NameControl

end Mettapedia.Languages.Lean.Spec.Nested
