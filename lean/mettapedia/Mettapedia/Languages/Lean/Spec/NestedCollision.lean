module

public import Mettapedia.Languages.Lean.Spec.NestedNameHistory
public import Mettapedia.Languages.Lean.Spec.NestedRealized

/-!
# A single nested application with a finite occupied suffix range

This controls the actual source scan. It separates the search bound
for a fresh name from the independent bound on queue visits. The
first failure occurs during registration of a single specialized
copy, while the successful queue contains one item.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.Lean.Spec.Nested.NameControl

def requested (n : Nat) : Request := ⟨key,candidate `Empty (n+1)⟩
def assigned (n : Nat) : Queue := ⟨[requested n],n+2⟩

private theorem register_empty (n f : Nat) :
    (register (base n) f key).run {} =
    (do
      let q ← enqueue (base n) f key [`Empty] {}
      return (← resolve q.requests key,q)) := by
  with_unfolding_all rfl

theorem overrun (n : Nat) :
    (register (base n) n key).run {} = .error .exhausted := by
  rw [register_empty,blocked]
  rfl

theorem enough (n : Nat) :
    (register (base n) (n+1) key).run {} =
      .ok (candidate `Empty (n+1),assigned n) := by
  rw [register_empty,picked]
  rfl

def input : Telescope :=
  ⟨`Tree.node,[],1,.forallE nested (.const `Tree [])⟩

private theorem initial_scan :
    (tree.types.map (sourceRow tree)).flatMap Row.ctors = [input] := by rfl

private theorem initial (n : Nat) :
    occurrence (base n) tree 0 nested = .ok (some ⟨key,[]⟩) := by
  with_unfolding_all rfl

theorem gather_blocked (n : Nat) :
    gather (base n) tree n = .error .exhausted := by
  rw [gather,initial_scan,scan]
  have first := overrun n
  unfold input nested
  simp only [walk,show occurrence (base n) tree 0 (.app (.const `Empty [])
    (.const `Tree [])) = .ok (some ⟨key,[]⟩) from initial n,
    StateT.run_bind,first]
  rfl

theorem expand_blocked (n : Nat) (eqL : List Equation) :
    expand (base n) n tree true .safe eqL .strictNeverZero = .error .exhausted := by
  rw [expand,ite_eq_left source_shape,gather_blocked]
  rfl

theorem gather_enough (n : Nat) :
    gather (base n) tree (n+1) = .ok [requested n] := by
  rw [gather,initial_scan]
  refine bind_ok.mpr ⟨assigned n,?_,?_⟩
  · rw [scan]
    have first := enough n
    unfold input nested
    simp only [walk,show occurrence (base n) tree 0 (.app (.const `Empty [])
      (.const `Tree [])) = .ok (some ⟨key,[]⟩) from initial n,
      StateT.run_bind,first]
    rfl
  · rw [close]
    change (do
      let d ← load (base n) tree (requested n)
      let q ← scan (base n) tree (n+1) d.row.ctors (assigned n)
      close (base n) tree (n+1) n 1 q) = _
    have loaded : load (base n) tree (requested n) =
        .ok ⟨⟨key,[]⟩,⟨candidate `Empty (n+1),type0,[],.succ .zero,[]⟩⟩ := by
      rw [requested,label]
      with_unfolding_all rfl
    rw [loaded]
    cases n <;> rfl

end Mettapedia.Languages.Lean.Spec.Nested.NameControl
