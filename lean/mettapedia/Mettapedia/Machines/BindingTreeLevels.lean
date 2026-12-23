module

public import Mettapedia.Machines.BindingTreeFanout

/-!
# Direct lookup for names known to be their introduction levels

A contiguous sequence of fresh levels permits arithmetic lookup with
the current depth alone. Shadowing or selecting keys by level when
type participates in identity needs a richer frame.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Machines.Delayed.BindingTrees.Abstraction

def levels (d : Nat) : Frame Nat :=
  ⟨d,fun x => if x < d then some x else none⟩

theorem levels_zero : levels 0 = Frame.empty := by
  simp [levels,Frame.empty]

theorem levels_next (d : Nat) : (levels d).push d = levels (d+1) := by
  dsimp only [Frame.push,levels]
  congr 1
  funext k
  by_cases same : k = d
  · subst k; simp
  by_cases small : k < d
  · simp [small,same,show k < d+1 by omega]
  · simp [small,same,show ¬ k < d+1 by omega]

theorem levels_range (d : Nat) :
    (levels d).Represents (List.range d).reverse := by
  induction d with
  | zero => rw [levels_zero]; exact Frame.represents_empty
  | succ d ih =>
    rw [List.range_succ,List.reverse_append,← levels_next]
    exact ih.push d

theorem direct_index (d x : Nat) :
    find x (List.range d).reverse = if x < d then some (d-1-x) else none := by
  rw [← (levels_range d).locate]
  by_cases lt : x < d <;> simp [Frame.place,levels,lt]

namespace Interleaved

def direct : Algebra (Nat → Image) where
  name x d := ⟨if x < d then .idx (d-1-x) else free x,1,1⟩
  join a b d := (a d).join (b d)
  wrap shared _ body d := Image.layer shared (body (d+1))

theorem direct_name (x d : Nat) : direct.name x d = delayed.name x (levels d) := by
  by_cases lt : x < d <;> simp [direct,delayed,Builder.named,Frame.place,levels,lt]

theorem direct_chain (n d : Nat) : chain direct n d = chain delayed n (levels d) := by
  induction n with
  | zero => exact direct_name _ _
  | succ n ih =>
    change (chain direct n d).join (direct.name (n+1) d) =
      (chain delayed n (levels d)).join (delayed.name (n+1) (levels d))
    rw [ih,direct_name]

theorem direct_layers {a : Nat → Image} {b : Suspended}
    (base : ∀ d, a d = b (levels d)) (shared : Bool) (start n : Nat) :
    layers direct shared (List.range' start n) a start =
      layers delayed shared (List.range' start n) b (levels start) := by
  induction n generalizing start with
  | zero => exact base _
  | succ n ih =>
    change Image.layer shared (layers direct shared (List.range' (start+1) n) a (start+1)) =
      Image.layer shared (layers delayed shared (List.range' (start+1) n) b ((levels start).push start))
    rw [levels_next,ih]

theorem direct_program (shared : Bool) (n : Nat) :
    program direct shared n 0 = program delayed shared n .empty := by
  rw [program,program,List.range_eq_range',← levels_zero]
  exact direct_layers (direct_chain n) shared 0 (n+1)

theorem direct_correct (shared : Bool) (n : Nat) :
    (program direct shared n 0).value = (program eager shared n).value ∧
    (program direct shared n 0).visits = 3*n+1 + (n+1)*cost shared := by
  rw [direct_program]
  exact ⟨(counts shared n).1,(counts shared n).2.1⟩

/-- An unrelated key at the same depth must stay free. -/
theorem skipped_level :
    (direct.wrap true 1 (direct.name 0) 0).value ≠
      (eager.wrap true 1 (eager.name 0)).value := by nofun

theorem repeated_level :
    (direct.wrap true 0 (direct.wrap true 0 (direct.name 0)) 0).value ≠
      (eager.wrap true 0 (eager.wrap true 0 (eager.name 0))).value := by nofun

end Interleaved

end Mettapedia.Machines.Delayed.BindingTrees.Abstraction

