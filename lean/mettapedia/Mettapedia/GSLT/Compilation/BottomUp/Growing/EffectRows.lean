module

public import Mettapedia.GSLT.Compilation.BottomUp.Growing.Effects
public import Mettapedia.GSLT.Compilation.BottomUp.Growing.Summaries

/-!
# Effect propagation after editing an occurrence

A local row contributes direct effects and the callees it can use.
Each of these is a support question. The transitive effects are
a different observation. The control at the end shows why a cycle
cannot be used to justify itself after the last direct effect goes.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.BottomUp.Growing

namespace Effects

open Mettapedia.GSLT.Dynamics.StoreReachability (Store Reach)

variable {H R : Type} (direct : R → Prop) (uses : R → H → Prop)

/-- One bit at a time. Edges run from the supporting callee
to the head that may call it. -/
def graph (tables : H → Book R) : Store H where
  root i := ∃ row ∈ tables i, direct row.2
  pointsTo j i := ∃ row ∈ tables i, uses row.2 j

theorem change {a b : H → Book R} {changed : H → Prop}
    (outside : ∀ i, ¬ changed i → a i = b i) :
    Edit (graph direct uses a) (graph direct uses b) changed := by
  constructor
  · intro i h
    simp only [graph,outside i h]
  · intro i h j
    simp only [graph,outside i h]

/-- It suffices to inspect the new row. For each bit, a change
anywhere is equivalent to gaining this bit at the edited head.
Every callee here is observed in the old solution. -/
theorem insert_iff [DecidableEq H] (tables : H → Book R) (i : H) (row : Row R) :
    let prior := graph direct uses tables
    let next := graph direct uses (Function.update tables i (row::tables i))
    Reach next = Reach prior ↔
      (direct row.2 ∨ ∃ j, uses row.2 j ∧ Reach prior j) → Reach prior i := by
  intro prior next
  have e : Edit prior next (· = i) := change direct uses fun h diff =>
    (Function.update_of_ne diff _ _).symm
  have keep (h : H) (r : Row R) (member : r ∈ tables h) :
      r ∈ (Function.update tables i (row::tables i)) h := by
    by_cases same : h = i
    · subst h
      rw [Function.update_self]
      exact List.mem_cons_of_mem _ member
    · rw [Function.update_of_ne same]
      exact member
  have extended : Adds prior next := by
    constructor
    · rintro h ⟨r,active,bit⟩
      exact ⟨r,keep h r active,bit⟩
    · rintro h l ⟨r,active,call⟩
      exact ⟨r,keep l r active,call⟩
  rw [adds_iff e extended]
  constructor
  · rintro safe (bit|⟨j,call,h⟩)
    · exact (safe i rfl).1 ⟨row,by simp,bit⟩
    · exact (safe i rfl).2 j ⟨row,by simp,call⟩ h
  · rintro ok h rfl
    constructor
    · rintro ⟨r,inRows,bit⟩
      rw [Function.update_self] at inRows
      rcases List.mem_cons.mp inRows with rfl|was
      · exact ok (.inl bit)
      · exact .root ⟨r,was,bit⟩
    · rintro j ⟨r,inRows,call⟩ live
      rw [Function.update_self] at inRows
      rcases List.mem_cons.mp inRows with rfl|was
      · exact ok (.inr ⟨j,call,live⟩)
      · exact .step live ⟨r,was,call⟩

/-- An upper test of zero counts the local contributors to a bit.
It can use the general adjustment laws at each insertion and erase. -/
def supports (bit : R → Bool) (rs : Book R) :=
  Analysis.counts (fun r => (bit r).toNat) rs 0

theorem supports_iff (bit : R → Bool) (rs : Book R) :
    0 < supports bit rs ↔ ∃ e ∈ rs, bit e.2 = true := by
  simp only [supports,Analysis.counts,List.countP_pos_iff,decide_eq_true_eq]
  apply exists_congr
  intro e
  cases h : bit e.2 <;> simp

namespace Cycle

/-- Two mutually dependent heads. Only the first ever has a direct
effect. Withdrawal deletes the seed while keeping both calls. -/
def linked (seed : Bool) : Store Bool where
  root h := h = false ∧ seed = true
  pointsTo a b := a = !b

theorem edit : Edit (linked true) (linked false) (· = false) := by
  constructor
  · intro i unedited
    simp [linked,unedited]
  · exact fun _ _ _ => Iff.rfl

theorem previously (i : Bool) : Reach (linked true) i := by
  have base : Reach (linked true) false := .root ⟨rfl,rfl⟩
  cases i
  · exact base
  · exact .step base rfl

theorem empty (i : Bool) : ¬ Reach (linked false) i := by
  intro impossible
  induction impossible with
  | root miss => exact Bool.false_ne_true miss.2
  | step _ _ ih => exact ih

/-- The old bits still solve every local recurrence after the edit.
They differ everywhere from the least solution. -/
theorem stale_fixed_point (i : Bool) :
    (Reach (linked true) i ↔ (linked false).root i ∨
      ∃ j, (linked false).pointsTo j i ∧ Reach (linked true) j) ∧
    Reach (linked true) i ∧ ¬ Reach (linked false) i := by
  exact ⟨⟨fun _ => .inr ⟨!i,rfl,previously _⟩,fun _ => previously _⟩,previously i,empty i⟩

theorem erased (i : Bool) :
    ¬ Reach (repair (linked true) (linked false) (· = false)) i :=
  fun h => empty _ ((repaired edit).mp h).2

end Cycle

end Effects

end Mettapedia.GSLT.Compilation.BottomUp.Growing
