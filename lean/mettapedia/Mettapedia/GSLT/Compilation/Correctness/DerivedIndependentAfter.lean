module

public import Mettapedia.GSLT.Compilation.Correctness.DerivedIndependentReceipts

/-!
# Compose a choice with a partial proof transformation

Composing with a partial action can invalidate an earlier receipt.
A surviving receipt has exactly the same address, even when two
different addresses now produce identical proofs.
-/

@[expose] public section
set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.AuthoredStages.Derived.Prefixes.Independent

open Mettapedia.OSLF.MeTTaIL Syntax ReferenceStep
open Structural (Event)
open Live (word)
open Online (Output RelationAt)

variable {A B C : Stage} {f : State A → State B} {g : State B → State C}

/-- Re-express a checked action on the printed form of a path. -/
theorem fixed_word (u : Action A B f) {x y : State A} (p : Block A x y)
    (ys : List Event) :
    Run (fixed u) (word p.val) ys ↔
      ∃ q, Action.carry u p = some q ∧ word q.val = ys := by
  constructor
  · intro step
    obtain ⟨b,rfl⟩ := read (fixed u) p ys step
    have yes := (fixed_iff u ⟨_,_,p⟩ ⟨_,_,b⟩).mp ⟨rfl,rfl,step⟩
    obtain ⟨q,hit,same⟩ := Option.map_eq_some_iff.mp yes
    exact ⟨q,hit,congrArg (fun h => word (History.block (A := B) h).val) same⟩
  · rintro ⟨q,h,rfl⟩
    have yes : imageOf u ⟨_,_,p⟩ = some ⟨_,_,q⟩ := by
      change ((Action.carry u p).map _) = _
      rw [h];rfl
    exact ((fixed_iff ..).mpr yes).2.2

namespace Menu

variable (m : Menu f) (u : Action B C g)

/-- Compose the checker at each position. A rejected slot stays in the
list, even when it was the first or the only rejection. -/
def after : Menu (g ∘ f) := fun e => (m e).map (fun a => a.bind (Action.carry u))

theorem lookup (e : Firing A) (i : ℕ) :
    atIndex (after m u) e i = (atIndex m e i).bind (Action.carry u) := by
  unfold atIndex after
  rw [List.getElem?_map]
  cases (m e)[i]? <;> rfl

theorem semantics : permits (after m u) = substitute (permits m) (fixed u) := by
  funext r
  rcases r with ⟨e,b⟩
  apply propext
  change _ ↔ ∃ z, permits m ⟨e,z⟩ ∧ Run (fixed u) (word z.val) (word b.val)
  rw [offered]
  simp only [lookup,Option.bind_eq_some_iff,offered,fixed_word]
  constructor
  · rintro ⟨i,z,first,last⟩
    exact ⟨z,⟨i,first⟩,b,last,rfl⟩
  · rintro ⟨z,⟨i,first⟩,t,last,same⟩
    exact ⟨i,z,first,last.trans (congrArg some (Subtype.ext (Live.injective _ _ same)))⟩

theorem next_rows (es : List (Firing A)) (is : List ℕ) (zs : List Event) :
    (∃ ts, rows (after m u) es is = some ts ∧ target ts = zs) ↔
      ∃ rs, rows m es is = some rs ∧ Run (fixed u) (target rs) zs := by
  induction es generalizing is zs with
  | nil => cases is <;> simp [rows,target,nil,eq_comm]
  | cons e es ih =>
    cases is with
    | nil => simp [rows]
    | cons i is =>
      simp only [rows,lookup,bind,pure,Option.bind_eq_some_iff,Option.some.injEq]
      constructor
      · rintro ⟨_,⟨t,⟨b,old,new⟩,ts,get,rfl⟩,rfl⟩
        obtain ⟨rs,ok,more⟩ := (ih is (target ts)).mp ⟨ts,get,rfl⟩
        exact ⟨_,⟨b,old,rs,ok,rfl⟩,(split (fixed u) (word b.val) (target rs) _).mpr
          ⟨_,_,(fixed_word u b _).mpr ⟨_,new,rfl⟩,more,rfl⟩⟩
      · rintro ⟨_,⟨b,old,rs,ok,rfl⟩,run⟩
        obtain ⟨ys,ws,left,right,rfl⟩ := (split (fixed u) (word b.val) (target rs) _).mp run
        obtain ⟨t,new,rfl⟩ := (fixed_word ..).mp left
        obtain ⟨ts,get,rfl⟩ := (ih is ws).mpr ⟨_,ok,right⟩
        exact ⟨_,⟨t,⟨b,old,new⟩,ts,get,rfl⟩,rfl⟩

end Menu

end Mettapedia.GSLT.Compilation.Correctness.AuthoredStages.Derived.Prefixes.Independent
