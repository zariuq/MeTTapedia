module

public import Mettapedia.GSLT.Control.StructuralValueExecution

/-! # Exact first publication cost for a structural value in the frame machine

Each visited constructor enters its demand list and finishes. Each selected
field incurs a push and a pop, in addition to the child's own work. The
calculation concerns logical machine steps, including administrative steps.
-/

@[expose] public section

set_option autoImplicit false
namespace Mettapedia.GSLT.Control.StructuralValues
variable {V : TermView} {E : Type}

def valueCost (s : Strategy V E) (t : V.Term) : Nat :=
  match _view : V.view t with
  | none => 0
  | some (c,args) => 2 + ((s.demand c).map fun i =>
    match _atSlot : args[i]? with
    | none => 0
    | some child => valueCost s child + 2).sum
termination_by V.size t
decreasing_by exact V.size_arg _view (List.mem_of_getElem? _atSlot)

def fieldCost (s : Strategy V E) (args : List V.Term) (i : Nat) :=
  (args[i]?).elim 0 (fun t => valueCost s t + 2)

theorem cost_build (s : Strategy V E) (c : V.Con) (args : List V.Term) :
    valueCost s (V.build c args) = 2 + ((s.demand c).map (fieldCost s args)).sum := by
  rw [valueCost,V.view_build]
  apply congrArg (fun xs : List Nat => 2 + xs.sum)
  apply List.map_congr_left
  intro i _
  cases h : args[i]? <;> simp [h,fieldCost]

/-- Altering uninspected siblings leaves the logical cost unchanged, even
when their size or their ability to return changes. -/
theorem cost_depends_on_demand (s : Strategy V E) (c : V.Con) {xs ys : List V.Term}
    (same : ∀ i ∈ s.demand c, xs[i]? = ys[i]?) : valueCost s (V.build c xs) = valueCost s (V.build c ys) := by
  rw [cost_build,cost_build]
  apply congrArg (fun ns : List Nat => 2 + ns.sum)
  exact List.map_congr_left (fun i hi => by simp [fieldCost,same i hi])

/-- Every step of the block has exactly one successor, carrying no guest event. -/
inductive Silent (s : Strategy V E) (scan : Scanner V E) : State V → Nat → State V → Prop where
  | nil {q} : Silent s scan q 0 q
  | cons {q r z n} (only : next s scan q = [([],r)]) (tail : Silent s scan r n z) :
      Silent s scan q (n+1) z

variable {s : Strategy V E} {scan : Scanner V E}

theorem Silent.append {q r z n m} (a : Silent s scan q n r) (b : Silent s scan r m z) :
    Silent s scan q (n+m) z := by
  induction a with
  | nil => simpa using b
  | cons _ _ ih => simpa [Nat.succ_add] using Silent.cons ‹_› (ih b)

theorem Silent.after {q r n} (a : Silent s scan q n r) (extra : Nat) :
    publications s scan (n + extra) q = publications s scan extra r := by
  induction a with
  | nil => simp
  | cons only _ ih =>
    rw [Nat.succ_add,publications,only]
    simpa using ih

private theorem fields_silent {c : V.Con} {fs : List Nat} (decl : s.values c = some fs)
    (args : List V.Term) (order : List Nat) (k : List (Frame V))
    (ready : ∀ i ∈ order, ∃ t, args[i]? = some t ∧
      ∀ stack, Silent s scan (.run (.eval t) stack) (valueCost s t) (.ret t stack)) :
    Silent s scan (.run (.fields c args order) k) ((order.map (fieldCost s args)).sum + 1) (.ret (V.build c args) k) := by
  induction order with
  | nil => exact .cons (by simp [next,decl]) .nil
  | cons i rest ih =>
    obtain ⟨t,slot,child⟩ := ready i List.mem_cons_self
    have unchanged : args.set i t = args := by
      obtain ⟨hi,ht⟩ := List.getElem?_eq_some_iff.mp slot
      simp [← ht]
    let f : Frame V := ⟨c,args,i,rest⟩
    have tail := ih (fun j hj => ready j (List.mem_cons_of_mem _ hj))
    have pop : next s scan (.ret t (f :: k)) = [([], .run (.fields c args rest) k)] := by
      simp [next,f,Frame.resume,unchanged]
    have push : next s scan (.run (.fields c args (i :: rest)) k) = [([], .run (.eval t) (f :: k))] := by
      simp [next,slot,f]
    have path := Silent.cons push ((child (f :: k)).append (.cons pop tail))
    have cost : ((i :: rest).map (fieldCost s args)).sum + 1 =
        valueCost s t + (((rest.map (fieldCost s args)).sum + 1) + 1) + 1 := by
      simp only [List.map_cons,List.sum_cons]
      have one : fieldCost s args i = valueCost s t + 2 := by simp [fieldCost,slot]
      rw [one]; omega
    rw [cost]; exact path

theorem value_block (coherent : Coherent s) (scan : Scanner V E) {t : V.Term} (value : Value s.values t)
    (k : List (Frame V)) : Silent s scan (.run (.eval t) k) (valueCost s t) (.ret t k) := by
  induction value generalizing k with
  | @intro c args fs decl inside _ ih =>
    have fields := fields_silent (scan := scan) decl args (s.demand c) k (fun i h => by
      have need := (coherent c fs decl i).mpr h
      exact ⟨_,List.getElem?_eq_getElem (inside i need),ih i need⟩)
    have enter : next s scan (.run (.eval (V.build c args)) k) = [([],.run (.fields c args (s.demand c)) k)] := by
      simp [next,V.view_build]
    rw [cost_build,show 2 + ((s.demand c).map (fieldCost s args)).sum =
      (((s.demand c).map (fieldCost s args)).sum + 1) + 1 by omega]
    exact .cons enter fields

private theorem before_end {q r n} (path : Silent s scan q n r) {early : Nat} (short : early < n) :
    publications s scan early q = [] := by
  induction path generalizing early with
  | nil => omega
  | @cons q r z n only _ ih =>
    cases early with
    | zero =>
      cases q with
      | run => rfl
      | ret v k => cases k <;> simp_all [next,publications]
    | succ earlier => simp [publications,only,ih (Nat.lt_of_succ_lt_succ short)]

/-- The first and only publication of an already valid input, at its exact
logical cost. The guest scanner is arbitrary because it is never called. -/
theorem value_publication (coherent : Coherent s) (scan : Scanner V E) {t : V.Term} (value : Value s.values t) (n : Nat) :
    publications s scan n (.run (.eval t) []) = if n = valueCost s t then [([],t)] else [] := by
  have block := value_block coherent scan value []
  rcases Nat.lt_trichotomy n (valueCost s t) with short | same | later
  · simpa [Nat.ne_of_lt short] using before_end block short
  · subst n
    simpa [publications] using block.after 0
  · obtain ⟨d,hd⟩ := Nat.exists_eq_add_of_lt later
    simp only [Nat.ne_of_gt later,↓reduceIte]
    rw [hd,Nat.add_assoc,block.after]
    simp [publications,next]

end Mettapedia.GSLT.Control.StructuralValues
