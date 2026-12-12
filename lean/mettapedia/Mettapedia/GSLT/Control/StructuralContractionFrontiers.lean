module

public import Mettapedia.GSLT.Control.StructuralValueCost

/-! # Settling structural evaluation between guest contractions

The next frontier of a guest-depth query opens only after a guest rewrite.
Each administrative step removes a credit. On resumption the replaced child
is absent from the remaining demand list, so its size cannot increase the
remaining credit.
-/

@[expose] public section

set_option autoImplicit false
namespace Mettapedia.GSLT.Control.StructuralValues
variable {V : TermView} {E : Type}

def FieldSafe (f : Frame V) := f.remaining.Nodup ∧ f.slot ∉ f.remaining

def Safe : State V → Prop
  | .run (.eval _) k | .ret _ k => ∀ f ∈ k, FieldSafe f
  | .run (.fields _ _ rest) k => rest.Nodup ∧ ∀ f ∈ k, FieldSafe f

def pendingCost (s : Strategy V E) (args : List V.Term) (pending : List Nat) := (pending.map (fieldCost s args)).sum

def stackCost (s : Strategy V E) (k : List (Frame V)) :=
  (k.map (fun f => pendingCost s f.args f.remaining + 2)).sum

def credit (s : Strategy V E) : State V → Nat
  | .run (.eval t) k => valueCost s t + stackCost s k
  | .run (.fields _ args rest) k => 1 + pendingCost s args rest + stackCost s k
  | .ret _ k => stackCost s k

theorem safe_step {s : Strategy V E} (orders : ∀ c, (s.demand c).Nodup)
    {q r w} (edge : Step s q w r) (safe : Safe q) : Safe r := by
  cases edge with
  | enter => exact ⟨orders _,safe⟩
  | data | rewrite => exact safe.2
  | push =>
    intro f member
    rcases List.mem_cons.mp member with rfl | old
    · exact ⟨(List.nodup_cons.mp safe.1).2,(List.nodup_cons.mp safe.1).1⟩
    · exact safe.2 f old
  | @pop v f k => exact ⟨(safe _ List.mem_cons_self).1,fun x mem => safe x (List.mem_cons_of_mem _ mem)⟩

private theorem after_set (s : Strategy V E) (f : Frame V) (v : V.Term) (fresh : f.slot ∉ f.remaining) :
    pendingCost s (f.args.set f.slot v) f.remaining = pendingCost s f.args f.remaining := by
  apply congrArg List.sum
  apply List.map_congr_left
  intro i mem
  have ne : f.slot ≠ i := fun same => fresh (same ▸ mem)
  simp [fieldCost,ne]

theorem credit_decreases {s : Strategy V E} {q r} (edge : Step s q [] r) (safe : Safe q) :
    credit s r < credit s q := by
  cases edge with
  | enter => simp [credit,pendingCost,cost_build]
  | data => simp [credit,pendingCost]
  | @push c args k i rest t got =>
    have here : fieldCost s args i = valueCost s t + 2 := by simp [fieldCost,got]
    simp only [credit,pendingCost,stackCost,List.map_cons,List.sum_cons,here]
    omega
  | @pop v f k =>
    have same := after_set s f v (safe f List.mem_cons_self).2
    simp only [credit,Frame.resume,stackCost,List.map_cons,List.sum_cons,same]
    omega

inductive Cut (V : TermView) (E : Type) where
  | value (term : V.Term)
  | branches (rows : List (List E × {q : State V // Safe q}))

def returned : State V → Option V.Term
  | .ret v [] => some v
  | _ => none

/-- Collapse all administrative steps. Guest branches retain their original
order and their witness labels, including multiple edges with the same target. -/
def settleGuest (s : Strategy V E) (scan : Scanner V E) (accurate : Accurate s scan)
    (orders : ∀ c, (s.demand c).Nodup) (q : {q : State V // Safe q}) : Cut V E :=
  match returned q.1 with
  | some v => .value v
  | none =>
    match h : next s scan q.1 with
    | [([],r)] =>
      have edge := (next_iff accurate _ [] r).mp (h ▸ List.mem_cons_self)
      settleGuest s scan accurate orders ⟨r,safe_step orders edge q.2⟩
    | rows =>
      .branches (rows.attach.map (fun item =>
        (item.val.1, ⟨item.val.2,safe_step orders ((next_iff accurate q.1 item.val.1 item.val.2).mp (by rw [h]; exact item.property)) q.2⟩)))
termination_by credit s q.1
decreasing_by exact credit_decreases edge q.2

private theorem onlySilent {s : Strategy V E} {scan : Scanner V E} (accurate : Accurate s scan)
    {q r : State V} (member : ([],r) ∈ next s scan q) : next s scan q = [([],r)] := by
  have move := (next_iff accurate ..).mp member
  cases move with
  | enter => simp [next,V.view_build]
  | data decl => simp [next,decl]
  | push got => simp [next,got]
  | pop => rfl

def AtCut (s : Strategy V E) (scan : Scanner V E) (q : State V) : Cut V E → Prop
  | .value v => q = .ret v []
  | .branches xs => returned q = none ∧ (∀ r, ([],r) ∉ next s scan q) ∧
      xs.map (fun x => (x.1,x.2.val)) = next s scan q

/-- Each cut follows a finite forced silent block. Its branch list is
exactly the complete next guest frontier with its original order. -/
theorem settleGuest_spec (s : Strategy V E) (scan : Scanner V E) (accurate : Accurate s scan)
    (orders : ∀ c, (s.demand c).Nodup) (q : {q : State V // Safe q}) :
    ∃ r n, Silent s scan q.1 n r ∧ AtCut s scan r (settleGuest s scan accurate orders q) := by
  rw [settleGuest]
  split
  next v found =>
    refine ⟨q.1,0,.nil,?_⟩
    change q.1 = .ret v []
    cases st : q.1 with
    | run => simp [st,returned] at found
    | ret a k => cases k <;> simp_all [returned]
  next notReturned =>
    split
    next r single =>
      have move := (next_iff accurate _ [] r).mp (single ▸ List.mem_cons_self)
      obtain ⟨z,k,block,cut⟩ := settleGuest_spec s scan accurate orders ⟨r,safe_step orders move q.2⟩
      exact ⟨z,k+1,.cons single block,cut⟩
    next different =>
      refine ⟨q.1,0,.nil,notReturned,?_,?_⟩
      · exact fun r member => different r (onlySilent accurate member)
      · simp only [List.map_map,Function.comp_def]
        exact List.attach_map_subtype_val _

termination_by credit s q.1
decreasing_by exact credit_decreases move q.2

theorem branch_unit {s : Strategy V E} {scan : Scanner V E} {accurate : Accurate s scan}
    {orders : ∀ c, (s.demand c).Nodup} {q rows}
    (cut : settleGuest s scan accurate orders q = .branches rows) {word r} (member : (word,r) ∈ rows) : word.length = 1 := by
  obtain ⟨z,_,_,ready⟩ := settleGuest_spec s scan accurate orders q
  rw [cut] at ready
  have reached : (word,r.val) ∈ next s scan z := ready.2.2 ▸ List.mem_map_of_mem (f := fun i => (i.1,i.2.val)) member
  have labeled : word ≠ [] := fun eq => ready.2.1 r.val (eq ▸ reached)
  have wordShape {a b : State V} {w : List E} (edge : Step s a w b) : w = [] ∨ w.length = 1 := by
    cases edge <;> simp
  exact (wordShape ((next_iff accurate ..).mp reached)).resolve_left labeled

end Mettapedia.GSLT.Control.StructuralValues
