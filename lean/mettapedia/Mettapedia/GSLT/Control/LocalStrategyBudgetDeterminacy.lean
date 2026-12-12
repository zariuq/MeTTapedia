module

public import Mettapedia.GSLT.Control.LocalStrategyBudget

/-! # Unique budget observations with a single contraction at each root

Every reached focus inherits the source's root frontier. If each frontier
has at most one candidate, a source execution at a fixed guest budget can
have at most one result and one ordered occurrence history.
-/

@[expose] public section

set_option autoImplicit false
namespace Mettapedia.GSLT.Control.LocalStrategy.Budget
open Mettapedia.Machines.Refocusing (Configuration)
variable {T M F E : Type} {l : Language T M F E} {root : M}

private def Focused : Config T M F E root → Prop
  | .focus _ (_,_,others) => others = []
  | _ => True

private theorem frontier {m t items first rest} (selected : Offers l m t items (.root first rest)) :
    l.roots t = first :: rest := by
  generalize eq : Offer.root first rest = o at selected
  induction selected <;> cases eq <;> first | assumption | (apply_assumption; rfl)

private theorem inspect_focused (single : ∀ t, (l.roots t).length ≤ 1) {m t} (k : Stack T M F E root m) (items) :
    Focused (Configuration.dispatch k ((inspect l m t items).decision m t)) := by
  cases eq : inspect l m t items with
  | root first rest =>
    have bounds := single t
    rw [frontier ((inspect_iff ..).mp eq)] at bounds
    exact List.length_eq_zero_iff.mp (by simpa using bounds)
  | value | stuck | pending | child => trivial

private theorem forced (single : ∀ t, (l.roots t).length ≤ 1) {q r : Config T M F E root} (ok : Focused q)
    (edge : r ∈ ((machine l).machine root).step q) : ((machine l).machine root).step q = [r] ∧ Focused r := by
  cases q with
  | search q => cases q with
    | eval t k => obtain rfl := List.mem_singleton.mp edge; exact ⟨rfl,inspect_focused single k _⟩
    | ret t k =>
      cases k with
      | nil => cases edge
      | cons k f => obtain rfl := List.mem_singleton.mp edge; exact ⟨rfl,inspect_focused single k _⟩
  | focus k red =>
    obtain ⟨t,first,more⟩ := red
    change more = [] at ok; subst more
    obtain rfl := List.mem_singleton.mp edge
    exact ⟨rfl,True.intro⟩
  | attempt k red c => obtain rfl := List.mem_singleton.mp edge; exact ⟨rfl,True.intro⟩
  | blocked => cases edge

private theorem stopped {fuel q result} (terminal : Stop (T := T) (F := F) (E := E) (root := root) fuel q result)
    {r} (edge : r ∈ ((machine l).machine root).step q) (enough : (eventAt q).length ≤ fuel) : False := by
  cases terminal with
  | returned => cases edge
  | pending => contradiction

private theorem unique_from (single : ∀ t, (l.roots t).length ≤ 1) {q : Config T M F E root} {fuel w a}
    (one : Run l fuel q w a) : ∀ {z b}, Focused q → Run l fuel q z b → w = z ∧ a = b := by
  induction one with
  | stop terminal =>
    intro _ _ _ other
    cases other with
    | stop other => cases terminal <;> cases other <;> exact ⟨rfl,rfl⟩
    | step edge enough _ => exact False.elim (stopped terminal edge enough)
  | step edge enough _ ih =>
    intro _ _ ok other
    cases other with
    | stop terminal => exact False.elim (stopped terminal edge enough)
    | step next _ rest =>
      obtain ⟨only,valid⟩ := forced single ok edge
      obtain rfl := List.mem_singleton.mp (only ▸ next)
      obtain ⟨rfl,rfl⟩ := ih valid rest
      exact ⟨rfl,rfl⟩

theorem unique_loaded (single : ∀ t, (l.roots t).length ≤ 1) {start fuel w z a b}
    (one : Run l fuel (.search (.eval (kind := root) start .nil)) w a)
    (other : Run l fuel (.search (.eval (kind := root) start .nil)) z b) : w = z ∧ a = b :=
  unique_from single one True.intro other

namespace Controls

def fork : Language Bool Unit Unit Bool where
  word _ t := if t then [.root] else []
  locate _ _ := none
  readback h := by contradiction
  hasHead _ _ := false
  roots t := if t then [(true,false),(false,false)] else []
  closed _ := true
  accepts _ _ := true

/-- Two distinct source occurrences reach the same value at the same
budget. The history component of uniqueness needs a single candidate. -/
theorem equal_value_distinct_occurrences :
    Run fork 1 (.search (.eval (kind := ()) true .nil)) [true] (.answer false) ∧
    Run fork 1 (.search (.eval (kind := ()) true .nil)) [false] (.answer false) := by
  have gives (e : Bool) : Run fork 1 (.search (.eval (kind := ()) true .nil)) [e] (.answer false) := by
    apply (answer_iff ..).mpr
    refine ⟨(machine_iff ..).mpr ?_,by simp⟩
    exact .contract (.fire (l := fork) (t := true) (e := (true,false)) (es := [(false,false)]) rfl)
      (by cases e <;> simp) (.value (.value rfl))
  exact ⟨gives true,gives false⟩

end Controls

end Mettapedia.GSLT.Control.LocalStrategy.Budget
