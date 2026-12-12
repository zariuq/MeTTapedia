module

public import Mettapedia.GSLT.Control.LocalStrategyRuns

/-! # Guest-event budgets on a refocused strategy machine

Administrative edges consume no beta budget. At zero the transaction can
still publish a value or descend to the next candidate. If there is a next
candidate, the cut exposes its focused redex and unspent event.
-/

@[expose] public section

set_option autoImplicit false
namespace Mettapedia.GSLT.Control.LocalStrategy.Budget
open Mettapedia.Machines.Refocusing
variable {T M F E : Type} {root : M} {l : Language T M F E}

inductive Result (T E : Type) where
  | answer (value : T)
  | pending (redex : T) (nextEvent : E)

inductive Stop : Nat → Config T M F E root → Result T E → Prop where
  | returned (fuel v) : Stop fuel (.search (.ret v .nil)) (.answer v)
  | pending {m : M} (k : Stack T M F E root m) (redex : (signature T M F E).Redex m) (candidate : E × T) :
      Stop 0 (.attempt k redex candidate) (.pending redex.1 candidate.1)

inductive Run (l : Language T M F E) : Nat → Config T M F E root → List E → Result T E → Prop where
  | stop {fuel q result} (terminal : Stop fuel q result) : Run l fuel q [] result
  | step {fuel q r w result} (edge : r ∈ ((machine l).machine root).step q)
      (enough : (eventAt q).length ≤ fuel) (tail : Run l (fuel - (eventAt q).length) r w result) :
      Run l fuel q (eventAt q ++ w) result

/-- A receipt consists of an actual path, the exact amount charged,
and the publication or pending candidate at its end. -/
theorem path_iff (fuel : Nat) (q : Config T M F E root) (w : List E) (result : Result T E) :
    Run l fuel q w result ↔ ∃ last, Path l q w last ∧ w.length ≤ fuel ∧ Stop (fuel-w.length) last result := by
  constructor
  · intro metered
    induction metered with
    | stop h => exact ⟨_,.nil,Nat.zero_le _,h⟩
    | @step fuel q r w result edge enough _ ih =>
      obtain ⟨last,path,spent,done_⟩ := ih
      refine ⟨last,.cons edge path,by simp only [List.length_append]; omega,?_⟩
      simpa only [List.length_append,Nat.sub_add_eq] using done_
  · rintro ⟨last,path,spent,done_⟩
    induction path generalizing fuel with
    | nil => exact .stop done_
    | @cons q r last w edge _ ih =>
      simp only [List.length_append] at spent done_
      exact .step edge (by omega) (ih _ (by omega) (by simpa only [Nat.sub_add_eq] using done_))

theorem answer_iff (fuel : Nat) (q : Config T M F E root) (w : List E) (v : T) :
    Run l fuel q w (.answer v) ↔ Path l q w (.search (.ret v .nil)) ∧ w.length ≤ fuel := by
  rw [path_iff]
  constructor
  · rintro ⟨last,path,spent,done_⟩
    generalize remaining : fuel - w.length = left at done_
    cases done_
    exact ⟨path,spent⟩
  · rintro ⟨path,spent⟩
    exact ⟨_,path,spent,.returned ..⟩

theorem pending_iff (fuel : Nat) (q : Config T M F E root) (w : List E) (t : T) (e : E) :
    Run l fuel q w (.pending t e) ↔ w.length = fuel ∧
      ∃ (m : M) (k : Stack T M F E root m) (first : E × T) (more : List (E × T)) (v : T),
        Path l q w (.attempt k (t,first,more) (e,v)) := by
  rw [path_iff]
  constructor
  · rintro ⟨last,path,le,atEnd⟩
    generalize remaining : fuel - w.length = left at atEnd
    cases atEnd with
    | pending k redex candidate =>
      obtain ⟨t,first,more⟩ := redex
      obtain ⟨e,v⟩ := candidate
      exact ⟨by omega,_,k,first,more,v,path⟩
  · rintro ⟨eq,m,k,first,more,v,path⟩
    exact ⟨_,path,eq.le,by rw [eq,Nat.sub_self]; exact .pending k (t,first,more) (e,v)⟩

/-- Raising the allowance by one at a cut licenses the named event and
lands on the actual evaluation of its reduct under the saved stack. -/
theorem pending_resume {fuel} {q : Config T M F E root} {w t e}
    (cut : Run l fuel q w (.pending t e)) :
    ∃ (m : M) (k : Stack T M F E root m) (v : T), Path l q (w ++ [e]) (.search (.eval v k)) := by
  obtain ⟨_,m,k,a,as,v,path⟩ := (pending_iff ..).mp cut
  exact ⟨m,k,v,path.append (.cons (r := .search (.eval v k)) List.mem_cons_self .nil)⟩

private theorem focused_prefix {q z : Config T M F E root} {history : List E} (path : Path l q history z) :
    ∀ pre event rest, history = pre ++ event :: rest →
      ∃ (m : M) (k : Stack T M F E root m) (redex : (signature T M F E).Redex m) (v : T),
        Path l q pre (.attempt k redex (event,v)) := by
  induction path with
  | nil => intro pre e rest eq; cases pre <;> contradiction
  | @cons q r z w edge _ ih =>
    intro pre e rest eq
    by_cases admin : eventAt q = []
    · rw [admin,List.nil_append] at eq
      obtain ⟨m,k,t,v,hit⟩ := ih pre e rest eq
      exact ⟨m,k,t,v,by simpa only [admin,List.nil_append] using (Path.cons edge hit)⟩
    · cases q with
      | search | focus | blocked => exact False.elim (admin rfl)
      | attempt k redex candidate =>
        obtain ⟨tag,value⟩ := candidate
        cases pre with
        | nil =>
          obtain ⟨rfl,_⟩ := List.cons.inj eq
          exact ⟨_,k,redex,value,.nil⟩
        | cons p ps =>
          obtain ⟨rfl,tail⟩ := List.cons.inj eq
          obtain ⟨m,k',t,v,hit⟩ := ih ps e rest tail
          exact ⟨m,k',t,v,.cons edge hit⟩

/-- On any path with another guest occurrence, charging for the preceding
prefix stops immediately before this occurrence, on its own redex. -/
theorem cut_prefix {q z : Config T M F E root} (pre : List E) (e : E) (rest : List E)
    (path : Path l q (pre ++ e :: rest) z) :
    ∃ t, Run l pre.length q pre (.pending t e) := by
  obtain ⟨m,k,⟨t,a,as⟩,v,hit⟩ := focused_prefix path pre e rest rfl
  exact ⟨t,(pending_iff ..).mpr ⟨rfl,m,k,a,as,v,hit⟩⟩

end Mettapedia.GSLT.Control.LocalStrategy.Budget
