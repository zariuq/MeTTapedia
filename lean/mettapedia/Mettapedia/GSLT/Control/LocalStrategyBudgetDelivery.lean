module

public import Mettapedia.GSLT.Control.LocalStrategyBudget
public import Mettapedia.GSLT.Control.LocalStrategyProgress

/-! # Finite delivery with a guest-event allowance

The source rank decreases on a field visit. If the subcall spends no
allowance, it returns the very child that it received, and the parent
resumes with a shorter local word. If it contracts, the remaining guest
allowance decreases even when substitution enlarges the term.
-/

@[expose] public section

set_option autoImplicit false
namespace Mettapedia.GSLT.Control.LocalStrategy.Budget
open Mettapedia.Machines.Refocusing (Configuration)
variable {T M F E : Type} {root : M} {l : Language T M F E}
variable {allowed : M → Prop} {domain : T → Prop}

private theorem child_of_offer {m t ops sub x rest}
    (offer : Offers l m t ops (.child sub x rest)) :
    (∃ f, l.locate t f = some x) ∧ rest.length < ops.length := by
  generalize eq : Offer.child sub x rest = o at offer
  induction offer with
  | child found | guardHit _ found => cases eq; exact ⟨⟨_,found⟩,by simp⟩
  | guardSkip _ _ ih | pass _ _ _ ih =>
    obtain ⟨where_,short⟩ := ih eq
    exact ⟨where_,by simp; omega⟩
  | value | stuck | missing | guardFieldMissing | guardMissing | fire | wait => cases eq

/-- Prepending a finite source path charges exactly the length of its
occurrence word. -/
theorem Run.prepend {q r : Config T M F E root} {w z result fuel}
    (path : Path l q w r) (enough : w.length ≤ fuel) (tail : Run l (fuel-w.length) r z result) :
    Run l fuel q (w ++ z) result := by
  obtain ⟨last,rest,within,stop⟩ := (path_iff ..).mp tail
  apply (path_iff ..).mpr
  exact ⟨last,path.append rest,by rw [List.length_append]; omega,
    by simpa only [List.length_append,Nat.sub_add_eq] using stop⟩

private def decision (l : Language T M F E) {m} (k : Stack T M F E root m) (t : T) (ops : List (Item M F)) : Config T M F E root :=
  Configuration.dispatch k ((inspect l m t ops).decision m t)

private def Segment (l : Language T M F E) (domain : T → Prop) {m} (k : Stack T M F E root m) (t : T)
    (fuel : Nat) (q : Config T M F E root) : Prop :=
  (∃ w v, Path l q w (.search (.ret v k)) ∧ w.length ≤ fuel ∧ domain v ∧ (w = [] → v = t)) ∨
    ∃ w red e, Run l fuel q w (.pending red e)

private theorem before {m} {k : Stack T M F E root m} {t u fuel q r w}
    (path : Path l q w r) (enough : w.length ≤ fuel) (unpaid : w = [] → u = t)
    (tail : Segment l domain k u (fuel-w.length) r) : Segment l domain k t fuel q := by
  rcases tail with ⟨z,v,rest,within,typed,same⟩ | ⟨z,red,e,cut⟩
  · refine .inl ⟨w ++ z,v,path.append rest,by rw [List.length_append]; omega,typed,?_⟩
    intro empty
    obtain ⟨a,b⟩ := List.append_eq_nil_iff.mp empty
    exact (same b).trans (unpaid a)
  · exact .inr ⟨_,red,e,Run.prepend path enough cut⟩

private theorem segment (total : Progress.Total l allowed domain) (rank : T → Nat)
    (smaller : ∀ t f x, l.locate t f = some x → rank x.child < rank t)
    (fuel : Nat) (m : M) (t : T) (ops : List (Item M F)) (k : Stack T M F E root m) (active : allowed m)
    (ready : Progress.Ready l allowed domain m t (inspect l m t ops)) :
    Segment l domain k t fuel (decision l k t ops) := by
  generalize eq : inspect l m t ops = o at ready
  have observed : decision l k t ops = Configuration.dispatch k (o.decision m t) := by
    change Configuration.dispatch k ((inspect l m t ops).decision m t) = _
    rw [eq]
  rw [observed]
  cases ready with
  | value valid => exact .inl ⟨[],t,.nil,Nat.zero_le _,valid,fun _ => rfl⟩
  | @root _ choice valid =>
    obtain ⟨e,u⟩ := choice
    let atRoot : Config T M F E root := .focus k (t,(e,u),[])
    let about : Config T M F E root := .attempt k (t,(e,u),[]) (e,u)
    have select : Path l atRoot [] about := .cons List.mem_cons_self .nil
    cases fuel with
    | zero => exact .inr ⟨[],t,e,Run.prepend select (by simp) (.stop (.pending k _ _))⟩
    | succ left =>
      let next := decision l k u (l.word m u)
      have spent : Path l atRoot [e] next := select.append
        (.cons (r := .search (.eval u k)) List.mem_cons_self (.cons List.mem_cons_self .nil))
      apply before spent (by simp) (by intro bad; cases bad)
      simpa only [List.length_cons,List.length_nil,Nat.zero_add,Nat.add_sub_cancel] using
        segment total rank smaller left m u (l.word m u) k active (total m u active valid)
  | @child _ sub x rest childMode childOK resume =>
    obtain ⟨⟨key,found⟩,short⟩ := child_of_offer ((inspect_iff ..).mp eq)
    have below := smaller t key x found
    let frame : (signature T M F E).Frame m sub := ⟨x.put,rest⟩
    let pushed : Stack T M F E root sub := k.cons frame
    have enter : Path l (.search (.eval x.child pushed)) [] (decision l pushed x.child (l.word sub x.child)) :=
      .cons List.mem_cons_self .nil
    have child := segment total rank smaller fuel sub x.child (l.word sub x.child) pushed childMode (total _ _ childMode childOK)
    rcases child with ⟨w,v,ran,within,valid,same⟩ | ⟨w,r,e,cut⟩
    · have join_ : Path l (.search (.ret v pushed)) [] (decision l k (x.put v) rest) := .cons List.mem_cons_self .nil
      have first : Path l (.search (.eval x.child pushed)) w (decision l k (x.put v) rest) := by
        simpa using (enter.append ran).append join_
      have restore (empty : w = []) : x.put v = t := by rw [same empty,l.readback found]
      have decreases : fuel - w.length < fuel ∨ (fuel-w.length = fuel ∧ x.put v = t ∧ rest.length < ops.length) := by
        cases w with
        | nil => exact .inr ⟨rfl,restore rfl,short⟩
        | cons e es => exact .inl (by simp only [List.length_cons] at within ⊢; omega)
      exact before first within restore (segment total rank smaller (fuel-w.length) m (x.put v) rest k active (resume v valid))
    · refine .inr ⟨w,r,e,?_⟩
      change Run l fuel (.search (.eval x.child pushed)) w (.pending r e)
      simpa using Run.prepend (fuel := fuel) enter (by simp) (by simpa using cut)
termination_by (fuel,rank t,ops.length)
decreasing_by
  · exact Prod.Lex.left _ _ (by omega)
  · exact Prod.Lex.right _ (Prod.Lex.left _ _ below)
  · rcases decreases with paid | ⟨sameFuel,restored,shorter⟩
    · exact Prod.Lex.left _ _ paid
    · rw [sameFuel,restored]
      exact Prod.Lex.right _ (Prod.Lex.right _ shorter)

/-- Every allowed, admissible load delivers a finite observation at every
guest allowance when named fields descend in a natural-number rank. -/
theorem delivers (total : Progress.Total l allowed domain) (rank : T → Nat)
    (smaller : ∀ t f x, l.locate t f = some x → rank x.child < rank t) {start : T}
    (mode : allowed root) (typed : domain start) (fuel : Nat) :
    ∃ w result, Run l fuel (.search (.eval (kind := root) start .nil)) w result := by
  have initial : Path l (.search (.eval (kind := root) start .nil)) [] (decision l .nil start (l.word root start)) :=
    .cons List.mem_cons_self .nil
  rcases segment total rank smaller fuel root start (l.word root start) .nil mode (total root start mode typed)
      with ⟨w,v,ran,within,_,_⟩ | ⟨w,r,e,cut⟩
  · exact ⟨w,.answer v,(answer_iff ..).mpr ⟨by simpa using initial.append ran,within⟩⟩
  · exact ⟨w,.pending r e,by simpa using Run.prepend (fuel := fuel) initial (by simp) (by simpa using cut)⟩

namespace Controls

/-- This visit keeps the same term and adds a fresh frame on every step. -/
def selfVisit : Language Unit Unit Unit Unit where
  word _ _ := [.field ()]
  locate t _ := some ⟨t,id⟩
  readback h := by cases h; rfl
  hasHead _ _ := false
  roots _ := []
  closed _ := true
  accepts _ _ := true

private theorem self_total : Progress.Total selfVisit (fun _ => True) (fun _ => True) := by
  intro m t _ _
  exact .child True.intro True.intro (fun _ _ => .value True.intro)

private theorem no_stop {fuel w result} {q : Config Unit Unit Unit Unit ()} (run : Run selfVisit fuel q w result) :
    ∀ k : Stack Unit Unit Unit Unit () (), q ≠ .search (.eval () k) := by
  induction run with
  | stop terminal => intro k; cases terminal <;> intro eq <;> cases eq
  | step edge _ _ ih =>
    rintro k rfl
    obtain rfl := List.mem_singleton.mp edge
    exact ih _ rfl

theorem serial_without_delivery :
    Progress.Total selfVisit (fun _ => True) (fun _ => True) ∧
    (∀ fuel w result, ¬Run selfVisit fuel (.search (.eval (kind := ()) () .nil)) w result) ∧
    ¬∃ rank : Unit → Nat, ∀ t f x, selfVisit.locate t f = some x → rank x.child < rank t := by
  refine ⟨self_total,fun _ _ _ run => no_stop run .nil rfl,?_⟩
  rintro ⟨rank,smaller⟩
  exact Nat.lt_irrefl _ (smaller () () ⟨(),id⟩ rfl)

end Controls
end Mettapedia.GSLT.Control.LocalStrategy.Budget
