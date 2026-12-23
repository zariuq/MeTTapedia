module

public import Mettapedia.Languages.Lean.Spec.NestedBudget

/-!
# Retrying only unsettled nested checks

An arbitrary list of earlier attempts precedes one final
budget. Settled answers are kept. If all attempts are
unfinished, the exact last result is returned to the caller.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.Lean.Spec.Nested.Budget

variable {E : Env} {src : InductDecl} {ext : Bool} {pg : ProjGuardPolicy}
    {eqL : List Equation} {prior : List InductDecl} {a b : Budget}
    {p : Expansion} {x y : Except Error (Check.Res Expansion)}
    {eqs : Equation → Prop}

def settled : Except Error (Check.Res Expansion) → Bool
  | .error .exhausted | .error .inference | .ok .out => false
  | _ => true

theorem settled_iff : settled x = true ↔ Settled x := by
  cases x with
  | error err => cases err <;> simp [settled,Settled]
  | ok r => cases r <;> simp [settled,Settled]

def search (E : Env) (eqL : List Equation) (prior : List InductDecl)
    (src : InductDecl) (ext : Bool) (pg : ProjGuardPolicy) :
    List Budget → Budget → Except Error (Check.Res Expansion)
  | [], last => last.run E eqL prior src ext pg
  | step::rest, last =>
    let ans := step.run E eqL prior src ext pg
    if settled ans then ans else search E eqL prior src ext pg rest last

variable {tries : List Budget} {last : Budget}

theorem selected (answer : search E eqL prior src ext pg tries last = x) :
    (∃ step ∈ tries, step.run E eqL prior src ext pg = x ∧ Settled x) ∨
    last.run E eqL prior src ext pg = x := by
  induction tries with
  | nil => exact .inr answer
  | cons step rest ih =>
    rw [search] at answer
    split at answer
    · subst x
      exact .inl ⟨step,List.mem_cons_self,rfl,settled_iff.mp (by assumption)⟩
    · rcases ih answer with ⟨k,inside,known⟩ | last
      · exact .inl ⟨k,.tail _ inside,known⟩
      · exact .inr last

theorem unfinished (answer : search E eqL prior src ext pg tries last = x)
    (openResult : ¬ Settled x) : last.run E eqL prior src ext pg = x := by
  rcases selected answer with ⟨_,_,_,final⟩ | raw
  · exact (openResult final).elim
  · exact raw

theorem final_answer (tries : List Budget) (answer : last.run E eqL prior src ext pg = x)
    (final : Settled x) : search E eqL prior src ext pg tries last = x := by
  rcases selected (tries := tries) (last := last) (E := E) (eqL := eqL)
    (prior := prior) (src := src) (ext := ext) (pg := pg) rfl with ⟨_,_,first,ready⟩ | fallback
  · exact unique first answer ready final
  · exact fallback.symm.trans answer

theorem search_sound (licensed : ∀ q ∈ eqL, eqs q)
    (answer : search E eqL prior src ext pg tries last = .ok (.ok p)) :
    ∃ step ∈ tries ++ [last], Checked ext pg E eqs step.maximum src p := by
  rcases selected answer with ⟨k,inside,ok,_⟩ | ok
  · exact ⟨k,List.mem_append_left _ inside,sound licensed ok⟩
  · exact ⟨last,List.mem_append_right _ List.mem_cons_self,sound licensed ok⟩

theorem bounded_profile {n : Nat}
    (fits : ∀ k ∈ tries ++ [last], k.maximum ≤ n)
    (answer : search E eqL prior src ext pg tries last = x)
    (final : Settled x) :
    check E eqL prior src n ext pg = x := by
  rcases selected answer with ⟨k,inside,ok,_⟩ | ok
  · exact check_mono (fits _ (List.mem_append_left _ inside)) (recovery ok final) final
  · exact check_mono (fits _ (List.mem_append_right _ List.mem_cons_self)) (recovery ok final) final

theorem same_successes :
    (∃ tries last, search E eqL prior src ext pg tries last = .ok (.ok p)) ↔
    ∃ n, check E eqL prior src n ext pg = .ok (.ok p) := by
  constructor
  · rintro ⟨tries,last,ok⟩
    rcases selected ok with ⟨k,_,first,done⟩ | final
    · exact ⟨_,recovery first done⟩
    · exact ⟨_,recovery final (by simp [Settled])⟩
  · rintro ⟨n,ok⟩
    exact ⟨[],shared n,(original n).trans ok⟩

end Mettapedia.Languages.Lean.Spec.Nested.Budget
