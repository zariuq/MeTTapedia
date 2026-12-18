module

public import Mettapedia.OSLF.MeTTaIL.PremiseQueries
public import Mettapedia.OSLF.MeTTaIL.ScopedMatchMonotonicity

/-!
# Inclusion of matches under a larger equality

A comparison of repeated captures is the only test that changes.
The first capture, chosen occurrences, order, and number of old
answers are preserved. In particular switching on alpha comparison
does not discard an existing proof of an equation.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.OSLF.MeTTaIL.Match

open Syntax

variable {P Q : Pattern → Pattern → Bool}

/-- Monotonicity concerns accepted comparisons, with no totality
or decidability requirement on the language's full conversion. -/
def Extends (P Q : Pattern → Pattern → Bool) : Prop :=
  ∀ s t, P s t → Q s t

theorem Extends.merge (order : Extends P Q) {a b c : Bindings}
    (ok : mergeBindingsWith P a b = some c) : mergeBindingsWith Q a b = some c := by
  induction b generalizing a with
  | nil => exact ok
  | cons h t ih =>
    obtain ⟨x,v⟩ := h
    simp only [mergeBindingsWith,List.foldlM_cons] at ok ⊢
    cases read : a.find? (·.1 == x) with
    | none =>
      rw [read] at ok
      exact ih ok
    | some h =>
      rw [read] at ok
      obtain ⟨_,u⟩ := h
      cases test : P u v with
      | false => simp [test] at ok
      | true =>
        have admitted := order _ _ test
        simp only [test,ite_true] at ok
        simp only [admitted,ite_true]
        exact ih ok

private theorem seq {α β} {a b : List α} {f g : α → List β}
    (xs : a.Sublist b) (ys : ∀ x ∈ a, (f x).Sublist (g x)) :
    (a.flatMap f).Sublist (b.flatMap g) :=
  (List.Sublist.flatMap_right a ys).trans (xs.flatMap g)

private theorem filt {α β} {a b : List α} {f g : α → Option β}
    (xs : a.Sublist b) (ys : ∀ x ∈ a, ∀ v, f x = some v → g x = some v) :
    (a.filterMap f).Sublist (b.filterMap g) := by
  rw [List.filterMap_eq_flatMap_toList,List.filterMap_eq_flatMap_toList]
  apply seq xs
  intro x mem
  cases h : f x with
  | none => exact List.nil_sublist _
  | some v => rw [ys x mem v h]

theorem Extends.join (order : Extends P Q) {a b c d : List Bindings}
    (xs : a.Sublist b) (ys : c.Sublist d) :
    (a.flatMap fun x => c.filterMap (mergeBindingsWith P x)).Sublist
      (b.flatMap fun x => d.filterMap (mergeBindingsWith Q x)) :=
  seq xs fun _ _ => filt ys fun _ _ _ => order.merge

variable (ρ : OccurrenceReading)

mutual
theorem Extends.term (order : Extends P Q) (path : List Nat) (d : Nat) : ∀ p t,
    (matchPatternReading P ρ path d p t).Sublist (matchPatternReading Q ρ path d p t)
  | .fvar _,_ => .refl _
  | .bvar _,t => by cases t <;> exact .refl _
  | .apply op ps,t => by
    cases t <;> simp only [matchPatternReading] <;> try exact .refl _
    split
    · exact ordered order path d 0 ps _
    · exact .refl _
  | .lambda _ p,t => by
    cases t <;> simp only [matchPatternReading] <;> try exact .refl _
    exact term order _ _ p _
  | .multiLambda _ _ p,t => by
    cases t <;> simp only [matchPatternReading] <;> try exact .refl _
    split
    · exact term order _ _ p _
    · exact .refl _
  | .subst p q,t => by
    cases t <;> simp only [matchPatternReading] <;> try exact .refl _
    exact order.join (term order _ _ p _) (term order _ _ q _)
  | .collection k ps tail,t => by
    cases t <;> simp only [matchPatternReading] <;> try exact .refl _
    split
    · split
      · cases tail with
        | none => exact ordered order path d 0 ps _
        | some x =>
          refine filt (ordered order path d 0 ps _) ?_
          intro a _ result ok
          obtain ⟨v,h,joined⟩ := Option.bind_eq_some_iff.mp ok
          exact Option.bind_eq_some_iff.mpr ⟨_,h,order.merge joined⟩
      · exact unordered order path d 0 ps _ _ _
    · exact .refl _
termination_by structural p _ => p

theorem Extends.ordered (order : Extends P Q) (path : List Nat) (d i : Nat) : ∀ ps ts,
    (matchArgsReading P ρ path d i ps ts).Sublist (matchArgsReading Q ρ path d i ps ts)
  | [],[] | [],_::_ | _::_,[] => .refl _
  | p::ps,t::ts => by
    simp only [matchArgsReading]
    exact order.join (term order _ d p t) (ordered order path d (i+1) ps ts)
termination_by structural ps _ => ps

theorem Extends.unordered (order : Extends P Q) (path : List Nat) (d i : Nat) : ∀ ps tail k ts,
    (matchBagReading P ρ path d i ps tail k ts).Sublist (matchBagReading Q ρ path d i ps tail k ts)
  | [],_,_,_ => .refl _
  | p::ps,tail,k,ts => by
    simp only [matchBagReading]
    apply List.Sublist.flatMap_right
    rintro ⟨t,j⟩ _
    exact order.join (term order _ d p t) (unordered order path d (i+1) ps tail k _)
termination_by structural ps _ _ _ => ps
end

theorem alphaExtends : Extends (· == ·) ReferenceStep.Frame.agrees := by
  intro s t same
  obtain rfl := beq_iff_eq.mp same
  simp [ReferenceStep.Frame.agrees]

#print axioms Extends.term

end Mettapedia.OSLF.MeTTaIL.Match
