module

public import Mettapedia.GSLT.Compilation.Hosting.Premises.CheckedProposals

/-!
# Ordered alternatives and a checked functional proposal

An ordered scan skips just the histories withheld by the strategy.
An invalid record or a refusal stops the scan. The result retains
the winning record even when two proposals give the same value.

A functional proposal also claims an endpoint. Its absence or failure
to justify that endpoint invokes the ordinary proposer. A refusal
propagates unchanged. A valid but withheld record cannot invoke the
fallback to evade the strategy. Success establishes an unrestricted
answer, without any requirement of uniqueness.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Hosting.Premises.ReturnReplay

open CallReturn

universe u v
variable {Q V T I K : Type u} {Reason : Type v}
  {P : Program Q V T I}

variable [DecidableEq Q] [DecidableEq V]
  (reader : Reader P K) (book : Results Q V) (charge : Work Q V T K)
  (q : Q) (permit : List (Move Q V K) → Bool)
  {v : V} {ms : List (Move Q V K)} {paid : Nat}

section Ordered

def visible : Report Q V K Reason → Option (Report Q V K Reason)
  | .withheld => none
  | other => some other

variable (offers : List (Proposal Q V K Reason))

def ordered : Option (Report Q V K Reason) :=
  offers.findSome? (visible ∘ publish reader book charge q permit)

theorem ordered_none :
    ordered reader book charge q permit offers = none ↔
      ∀ p ∈ offers, publish reader book charge q permit p = .withheld := by
  rw [ordered,List.findSome?_eq_none_iff]
  apply forall_congr' fun p => forall_congr' fun _ => ?_
  simp only [Function.comp_apply]
  cases publish reader book charge q permit p <;> simp [visible]

theorem ordered_iff :
    ordered reader book charge q permit offers = some (.checked v ms paid) ↔
      permit ms ∧ replay reader book charge ms ⟨.call q,[]⟩ = some (⟨.returned v,[]⟩,paid) ∧
        ∃ before after, offers = before ++ .ok ms :: after ∧
          ∀ p ∈ before, publish reader book charge q permit p = .withheld := by
  rw [ordered,List.findSome?_eq_some_iff]
  constructor
  · rintro ⟨before,p,after,eq,showed,skipped⟩
    have accepted : publish reader book charge q permit p = .checked v ms paid := by
      simp only [Function.comp_apply] at showed
      cases h : publish reader book charge q permit p <;> simp_all only [visible,Option.some.injEq,
        reduceCtorEq,Report.checked.injEq]
    obtain ⟨rfl,allowed,ran⟩ := (checked_iff ..).mp accepted
    exact ⟨allowed,ran,before,after,eq,(ordered_none reader book charge q permit before).mp
      (List.findSome?_eq_none_iff.mpr skipped)⟩
  · rintro ⟨allowed,ran,before,after,eq,skipped⟩
    refine ⟨before,.ok ms,after,eq,?_,?_⟩
    · have accepted := (checked_iff reader book charge q permit (Reason := Reason)).mpr
        ⟨rfl,allowed,ran⟩
      simp [accepted,visible]
    · intro p mem
      simp [skipped p mem,visible]

theorem ordered_sound (valid : book.Valid P)
    (yes : ordered reader book charge q permit offers = some (.checked v ms paid)) :
    P.leastModel q v := by
  obtain ⟨allowed,ran,_⟩ := (ordered_iff ..).mp yes
  exact published_answer reader book charge q permit valid
    ((checked_iff reader book charge q permit (Reason := Reason) (offer := .ok ms)).mpr
      ⟨rfl,allowed,ran⟩)

end Ordered

section Functional

abbrev Claim (Q V K : Type u) (Reason : Type v) :=
  Except Reason (Option (V × List (Move Q V K)))

def attempt : Claim Q V K Reason → Option (Report Q V K Reason)
  | .error why => some (.refused why)
  | .ok none => none
  | .ok (some (expected,moves)) =>
    match publish (Reason := Reason) reader book charge q (fun _ => true) (.ok moves) with
    | .checked value evidence cost =>
      if expected = value then
        some (if permit evidence then .checked value evidence cost else .withheld)
      else none
    | _ => none

variable (fast : Claim Q V K Reason) (ordinary : Unit → Proposal Q V K Reason)

def functional : Report Q V K Reason :=
  match attempt reader book charge q permit fast with
  | some r => r
  | none => publish reader book charge q permit (ordinary ())

theorem attempt_iff :
    attempt reader book charge q permit fast = some (.checked v ms paid) ↔
      fast = .ok (some (v,ms)) ∧ permit ms ∧
      replay reader book charge ms ⟨.call q,[]⟩ = some (⟨.returned v,[]⟩,paid) := by
  constructor
  · intro yes
    unfold attempt at yes
    split at yes
    · cases yes
    · cases yes
    · split at yes
      · rename_i actual evidence amount checked
        split at yes
        · rename_i same
          split at yes
          · cases yes
            obtain ⟨eq,_,ran⟩ := (checked_iff ..).mp checked
            cases eq
            exact ⟨by rw [same],by assumption,ran⟩
          · cases yes
        · cases yes
      · cases yes
  · rintro ⟨rfl,pass,ran⟩
    simp [attempt,publish,pass,ran]

theorem declined_iff :
    attempt reader book charge q permit fast = none ↔
      fast = .ok none ∨
      ∃ value moves, fast = .ok (some (value,moves)) ∧
        ¬ ∃ cost, replay reader book charge moves ⟨.call q,[]⟩ = some (⟨.returned value,[]⟩,cost) := by
  constructor
  · intro no
    unfold attempt at no
    split at no
    · contradiction
    · exact .inl rfl
    · rename_i v ms
      refine .inr ⟨v,ms,rfl,?_⟩
      rintro ⟨n,ran⟩
      simp [publish,ran] at no
  · rintro (rfl | ⟨v,ms,rfl,no⟩)
    · rfl
    · rw [attempt]
      split
      · rename_i actual evidence amount checked
        obtain ⟨eq,_,ran⟩ := (checked_iff ..).mp checked
        cases eq
        split
        · rename_i same
          subst actual
          exact False.elim (no ⟨_,ran⟩)
        · rfl
      · rfl

theorem functional_iff :
    functional reader book charge q permit fast ordinary = .checked v ms paid ↔
      permit ms ∧ replay reader book charge ms ⟨.call q,[]⟩ = some (⟨.returned v,[]⟩,paid) ∧
        (fast = .ok (some (v,ms)) ∨
          (attempt reader book charge q permit fast = none ∧ ordinary () = .ok ms)) := by
  constructor
  · intro yes
    unfold functional at yes
    split at yes
    · rename_i r checked
      subst r
      obtain ⟨issued,allowed,ran⟩ := (attempt_iff ..).mp checked
      exact ⟨allowed,ran,.inl issued⟩
    · obtain ⟨issued,allowed,ran⟩ := (checked_iff ..).mp yes
      exact ⟨allowed,ran,.inr ⟨by assumption,issued⟩⟩
  · rintro ⟨allowed,ran,primary | ⟨declined,supplied⟩⟩
    · rw [functional,(attempt_iff reader book charge q permit fast).mpr ⟨primary,allowed,ran⟩]
    · rw [functional,declined]
      exact (checked_iff ..).mpr ⟨supplied,allowed,ran⟩

theorem functional_sound (valid : book.Valid P)
    (yes : functional reader book charge q permit fast ordinary = .checked v ms paid) :
    P.leastModel q v := by
  obtain ⟨allowed,ran,_⟩ := (functional_iff ..).mp yes
  exact published_answer reader book charge q permit valid
    ((checked_iff reader book charge q permit (Reason := Reason) (offer := .ok ms)).mpr
      ⟨rfl,allowed,ran⟩)

end Functional

#print axioms ordered_iff
#print axioms ordered_sound
#print axioms declined_iff
#print axioms functional_iff
#print axioms functional_sound

end Mettapedia.GSLT.Compilation.Hosting.Premises.ReturnReplay
