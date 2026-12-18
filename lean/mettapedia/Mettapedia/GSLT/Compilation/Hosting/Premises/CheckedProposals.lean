module

public import Mettapedia.GSLT.Compilation.Hosting.Premises.ReturnRestrictions
public import Mettapedia.GSLT.Compilation.Hosting.Premises.LeastModel

/-!
# Selection of checked returns

A proposer may decline a call or supply a record assembled by any
search. The reader checks the record to the end of the outermost call.
Only then may a strategy select it. A history test can inspect earlier
choices, nested calls and repeated uses of a result.

The charge belongs to replay of this record. It is independent of the
effort spent proposing records. A cached answer has to be licensed at
its full request in the same program.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Hosting.Premises.ReturnReplay

open CallReturn

universe u v
variable {Q V T I K : Type u} {Reason : Type v}
  {P : Program Q V T I}

abbrev Proposal (Q V K : Type u) (Reason : Type v) :=
  Except Reason (List (Move Q V K))

inductive Report (Q V K : Type u) (Reason : Type v) where
  | refused (reason : Reason)
  | invalid
  | withheld
  | checked (value : V) (moves : List (Move Q V K)) (paid : Nat)
  deriving DecidableEq

variable [DecidableEq Q] [DecidableEq V]
  (reader : Reader P K) (book : Results Q V) (charge : Work Q V T K)
  (q : Q) (permit : List (Move Q V K) → Bool)

def publish : Proposal Q V K Reason → Report Q V K Reason
  | .error reason => .refused reason
  | .ok moves =>
    match replay reader book charge moves ⟨.call q,[]⟩ with
    | some (⟨.returned value,[]⟩,paid) =>
      if permit moves then .checked value moves paid else .withheld
    | _ => .invalid

variable {offer : Proposal Q V K Reason} {v : V} {ms : List (Move Q V K)} {paid : Nat}

theorem checked_iff :
    publish reader book charge q permit offer = .checked v ms paid ↔
      offer = .ok ms ∧ permit ms ∧
        replay reader book charge ms ⟨.call q,[]⟩ = some (⟨.returned v,[]⟩,paid) := by
  constructor
  · intro yes
    unfold publish at yes
    split at yes
    · contradiction
    split at yes
    · split at yes
      · cases yes
        exact ⟨rfl,by assumption,by assumption⟩
      · contradiction
    · contradiction
  · rintro ⟨rfl,selected,ran⟩
    simp [publish,ran,selected]

theorem refused_iff {why : Reason} :
    publish reader book charge q permit offer = .refused why ↔ offer = .error why := by
  cases offer with
  | error => simp [publish]
  | ok ms => simp only [publish]; split <;> simp [ite_eq_iff]

theorem withheld_iff :
    publish reader book charge q permit offer = .withheld ↔
      ∃ moves v paid, offer = .ok moves ∧ permit moves = false ∧
        replay reader book charge moves ⟨.call q,[]⟩ = some (⟨.returned v,[]⟩,paid) := by
  constructor
  · intro yes
    unfold publish at yes
    split at yes
    · contradiction
    split at yes
    · rename_i v paid ran
      split at yes
      · contradiction
      · exact ⟨_,v,paid,rfl,Bool.eq_false_iff.mpr (by assumption),ran⟩
    · contradiction
  · rintro ⟨moves,x,n,rfl,denied,ran⟩
    simp [publish,ran,denied]

theorem invalid_iff :
    publish reader book charge q permit offer = .invalid ↔
      ∃ moves, offer = .ok moves ∧
        ¬ ∃ v paid, replay reader book charge moves ⟨.call q,[]⟩ = some (⟨.returned v,[]⟩,paid) := by
  constructor
  · intro yes
    unfold publish at yes
    split at yes
    · contradiction
    · rename_i moves
      refine ⟨_,rfl,?_⟩
      rintro ⟨v,n,ran⟩
      cases h : permit moves <;> simp [ran,h] at yes
  · rintro ⟨moves,rfl,impossible⟩
    rw [publish]
    split
    · exact False.elim (impossible ⟨_,_,by assumption⟩)
    · rfl

theorem published_sound (valid : book.Valid P)
    (yes : publish reader book charge q permit offer = .checked v ms paid) :
    ∃ log, Evaluation P (.call q) v log := by
  have ran := ((checked_iff ..).mp yes).2.2
  obtain ⟨log,walk⟩ := replay_sound reader valid charge ran
  exact ⟨log,(walk_iff P).mp walk⟩

theorem published_answer (valid : book.Valid P)
    (yes : publish reader book charge q permit offer = .checked v ms paid) :
    P.leastModel q v :=
  (P.leastModel_iff_derivable q v).mpr (published_sound reader book charge q permit valid yes)

/-- Allowing additional histories preserves the exact record and cost. -/
theorem published_mono {more : List (Move Q V K) → Bool}
    (allows : ∀ moves, permit moves → more moves)
    (yes : publish reader book charge q permit offer = .checked v ms paid) :
    publish reader book charge q more offer = .checked v ms paid := by
  obtain ⟨supplied,pass,ran⟩ := (checked_iff ..).mp yes
  exact (checked_iff ..).mpr ⟨supplied,allows _ pass,ran⟩

variable {S : Program Q V T I} {base : Reader P K} {part : Reader S K} {keep : K → Bool}

/-- A static restriction of the reader can be checked on the entered
tickets of the unrestricted run. The whole history test still applies. -/
theorem Restriction.checked_iff (h : Restriction base part keep) :
    publish part book charge q permit offer = .checked v ms paid ↔
      publish base book charge q permit offer = .checked v ms paid ∧
      (ms.filterMap Move.entry?).all keep := by
  rw [ReturnReplay.checked_iff,ReturnReplay.checked_iff,h.run]
  cases (ms.filterMap Move.entry?).all keep <;> simp

/-- Only the original program has to license a memoized citation when
the desired conclusion is unrestricted derivability. -/
theorem Restriction.published_answer (h : Restriction base part keep) (valid : book.Valid P)
    (yes : publish part book charge q permit offer = .checked v ms paid) :
    P.leastModel q v :=
  ReturnReplay.published_answer base book charge q permit valid
    ((h.checked_iff book charge q permit).mp yes).1

theorem unit_charge {before after : State Q V T}
    (run : replay reader book (fun _ _ => 1) ms before = some (after,paid)) :
    paid = ms.length := by
  induction ms generalizing before paid with
  | nil => simp [replay] at run; exact run.2.symm
  | cons m ms ih =>
    rw [replay] at run
    obtain ⟨mid,_,tail⟩ := Option.bind_eq_some_iff.mp run
    obtain ⟨⟨last,n⟩,seen,result⟩ := Option.bind_eq_some_iff.mp tail
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj result)
    simp [ih seen,Nat.add_comm]

#print axioms checked_iff
#print axioms published_answer
#print axioms Restriction.checked_iff
#print axioms Restriction.published_answer

end Mettapedia.GSLT.Compilation.Hosting.Premises.ReturnReplay
