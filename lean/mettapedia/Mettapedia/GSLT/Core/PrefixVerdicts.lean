module

public import Mathlib.Order.GaloisConnection.Defs
public import Mathlib.Data.Set.Lattice

/-! # Early answers justified by a prefix of observations

Compatibility specifies the complete behaviours admitted after a prefix.
Propagating every issued answer to compatible behaviours and taking the
answers common to all such behaviours form a Galois connection.
-/

@[expose] public section

namespace Mettapedia.GSLT.PrefixVerdicts

variable {Prefix Run Answer : Type*}

/-- All answers a policy could already have issued on this behaviour. -/
def issuedOn (compatible : Prefix → Run → Prop) (issued : Prefix → Set Answer) (run : Run) :
    Set Answer := {a | ∃ h, compatible h run ∧ a ∈ issued h}

/-- Answers that settle the contract on every compatible completion. -/
def guaranteed (compatible : Prefix → Run → Prop) (contract : Run → Set Answer) (h : Prefix) :
    Set Answer := {a | ∀ run, compatible h run → a ∈ contract run}

theorem earlyAnswer_adjoint (compatible : Prefix → Run → Prop) :
    GaloisConnection (issuedOn (Answer := Answer) compatible) (guaranteed compatible) := by
  intro issued contract
  constructor
  · intro sound h a sent run possible
    exact sound run ⟨h, possible, sent⟩
  · intro allowed run a happened
    obtain ⟨h, possible, sent⟩ := happened
    exact allowed h sent run possible

theorem remains_guaranteed {compatible : Prefix → Run → Prop} {h k : Prefix}
    (refines : ∀ r, compatible k r → compatible h r) (contract : Run → Set Answer) :
    guaranteed compatible contract h ⊆ guaranteed compatible contract k :=
  fun _ allowed r possible => allowed r (refines r possible)

theorem exact_answer_iff_constant (compatible : Prefix → Run → Prop) (value : Run → Answer) (h : Prefix)
    (realizable : ∃ r, compatible h r) :
    (guaranteed compatible (fun r => {value r}) h).Nonempty ↔
      ∀ r s, compatible h r → compatible h s → value r = value s := by
  constructor
  · rintro ⟨a, valid⟩ r s first second
    exact (Set.mem_singleton_iff.mp (valid r first)).symm.trans (Set.mem_singleton_iff.mp (valid s second))
  · intro agree
    obtain ⟨r, possible⟩ := realizable
    exact ⟨value r, fun s ok => Set.mem_singleton_iff.mpr (agree r s possible ok)⟩

inductive Verdict where
  | yes | no | pending
  deriving DecidableEq, Repr

noncomputable def classify (positive negative : Prop) : Option Verdict := by
  classical
  exact if positive then (if negative then some .pending else some .yes)
    else if negative then some .no else none

private theorem yes_iff (p n : Prop) : classify p n = some .yes ↔ p ∧ ¬n := by
  classical
  by_cases hp : p <;> by_cases hn : n <;> simp [classify, hp, hn]

private theorem no_iff (p n : Prop) : classify p n = some .no ↔ ¬p ∧ n := by
  classical
  by_cases hp : p <;> by_cases hn : n <;> simp [classify, hp, hn]

private theorem pending_iff (p n : Prop) : classify p n = some .pending ↔ p ∧ n := by
  classical
  by_cases hp : p <;> by_cases hn : n <;> simp [classify, hp, hn]

/-- The semantic verdict, with a separate outcome for an impossible prefix.
Computing it requires information about all permitted continuations. -/
noncomputable def verdict (compatible : Prefix → Run → Prop) (property : Run → Prop)
    (h : Prefix) : Option Verdict :=
  classify (∃ r, compatible h r ∧ property r) (∃ r, compatible h r ∧ ¬property r)

/-- A decision for each polarity implements the semantic verdict. An
impossible prefix admits neither polarity. -/
def fromPossibilities : Bool → Bool → Option Verdict
  | true, true => some .pending
  | true, false => some .yes
  | false, true => some .no
  | false, false => none

theorem fromPossibilities_exact (compatible : Prefix → Run → Prop) (property : Run → Prop) (h : Prefix)
    (pos neg : Bool) (positive : pos = true ↔ ∃ r, compatible h r ∧ property r)
    (negative : neg = true ↔ ∃ r, compatible h r ∧ ¬property r) :
    fromPossibilities pos neg = verdict compatible property h := by
  by_cases yes : ∃ r, compatible h r ∧ property r
  · have p := positive.mpr yes
    by_cases no : ∃ r, compatible h r ∧ ¬property r
    · simp only [p,negative.mpr no,verdict,classify,ite_eq_left yes,ite_eq_left no,fromPossibilities]
    · simp only [p,Bool.eq_false_iff.mpr (mt negative.mp no),verdict,classify,ite_eq_left yes,ite_eq_right no,fromPossibilities]
  · have p := Bool.eq_false_iff.mpr (mt positive.mp yes)
    by_cases no : ∃ r, compatible h r ∧ ¬property r
    · simp only [p,negative.mpr no,verdict,classify,ite_eq_right yes,ite_eq_left no,fromPossibilities]
    · simp only [p,Bool.eq_false_iff.mpr (mt negative.mp no),verdict,classify,ite_eq_right yes,ite_eq_right no,fromPossibilities]

theorem verdict_yes_iff {compatible : Prefix → Run → Prop} {property : Run → Prop} {h : Prefix}
    (realizable : ∃ r, compatible h r) :
    verdict compatible property h = some .yes ↔ ∀ r, compatible h r → property r := by
  rw [verdict, yes_iff]
  obtain ⟨r, ok⟩ := realizable
  constructor
  · intro answer s hs
    exact Classical.byContradiction fun bad => answer.2 ⟨s, hs, bad⟩
  · exact fun all => ⟨⟨r, ok, all r ok⟩, fun ⟨s, hs, bad⟩ => bad (all s hs)⟩

theorem verdict_no_iff {compatible : Prefix → Run → Prop} {property : Run → Prop} {h : Prefix}
    (realizable : ∃ r, compatible h r) :
    verdict compatible property h = some .no ↔ ∀ r, compatible h r → ¬property r := by
  rw [verdict, no_iff]
  obtain ⟨r, ok⟩ := realizable
  constructor
  · exact fun answer s hs good => answer.1 ⟨s, hs, good⟩
  · exact fun all => ⟨fun ⟨s, hs, good⟩ => all s hs good, ⟨r, ok, all r ok⟩⟩

theorem verdict_pending_iff (compatible : Prefix → Run → Prop) (property : Run → Prop) (h : Prefix) :
    verdict compatible property h = some .pending ↔
      (∃ r, compatible h r ∧ property r) ∧ (∃ r, compatible h r ∧ ¬property r) :=
  pending_iff _ _

theorem impossible_iff (compatible : Prefix → Run → Prop) (property : Run → Prop) (h : Prefix) :
    verdict compatible property h = none ↔ ¬∃ r, compatible h r := by
  classical
  change classify _ _ = none ↔ _
  by_cases p : ∃ r, compatible h r ∧ property r
  · obtain ⟨r,ok,hp⟩ := p
    have pos : ∃ r, compatible h r ∧ property r := ⟨r,ok,hp⟩
    have real : ∃ r, compatible h r := ⟨r,ok⟩
    by_cases n : ∃ r, compatible h r ∧ ¬property r <;> simp [classify,pos,n,real]
  · by_cases n : ∃ r, compatible h r ∧ ¬property r
    · obtain ⟨r,ok,bad⟩ := n
      have neg : ∃ r, compatible h r ∧ ¬property r := ⟨r,ok,bad⟩
      have real : ∃ r, compatible h r := ⟨r,ok⟩
      simp [classify,p,neg,real]
    · have impossible : ¬∃ r, compatible h r := by
        rintro ⟨r,ok⟩
        by_cases prop : property r
        · exact p ⟨r,ok,prop⟩
        · exact n ⟨r,ok,prop⟩
      simp [classify,p,n,impossible]

theorem definitive_stable {compatible : Prefix → Run → Prop} {property : Run → Prop} {h k : Prefix}
    (refines : ∀ r, compatible k r → compatible h r) (real : ∃ r, compatible k r)
    {v : Verdict} (definitive : v ≠ .pending) (concluded : verdict compatible property h = some v) :
    verdict compatible property k = some v := by
  have earlier : ∃ r, compatible h r := real.imp fun r => refines r
  cases v with
  | yes => exact (verdict_yes_iff real).mpr fun r ok => (verdict_yes_iff earlier).mp concluded r (refines r ok)
  | no => exact (verdict_no_iff real).mpr fun r ok => (verdict_no_iff earlier).mp concluded r (refines r ok)
  | pending => exact (definitive rfl).elim

/-- Either completion permits the same witness, while their full answer
sets differ. -/
example : let accepts : Bool → Set Nat := fun b => if b then {1,2} else {0,1}
    1 ∈ guaranteed (fun (_ : Unit) (_ : Bool) => True) accepts () ∧ accepts true ≠ accepts false := by
  dsimp
  constructor
  · intro run _
    cases run <;> simp
  · intro same
    have included : 2 ∈ ({0,1} : Set Nat) := same ▸ (by simp : 2 ∈ ({1,2} : Set Nat))
    simp at included

end Mettapedia.GSLT.PrefixVerdicts
