module

public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.Arithmetic
public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.PowerBounds
public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.Focus

/-!
# Reading a lower bound in the literal logic

The witness gives the same digit term to the arithmetic result and to
the positive order comparison. The forward implications work under
arbitrary local hypotheses and lines. The converse needs them to be
silent about arithmetic, since an assumed sum need not hold.
-/

@[expose] public section

set_option autoImplicit false
set_option maxRecDepth 32768
set_option Elab.async false
set_option smartUnfolding false

namespace Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource

open Mettapedia.GSLT.LanguageDef
open Mettapedia.GSLT.LanguageDef.ModuleSource hiding Expr Theory
open Mettapedia.GSLT.LanguageDef.Parametric
open Mettapedia.GSLT.Compilation.Correctness
open Mettapedia.GSLT.Compilation.Correctness.JudgmentsWithProofs
open Mettapedia.OSLF.Binding
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.Interface.Frames (Frame)
open FamilyFormation
open FamilyFormation.WrittenOut hiding J Terms image
open CodedDerivations
open GuardedPremises (Query Facts)
open Ordinary (From from_iff)

namespace Arithmetic.PowerBounds

open Digits

noncomputable section

variable {V : Type} [DecidableEq V] {B : Frame (Constructor.signature Terms V)}
    {Γ : List (Ty H V)} {A : ClosedJudgment Judged B → Prop} {hs : Facts Judged B Γ}
    {op : Operation} {j k n m : T B Γ digits}

/-- The two premises for `Computes` and `IsAtMost`, sharing one result. -/
abbrev Supply (D : Query Judged B → Prop) (hs : Facts Judged B Γ)
    (op : Operation) (j n m : T B Γ digits) : Prop :=
  ∃ p d : T B Γ digits, D ⟨Γ, hs, (Statement.gives op j n p).judgment⟩ ∧
    D ⟨Γ, hs, (Statement.sum m d p).judgment⟩

section
variable (X : Places V) (M : Places B.Names)
include X M

section
variable (C : GuardedPremises.Interpretation B) {I : Instances Judged B}

theorem supply {L : Type} (f : L → T B Γ digits) {j n m : Digits L} (h : Bounded op j n m) :
    Supply (DerivesWith (reconstructed logicText) B C I) hs op (j.term f) (n.term f) (m.term f) := by
  obtain ⟨p, d, gives, _, diff⟩ := h
  exact ⟨p.term f, d.term f, derives_of_derived X M C hs f gives, derives_of_derived X M C hs f diff⟩

variable (quiet : ∀ ps q, I ps q → ¬ AboutNumbers q.conclusion)
    (clean : ∀ h ∈ hs, ¬ AboutNumbers h)
include quiet clean

theorem supply_iff (op : Operation) (j n m : Digits (Rest B Γ)) :
    Supply (DerivesWith (reconstructed logicText) B C I) hs op j.spelled n.spelled m.spelled ↔
      Bounded op j n m := by
  constructor
  · rintro ⟨p, d, gives, diff⟩
    obtain ⟨p, rfl⟩ := exists_spelled X M p
    obtain ⟨d, rfl⟩ := exists_spelled X M d
    have sum := (Arithmetic.derives_iff X M C quiet clean (.sum m d p)).mp diff
    exact ⟨p, d, (Arithmetic.derives_iff X M C quiet clean (.gives op j n p)).mp gives,
      sum_commute sum, sum⟩
  · exact supply X M C Rest.term

theorem supply_power {a b : Nat} (base : Written j a) (exp : Written n b)
    (prev : DerivesWith (reconstructed logicText) B C I ⟨Γ, hs, (Statement.next k j).judgment⟩)
    (small : m = zeroTerm ∨ m = oddTerm zeroTerm) :
    Supply (DerivesWith (reconstructed logicText) B C I) hs .pow j n m := by
  obtain ⟨j, rfl⟩ := exists_spelled X M j
  obtain ⟨k, rfl⟩ := exists_spelled X M k
  obtain ⟨n, rfl⟩ := exists_spelled X M n
  obtain ⟨m, rfl⟩ := exists_spelled X M m
  have step := (Arithmetic.derives_iff X M C quiet clean (.next k j)).mp prev
  have size : m = zero ∨ m = odd zero :=
    small.imp (fun e => spelled_injective e) (fun e => spelled_injective e)
  exact supply X M C Rest.term (power (written_spelled.mp base) (written_spelled.mp exp) step size)

theorem supply_shift {a b : Nat} (base : Written j a) (exp : Written n b)
    (regular : j = zeroTerm ∨ 0 < a)
    (diff : DerivesWith (reconstructed logicText) B C I ⟨Γ, hs, (Statement.sum k m j).judgment⟩) :
    Supply (DerivesWith (reconstructed logicText) B C I) hs .shiftLeft j n m := by
  obtain ⟨j, rfl⟩ := exists_spelled X M j
  obtain ⟨k, rfl⟩ := exists_spelled X M k
  obtain ⟨n, rfl⟩ := exists_spelled X M n
  obtain ⟨m, rfl⟩ := exists_spelled X M m
  have step := (Arithmetic.derives_iff X M C quiet clean (.sum k m j)).mp diff
  exact supply X M C Rest.term (shift (written_spelled.mp base) (written_spelled.mp exp)
    (regular.imp (fun e => spelled_injective e) id) step)

/-- A separately derived answer can be used in place of the chosen
one, with the sum proved at precisely that term. -/
theorem supply_gap {p : T B Γ digits} (which : op = .shiftLeft ∨ op = .pow)
    (known : Supply (DerivesWith (reconstructed logicText) B C I) hs op j n m)
    (answer : DerivesWith (reconstructed logicText) B C I
      ⟨Γ, hs, (Statement.gives op j n p).judgment⟩) :
    ∃ d, DerivesWith (reconstructed logicText) B C I ⟨Γ, hs, (Statement.sum m d p).judgment⟩ := by
  obtain ⟨j, rfl⟩ := exists_spelled X M j
  obtain ⟨n, rfl⟩ := exists_spelled X M n
  obtain ⟨m, rfl⟩ := exists_spelled X M m
  obtain ⟨p, rfl⟩ := exists_spelled X M p
  have bound := (supply_iff X M C quiet clean op j n m).mp known
  have given := (Arithmetic.derives_iff X M C quiet clean (.gives op j n p)).mp answer
  obtain ⟨d, sum⟩ := sum_for_result which bound given
  exact ⟨d.spelled, (Arithmetic.derives_iff X M C quiet clean (.sum m d p)).mpr sum⟩

end

abbrev Response (A : ClosedJudgment Judged B → Prop) (hs : Facts Judged B Γ)
    (op : Operation) (j n m : T B Γ digits) : Prop := Supply (From A) hs op j n m

omit X M in
theorem response_iff (C : GuardedPremises.Interpretation B) :
    Response A hs op j n m ↔
      Supply (DerivesWith (reconstructed logicText) B C (EqualityLaw ⊔ Lines A)) hs op j n m := by
  constructor
  · rintro ⟨p, d, gives, sum⟩
    exact ⟨p, d, (from_iff C _).mp gives, (from_iff C _).mp sum⟩
  · rintro ⟨p, d, gives, sum⟩
    exact ⟨p, d, (from_iff C _).mpr gives, (from_iff C _).mpr sum⟩

/-- All instantiations of the leaves are allowed. The forward proof
uses only the arithmetic inferences of the authored logic. -/
theorem render {L : Type} (f : L → T B Γ digits) {j n m : Digits L} (h : Bounded op j n m) :
    Response A hs op (j.term f) (n.term f) (m.term f) := by
  obtain ⟨C⟩ := exists_interpretation B
  exact (response_iff C).mpr (supply X M C f h)

variable (lines : ∀ a, A a → ¬ AboutNumbers a) (clean : ∀ h ∈ hs, ¬ AboutNumbers h)
include lines clean

private theorem on_page (x : Statement (Digits (Rest B Γ))) :
    From A ⟨Γ, hs, (x.map Digits.spelled).judgment⟩ ↔ Derived x := by
  obtain ⟨C⟩ := exists_interpretation B
  exact (from_iff C _).trans (Arithmetic.derives_iff X M C (quiet_lines lines) clean x)

/-- Every result and difference that the logic can supply can be
read back, including noncanonical spellings and open tails. -/
theorem page_iff (op : Operation) (j n m : Digits (Rest B Γ)) :
    Response A hs op j.spelled n.spelled m.spelled ↔ Bounded op j n m := by
  obtain ⟨C⟩ := exists_interpretation B
  exact (response_iff C).trans (supply_iff X M C (quiet_lines lines) clean op j n m)

/-- Under the arithmetic premises of `BoundPower`, these are precisely
the terms for which one can produce the two logic judgments. -/
theorem power_page_iff (prev : From A ⟨Γ, hs, (Statement.next k j).judgment⟩)
    (small : m = zeroTerm ∨ m = oddTerm zeroTerm) :
    Response A hs .pow j n m ↔ ∃ b, Written n b ∧ (b = 0 ∨ ∃ a, Written j a) := by
  obtain ⟨j, rfl⟩ := exists_spelled X M j
  obtain ⟨k, rfl⟩ := exists_spelled X M k
  obtain ⟨n, rfl⟩ := exists_spelled X M n
  obtain ⟨m, rfl⟩ := exists_spelled X M m
  have step := (on_page X M lines clean (.next k j)).mp prev
  have size : m = zero ∨ m = odd zero :=
    small.imp (fun e => spelled_injective e) (fun e => spelled_injective e)
  rw [page_iff X M lines clean, power_iff step size]
  simp only [written_spelled]

/-- In the logic the nonzero condition for a shift is equivalent to
the existence of a predecessor. The distance may be open for zero. -/
theorem shift_page_iff (diff : From A ⟨Γ, hs, (Statement.sum k m j).judgment⟩) :
    Response A hs .shiftLeft j n m ↔
      j = zeroTerm ∨ ∃ b, Written n b ∧ (∃ i, From A ⟨Γ, hs, (Statement.next i j).judgment⟩) ∧
        (b = 0 ∨ ∃ a, Written m a) := by
  obtain ⟨j, rfl⟩ := exists_spelled X M j
  obtain ⟨k, rfl⟩ := exists_spelled X M k
  obtain ⟨n, rfl⟩ := exists_spelled X M n
  obtain ⟨m, rfl⟩ := exists_spelled X M m
  have step := (on_page X M lines clean (.sum k m j)).mp diff
  have empty : j.spelled = zeroTerm ↔ j = zero :=
    ⟨fun e => spelled_injective e, by rintro rfl; rfl⟩
  have pos : (∃ i, From A ⟨Γ, hs, (Statement.next i j.spelled).judgment⟩) ↔
      0 < j.value (fun _ => 0) := by
    rw [← next_iff_positive]
    constructor
    · rintro ⟨i, pred⟩
      obtain ⟨i, rfl⟩ := exists_spelled X M i
      exact ⟨i, (on_page X M lines clean (.next i j)).mp pred⟩
    · rintro ⟨i, pred⟩
      exact ⟨i.spelled, (on_page X M lines clean (.next i j)).mpr pred⟩
  rw [page_iff X M lines clean, shift_iff step, empty]
  simp only [written_spelled, pos]

/-- In a context without extra arithmetic, no alternative output
spelling can supply the missing shift of a redundant zero. -/
theorem no_padded_zero (n : T B Γ digits) :
    ¬ Response A hs .shiftLeft (evenTerm zeroTerm) n zeroTerm := by
  obtain ⟨n, rfl⟩ := exists_spelled X M n
  intro h
  obtain ⟨p, _, value, _, _⟩ := (page_iff X M lines clean .shiftLeft (even zero) n zero).mp h
  exact (padded_zero n).2.2 ⟨p, value⟩

/-- On the original numeral terms the response is exactly the
numerical comparison. -/
theorem numeral_page_iff (op : Operation) (a b m : Nat) :
    Response A hs op (numeral a) (numeral b) (numeral m) ↔ m ≤ op.apply a b := by
  have h := (page_iff X M lines clean op (number a) (number b) (number m)).trans
    (canonical_iff op a b m)
  simpa only [Digits.spelled, term_number] using h

end

end
end Arithmetic.PowerBounds
end Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource
