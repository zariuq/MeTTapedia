module

public import Mettapedia.Machines.TIsa.Funded.RetainedLayout

/-!
# Entry checks across a suspension

The entry predicate separates facts about the region table and backing
storage from facts about this visit's arguments and debit. For a retained
invocation, full admission at the next visit is equivalent to checking
the latter two. With no typed arguments and a reset debit these conditions
are automatic. An invalid debit or an external change of backing can
break the conclusion.

The program supplies the entry declaration. Any number of the extended
word blocks may run between visits. At an external boundary the host
still has to keep the same frame and region ownership, including the
association of v0 to the physical frame.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Machines.TIsa.FundedLoop.RetainedLayout

open SourceSyntax WordExecution EntryValidity TypeAdmission

variable {s t : State} {p : Program}

theorem recheck (entry : Entry p s) (retained : Keeps s t) :
    Entry p t ↔ Inv (entryTyping p) t ∧ Valid t := by
  constructor
  · exact fun h => ⟨h.typed,h.receipt⟩
  · rintro ⟨typed,valid⟩
    refine ⟨?_,?_,retained.backed entry.backed,?_,?_,?_,?_,?_,typed,valid⟩
    · rw [retained.regions]
      exact entry.fits
    · unfold FrameWords.Coherent
      rw [retained.frame,retained.regions]
      exact entry.coherent
    · rw [retained.regions]
      exact entry.modes
    · rw [retained.regions]
      exact entry.long
    · rw [retained.regions]
      exact entry.alignedBase
    · rw [retained.regions]
      exact entry.nonnull
    · rw [retained.regions]
      exact entry.separate

/-- The caller owns the next argument registers and the visit's ledger. -/
def renew (t : State) (args : Registers) (budget debit : Word) : State :=
  { t with registers := args, budget := budget, spent := debit }

theorem renew_keeps (args : Registers) (budget debit : Word) :
    Keeps t (renew t args budget debit) := ⟨rfl,rfl,id⟩

theorem repeated (entry : Entry p s) {b : Block} (valid : Closed b)
    (args : Registers) (budget debit : Word) :
    let next := renew (b.run s).after args budget debit
    Entry p next ↔
      (∀ r ty, entryTyping p r = some ty → ty.Holds s.regions (args r)) ∧
        debit.toNat ≤ budget.toNat := by
  intro next
  have kept : Keeps s next := (valid s).trans (renew_keeps _ _ _)
  rw [recheck entry kept]
  unfold TypeAdmission.Inv
  rw [kept.regions]
  rfl

theorem no_arguments (entry : Entry p s) (none : p.entry = [])
    {b : Block} (valid : Closed b) (args : Registers) (budget : Word) :
    Entry p (renew (b.run s).after args budget 0) := by
  apply (repeated entry valid args budget 0).mpr
  refine ⟨?_, Nat.zero_le _⟩
  intro r ty typed
  simp [entryTyping,none] at typed

/-- Take the next segment from the retained invocation and keep the
same proof available to the following segment. -/
theorem resumed_program (entry : Entry p s) (none : p.entry = [])
    (code : Extended.Form Regions.WordOperation) (args : Registers) (budget : Word) :
    let b := (Extended.meaning (Regions.WordOperation.family 0).operation code).close
    Entry p (renew (b.run s).after args budget 0) :=
  no_arguments entry none
    (meaning (Regions.WordOperation.family 0).operation operation code).close
    args budget

namespace Controls

open EntryValidity.Controls (program whole whole_entry holed holed_not_entry)

theorem backing_lost :
    Inv (entryTyping program) holed ∧ Valid holed ∧ ¬ Entry program holed :=
  ⟨whole_entry.typed,whole_entry.receipt,holed_not_entry⟩

theorem overdrawn (budget debit : Word) (short : budget.toNat < debit.toNat) :
    ¬ Entry program (renew whole whole.registers budget debit) := by
  intro ok
  exact Nat.not_le.mpr short ok.receipt

theorem renewed_pointer :
    Entry program (renew whole whole.registers 27 3) :=
  (recheck whole_entry (renew_keeps _ _ _)).mpr ⟨whole_entry.typed,by unfold Valid; decide +kernel⟩

end Controls
end Mettapedia.Machines.TIsa.FundedLoop.RetainedLayout
