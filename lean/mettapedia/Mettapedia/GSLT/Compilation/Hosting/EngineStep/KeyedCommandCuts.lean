module

public import Mathlib.Data.Finset.Basic
public import Mettapedia.Machines.VersionedValidation.ReadReceipts
public import Mettapedia.Languages.ProcessCalculi.MeTTaCalculus.OccurrenceCommits.Commits

/-!
# Keyed publication as an occurrence firing

The declaration selects a key within a destination. An unkeyed atom
has its own occurrence. In a keyed destination the last written atom
at a key supplies the value, and a live occupant of that key is consumed
by the same firing. The ordered evidence still names explicit reads and
takes. In particular a read of a displaced cell is a read of the
pre-state, and the fresh published occurrence has its own identity.
-/


@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Hosting.EngineStep.KeyedCommandCuts

open Mettapedia.Languages.ProcessCalculi.MeTTaCalculus.OccurrenceCommits
  (Commit Enabled PredicateQuery fire mem_fire)
open Mettapedia.Machines.VersionedValidation

variable {Occ Key Atom Source Stamp : Type} [DecidableEq Key]

/-- `Key` includes the destination and the selected fields of the atom. -/
def occupiedBy (key : Occ → Option Key) (written : List Occ) (occ : Occ) : Bool :=
  match key occ with
  | none => false
  | some k => written.any (fun out => key out == some k)

theorem occupiedBy_iff (key : Occ → Option Key) (written : List Occ) (occ : Occ) :
    occupiedBy key written occ = true ↔ ∃ k, key occ = some k ∧ ∃ out ∈ written, key out = some k := by
  cases atKey : key occ <;> simp [occupiedBy, atKey, List.any_eq_true]

def lastMakes (key : Occ → Option Key) : List Occ → List Occ
  | [] => []
  | first :: later =>
    if occupiedBy key later first then lastMakes key later else first :: lastMakes key later

theorem lastMakes_sublist (key : Occ → Option Key) : ∀ written, (lastMakes key written).Sublist written
  | [] => .slnil
  | first :: later => by
      simp only [lastMakes]
      split
      · exact (lastMakes_sublist key later).cons first
      · exact (lastMakes_sublist key later).cons_cons first

theorem last_written_survives (key : Occ → Option Key) {out : Occ} {later : List Occ}
    (last : occupiedBy key later out = false) : ∀ earlier, out ∈ lastMakes key (earlier ++ out :: later)
  | [] => by simp [lastMakes, last]
  | first :: rest => by
      simp only [List.cons_append, lastMakes]
      split
      · exact last_written_survives key last rest
      · exact List.mem_cons_of_mem _ (last_written_survives key last rest)

theorem lastMakes_covers (key : Occ → Option Key) (k : Key) : ∀ written,
    (∃ o ∈ lastMakes key written, key o = some k) ↔ ∃ o ∈ written, key o = some k
  | [] => by simp [lastMakes]
  | first :: later => by
      simp only [lastMakes]
      split
      · rename_i replaced
        rw [lastMakes_covers key k later]
        refine ⟨fun ⟨o, present, picked⟩ => ⟨o, List.mem_cons_of_mem _ present, picked⟩, ?_⟩
        rintro ⟨o, present, picked⟩
        rcases List.mem_cons.mp present with rfl | inTail
        · obtain ⟨earlierKey, exactKey, laterOne⟩ := (occupiedBy_iff key later o).mp replaced
          exact (Option.some.inj (exactKey.symm.trans picked)) ▸ laterOne
        · exact ⟨o, inTail, picked⟩
      · constructor
        · rintro ⟨o, present, picked⟩
          rcases List.mem_cons.mp present with rfl | inTail
          · exact ⟨o, List.mem_cons_self, picked⟩
          · obtain ⟨out, found, exactKey⟩ := (lastMakes_covers key k later).mp ⟨o, inTail, picked⟩
            exact ⟨out, List.mem_cons_of_mem _ found, exactKey⟩
        · rintro ⟨o, present, picked⟩
          rcases List.mem_cons.mp present with rfl | inTail
          · exact ⟨o, List.mem_cons_self, picked⟩
          · obtain ⟨out, found, exactKey⟩ := (lastMakes_covers key k later).mpr ⟨o, inTail, picked⟩
            exact ⟨out, List.mem_cons_of_mem _ found, exactKey⟩

theorem lastMakes_unique (key : Occ → Option Key) : ∀ written o₁ o₂ k,
    o₁ ∈ lastMakes key written → o₂ ∈ lastMakes key written →
      key o₁ = some k → key o₂ = some k → o₁ = o₂
  | [], _, _, _, present, _, _, _ => (List.not_mem_nil present).elim
  | first :: later, o₁, o₂, k, mem₁, mem₂, at₁, at₂ => by
      simp only [lastMakes] at mem₁ mem₂
      split at mem₁
      · rename_i replaced
        have tail₂ : o₂ ∈ lastMakes key later := by simpa only [ite_eq_left replaced] using mem₂
        exact lastMakes_unique key later o₁ o₂ k mem₁ tail₂ at₁ at₂
      · rename_i unshadowed
        simp only [ite_eq_right unshadowed] at mem₂
        rcases List.mem_cons.mp mem₁ with rfl | tail₁ <;> rcases List.mem_cons.mp mem₂ with rfl | tail₂
        · rfl
        · exact (unshadowed ((occupiedBy_iff key later o₁).mpr
            ⟨k, at₁, o₂, (lastMakes_sublist key later).subset tail₂, at₂⟩)).elim
        · exact (unshadowed ((occupiedBy_iff key later o₂).mpr
            ⟨k, at₂, o₁, (lastMakes_sublist key later).subset tail₁, at₁⟩)).elim
        · exact lastMakes_unique key later o₁ o₂ k tail₁ tail₂ at₁ at₂

structure Written (Occ Atom : Type) where
  takes : List Occ
  reads : List Occ
  makes : List Occ
  queries : List (PredicateQuery Occ Atom) := []

variable [DecidableEq Occ]

def displaced (key : Occ → Option Key) (live : Finset Occ) (intent : Written Occ Atom) : Finset Occ :=
  live.filter (fun o => occupiedBy key intent.makes o = true) \ intent.takes.toFinset

/-- A read of a consumed cell remains in `intent.reads`.
Only the surviving reads become persistent `Commit.kept` occurrences. -/
def resolve (key : Occ → Option Key) (live : Finset Occ) (intent : Written Occ Atom) : Commit Occ Atom :=
  let consumed := intent.takes.toFinset ∪ displaced key live intent
  ⟨consumed, intent.reads.toFinset \ consumed,
    (lastMakes key intent.makes).toFinset, intent.queries⟩

theorem mem_resolved_fire (key : Occ → Option Key) (live : Finset Occ) (intent : Written Occ Atom) (o : Occ) :
    o ∈ fire live (resolve key live intent) ↔
      o ∈ lastMakes key intent.makes ∨ (o ∈ live ∧ o ∉ intent.takes ∧ occupiedBy key intent.makes o = false) := by
  cases atKey : occupiedBy key intent.makes o <;> simp [mem_fire, resolve, displaced, atKey] <;> tauto

def UniqueKeys (key : Occ → Option Key) (live : Finset Occ) : Prop :=
  ∀ x ∈ live, ∀ y ∈ live, ∀ k, key x = some k → key y = some k → x = y

theorem resolve_unique (key : Occ → Option Key) {live : Finset Occ} (valid : UniqueKeys key live)
    (intent : Written Occ Atom) : UniqueKeys key (fire live (resolve key live intent)) := by
  intro x memX y memY k atX atY
  rcases (mem_resolved_fire key live intent x).mp memX with madeX | oldX <;>
    rcases (mem_resolved_fire key live intent y).mp memY with madeY | oldY
  · exact lastMakes_unique key intent.makes x y k madeX madeY atX atY
  · have replaced := (occupiedBy_iff key intent.makes y).mpr
        ⟨k, atY, x, (lastMakes_sublist key intent.makes).subset madeX, atX⟩
    rw [oldY.2.2] at replaced
    cases replaced
  · have replaced := (occupiedBy_iff key intent.makes x).mpr
        ⟨k, atX, y, (lastMakes_sublist key intent.makes).subset madeY, atY⟩
    rw [oldX.2.2] at replaced
    cases replaced
  · exact valid x oldX.1 y oldY.1 k atX atY

inductive Failure where
  | authority (reason : ReadAuthority.Failure)
  | duplicateTake
  | duplicateMake
  | ambiguousKey
  | invalidFiring
  deriving DecidableEq

def SingleOccupant (key : Occ → Option Key) (live : Finset Occ) (intent : Written Occ Atom) : Prop :=
  ∀ old ∈ live, ∀ other ∈ live,
    occupiedBy key intent.makes old = true → key old = key other → old = other

instance (key : Occ → Option Key) (live : Finset Occ) (intent : Written Occ Atom) :
    Decidable (SingleOccupant key live intent) := by
  unfold SingleOccupant
  infer_instance

structure Checked (label : Occ → Atom) (key : Occ → Option Key)
    (source : Occ → Source) (captured active : Source → Option Stamp)
    (live : Finset Occ) (observed : List Source) (intent : Written Occ Atom) : Type where
  current : ∀ s ∈ observed ++ (intent.takes ++ intent.reads ++ intent.makes).map source,
    ∃ stamp, captured s = some stamp ∧ active s = some stamp
  linear : intent.takes.Nodup
  freshLabels : intent.makes.Nodup
  unambiguous : SingleOccupant key live intent
  enabled : Enabled label live (resolve key live intent)

theorem Checked.receipt_ok [DecidableEq Source] [DecidableEq Stamp]
    {label : Occ → Atom} {key : Occ → Option Key} {source : Occ → Source}
    {captured active : Source → Option Stamp} {live : Finset Occ}
    {observed : List Source} {intent : Written Occ Atom}
    (checked : Checked label key source captured active live observed intent) :
    ReadReceipts.Admission.verify
      ((observed ++ (intent.takes ++ intent.reads ++ intent.makes).map source).eraseDups.map fun s =>
        (⟨s, captured s, active s⟩ : ReadReceipts.Admission.Read Source Stamp)) = .ok () := by
  rw [ReadReceipts.Admission.verify_at_cuts, ReadAuthority.check_ok_iff]
  intro s used
  exact checked.current s (List.mem_eraseDups.mp used)

/-- `observed` includes the sources of the predicate queries and proof
receipts. Outputs also need current authority over their destinations. -/
def check [DecidableEq Stamp] (label : Occ → Atom) (key : Occ → Option Key)
    (source : Occ → Source) (captured active : Source → Option Stamp)
    (live : Finset Occ) (observed : List Source) (intent : Written Occ Atom) :
    Except Failure (Checked label key source captured active live observed intent) :=
  match verdict : ReadAuthority.check captured active
      (observed ++ (intent.takes ++ intent.reads ++ intent.makes).map source) with
  | .error reason => .error (.authority reason)
  | .ok () =>
    if linear : ¬ intent.takes.Nodup then .error .duplicateTake else
    if freshLabels : ¬ intent.makes.Nodup then .error .duplicateMake else
    if unambiguous : ¬ SingleOccupant key live intent then .error .ambiguousKey else
    if enabled : Enabled label live (resolve key live intent) then
      .ok ⟨(ReadAuthority.check_ok_iff captured active _).mp verdict,
        of_not_not linear, of_not_not freshLabels, of_not_not unambiguous, enabled⟩
    else .error .invalidFiring

section Controls

private def addr (n : Nat) : Option (Nat × Nat) :=
  match n with
  | 0 | 1 | 2 => some (0, 0)
  | 3 => some (1, 0)
  | _ => none

private def region (n : Nat) : Nat := ((addr n).getD (2, 0)).1
private def written : Written Nat Nat := ⟨[], [0], [1, 2, 4, 5], []⟩
private def captured (s : Nat) : Option Nat := some s
private def newer (region s : Nat) : Option Nat := some (if region = s then s + 1 else s)

example : (resolve addr {0, 3} written).taken = {0} := by decide
example : fire {0, 3} (resolve addr {0, 3} written) = {2, 3, 4, 5} := by decide

example : (check id addr region captured (newer 1) {0, 3} [] written).isOk = true := by decide

private def failure [DecidableEq Stamp] (key : Occ → Option Key) (label : Occ → Atom)
    (source : Occ → Source) (captured active : Source → Option Stamp)
    (live : Finset Occ) (observed : List Source) (intent : Written Occ Atom) : Option Failure :=
  match check label key source captured active live observed intent with
  | .error reason => some reason
  | .ok _ => none

example : failure addr id region captured (newer 0) {0, 3} [] written = some (.authority .stale) := by decide
example : failure addr id region captured captured {0, 3} [] {written with takes := [0, 0]} =
    some .duplicateTake := by decide
example : failure addr id region captured captured {0, 1, 3} [] written = some .ambiguousKey := by decide

end Controls

#print axioms resolve_unique
#print axioms last_written_survives
#print axioms Checked.receipt_ok

end Mettapedia.GSLT.Compilation.Hosting.EngineStep.KeyedCommandCuts
