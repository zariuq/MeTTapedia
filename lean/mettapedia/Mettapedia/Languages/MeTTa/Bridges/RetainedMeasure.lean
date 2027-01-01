module

public import Mettapedia.Languages.MeTTa.Bridges.FactoredMeasure
public import Mettapedia.Machines.ReadCertifiedQueryReuse

/-!
# Resuming a factored measurement in a changing environment

The source of the binary operand is an adaptive read of the current
definitions. At a cut we validate the reads, theory, query and right to
continue. A stopped stream never splices a new definition onto old answers.

The cost here counts invocations of the measured function. A client
observing that cost needs the original provider. The theorem concerns
pure operands over natural numbers and the sequence protocol.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.MeTTa.Bridges.RetainedMeasure

open Mettapedia.Algebra.NaturalPolynomialLinearity
open Mettapedia.Machines
open Cursor ReadOnlyQuery ReadCertifiedQueryReuse
open Cursor.LetMemoization Cursor.LetRowInvariant
open MeasuredRows FactoredMeasure

variable {Authority Query Key Value : Type}
variable [DecidableEq Authority] [DecidableEq Query] [DecidableEq Value]

abbrev Record (Authority Query Key Value : Type) :=
  Entry Authority Query Key Value (Context Map₂)

inductive Observer where
  | results
  | work

structure Visit (Authority Query Key Value : Type) where
  grant : Option Authority
  query : Query
  store : Key → Value
  observer : Observer
  fuel : Nat

def permits (record : Record Authority Query Key Value)
    (v : Visit Authority Query Key Value) : Bool :=
  match v.grant, v.observer with
  | some a, .results => admissible a v.query v.store record
  | _, _ => false

theorem permits_iff (record : Record Authority Query Key Value)
    (v : Visit Authority Query Key Value) :
    permits record v = true ↔ v.grant = some record.authority ∧
      v.observer = .results ∧ record.key = v.query ∧ Agrees v.store record.value.reads := by
  rcases v with ⟨grant, query, store, observer, fuel⟩
  cases grant <;> cases observer <;> simp [permits, admissible_iff]
  exact fun _ _ => eq_comm

variable (resolve : Authority → Query → Program Key Value (Context Map₂))
  {record : Record Authority Query Key Value}

/-- No comparison of functions is required. Later lookups may depend on
earlier results. Matching the recorded reads reconstructs the live operand. -/
theorem current (history : Recorded resolve record) (v : Visit Authority Query Key Value)
    (ok : permits record v = true) :
    (run v.store (resolve record.authority v.query)).answer = record.value.answer := by
  obtain ⟨_, _, hq, reads⟩ := (permits_iff record v).mp ok
  obtain ⟨⟨owner, before⟩, ha, hr⟩ := history
  change record.authority = owner at ha
  change record.value = run before (resolve owner record.key) at hr
  rw [hr] at reads
  rw [ha, ← hq, hr, run_eq_of_agrees _ _ _ reads]

variable {R S : Type} {Return : Unit → Unit → Type}
  (build : Unit → S) (client : Client (P := Sequence.protocol (R × S)) (Return := Return))

/-- The gate runs before each resumption, even after an empty prefix.
Denial releases no further result and supplies no replacement cursor. -/
def visits (record : Record Authority Query Key Value) :
    List (Visit Authority Query Key Value) →
      Nat × Outcome (memoized build) client () → Option (Nat × Outcome (memoized build) client ())
  | [], cut => some cut
  | v :: later, cut =>
      if permits record v then
        visits record later (resume (memoized build) client (memoizedCalls build) v.fuel cut)
      else none

/-- A later restoration cannot undo a failed visit. All successful cuts
together use exactly the budget of a single run, including its charge. -/
theorem visits_as_one (record : Record Authority Query Key Value)
    (vs : List (Visit Authority Query Key Value))
    (p : Packet (memoized build) client ()) (spent : Nat) :
    visits build client record vs
        (advance (memoized build) client (memoizedCalls build) spent p) =
      if vs.all (permits record) then
        some (advance (memoized build) client (memoizedCalls build)
          (spent + (vs.map Visit.fuel).sum) p)
      else none := by
  induction vs generalizing spent with
  | nil => simp [visits]
  | cons v later ih =>
      cases h : permits record v <;>
        simp [visits, h, ← advance_add, ih, Nat.add_assoc]

/-- Every accepting history of visits refines the *current* per-row
semantics at any one of those visits, including the last one. The receiver
proved the factorization only for the historical operand. -/
theorem resumed {α : Type} {q : Producer} (ok : q.check = true)
    (history : Recorded resolve record)
    (factor : Context (Nat → Nat))
    (law : ∀ l r, receiver record.value.answer l r = receiver factor (plus l r))
    (xs : List α) (compute : Nat → S)
    (C : Client (P := Sequence.protocol ({p // p ∈ q.rows xs} × S)) (Return := Return))
    (vs : List (Visit Authority Query Key Value))
    (v : Visit Authority Query Key Value) (member : v ∈ vs)
    (spent : Nat)
    (p : Packet (memoized (fun _ => compute (scalar factor xs.length))) C ())
    (result : Nat × Outcome (memoized (fun _ => compute (scalar factor xs.length))) C ())
    (done : visits (fun _ => compute (scalar factor xs.length)) C record vs
        (advance _ C (memoizedCalls _) spent p) = some result) :
    let body := (run v.store (resolve record.authority v.query)).answer
    let eval := fun row : {p // p ∈ q.rows xs} =>
      compute (scalar body row.val.1.length row.val.2.length)
    ∃ h : Hom (memoized (fun _ => compute (scalar factor xs.length))) (perRow eval),
      (∀ s, h.map (base := ()) (index := ()) s = s.1) ∧
      h.outcome C result.2 =
        (advance (perRow eval) C (evaluations eval)
          (spent + (vs.map Visit.fuel).sum) (h.packet C p)).2 ∧
      result.1 = (if p.2.2.2.saved.isSome then 0 else
        min 1 (advance (perRow eval) C (evaluations eval)
          (spent + (vs.map Visit.fuel).sum) (h.packet C p)).1) ∧
      result.1 ≤ 1 := by
  rw [visits_as_one] at done
  split at done
  · rename_i all
    have accepted := List.all_eq_true.mp all v member
    have now := current resolve history v accepted
    have same := Option.some.inj done
    rw [← same, now]
    let h := admit record.value.answer factor ok law xs compute
    refine ⟨h, fun _ => rfl, Hom.advance C h _ _ _ _, ?_, builder_calls_le_one _ C _ _⟩
    apply LetRowInvariant.charges
  · contradiction

/-! ### A compact test for an unchanged read history

The sum of local revisions is compared along a single forward history.
Reusing a proof can tolerate restoration of the old values. Authorizing
a pending publication can demand the stronger test that no relevant
write took place. Counters here are natural numbers without wraparound. -/
open Mettapedia.Logic.ArrayInvariants.UpdateTrace

namespace Revisions

omit [DecidableEq Value]
variable [DecidableEq Key] (writes : Nat → Option (Write Key Value))

def clock (k : Key) : Nat → Nat
  | 0 => 0
  | t + 1 => clock k t + if (writes t).map Write.position = some k then 1 else 0

def stamp (reads : Reads Key Value) (t : Nat) : Nat :=
  (reads.map fun r => clock writes r.1 t).sum

theorem clock_mono (k : Key) : Monotone (clock writes k) := by
  apply monotone_nat_of_le_succ
  intro t
  rw [clock]
  exact Nat.le_add_right _ _

theorem stamp_mono (reads : Reads Key Value) : Monotone (stamp writes reads) := by
  intro a b hab
  induction reads with
  | nil => exact le_rfl
  | cons r rs ih =>
    simp only [stamp, List.map_cons, List.sum_cons] at ih ⊢
    exact Nat.add_le_add (clock_mono writes r.1 hab) ih

theorem stamp_unchanged_iff (reads : Reads Key Value) {a b : Nat} (ab : a ≤ b) :
    stamp writes reads a = stamp writes reads b ↔
      ∀ r ∈ reads, ∀ i, a ≤ i → i < b → ¬Updates writes i r.1 := by
  induction reads with
  | nil => simp [stamp]
  | cons r rs ih =>
    have key : clock writes r.1 a = clock writes r.1 b ↔
        ∀ i, a ≤ i → i < b → ¬Updates writes i r.1 := by
      constructor
      · intro same i left right change
        obtain ⟨v, hv⟩ := change
        have lo := clock_mono writes r.1 left
        have hi := clock_mono writes r.1 (show i + 1 ≤ b from right)
        rw [clock, hv] at hi
        simp only [Option.map_some, ↓reduceIte] at hi
        omega
      · intro stable
        clear ih
        induction b, ab using Nat.le_induction with
        | base => rfl
        | succ b hb step =>
          have miss : (writes b).map Write.position ≠ some r.1 := by
            intro eq
            cases hw : writes b with
            | none => simp [hw] at eq
            | some w =>
              have pos : w.position = r.1 := by simpa [hw] using eq
              exact stable b hb (by omega) ⟨w.value, by rw [hw, ← pos]⟩
          rw [clock, ite_eq_right miss, Nat.add_zero]
          exact step (fun i l u => stable i l (by omega))
    have heads := clock_mono writes r.1 ab
    have tails := stamp_mono writes rs ab
    change clock writes r.1 a + stamp writes rs a =
      clock writes r.1 b + stamp writes rs b ↔ _
    rw [List.forall_mem_cons, ← key, ← ih]
    omega

/-- Stable local counters recover the entire adaptive read path, including
unsuccessful lookups, as well as the resolved expression. -/
theorem replay {Answer : Type} (initial : Key → Value) (program : Program Key Value Answer)
    {a b : Nat} (ab : a ≤ b)
    (same : let reads := (run (trace initial writes a) program).reads
            stamp writes reads a = stamp writes reads b) :
    run (trace initial writes b) program = run (trace initial writes a) program := by
  apply run_eq_of_agrees
  exact trace_preserves_reads initial writes a b _ (run_agrees _ _) ab
    ((stamp_unchanged_iff writes _ ab).mp same)

end Revisions

/-- A forward revision check discharges the read obligation of the
resumption theorem. The caller still supplies the same authority and
query, and requests the result observation. -/
theorem permits_of_stamp [DecidableEq Key] (initial : Key → Value)
    (writes : Nat → Option (Write Key Value))
    (authority : Authority) (query : Query) (fuel : Nat)
    {a b : Nat} (ab : a ≤ b)
    (same : let old := populate resolve authority query (trace initial writes a)
            Revisions.stamp writes old.value.reads a = Revisions.stamp writes old.value.reads b) :
    permits (populate resolve authority query (trace initial writes a))
      ⟨some authority, query, trace initial writes b, .results, fuel⟩ = true := by
  refine (permits_iff _ _).mpr ⟨rfl, rfl, rfl, ?_⟩
  have sameRun := Revisions.replay writes initial (resolve authority query) ab same
  have valid := run_agrees (trace initial writes b) (resolve authority query)
  rw [sameRun] at valid
  exact valid

/- A resolving lookup may depend on the result of a previous lookup.
An unrelated key, a changed dependency and a redirected lookup exercise
three different resumption decisions. -/
namespace Controls

def lookupOperand (_ : Nat) (key : Nat) : Program Nat Nat (Context Map₂) :=
  .read key fun second =>
    .read second fun n => .pure (if n = 2 then expanded else changed)

def before (k : Nat) : Nat := if k = 0 then 4 else 2
def saved := populate lookupOperand 7 0 before
def visit (store : Nat → Nat) : Visit Nat Nat Nat Nat :=
  ⟨some 7, 0, store, .results, 1⟩

theorem unrelated :
    permits saved (visit (Function.update before 5 3)) = true := by decide

theorem changed_coefficient :
    let after := Function.update before 4 3
    permits saved (visit after) = false ∧
    scalar saved.value.answer 1 2 = 9 ∧
    scalar (run after (lookupOperand 7 0)).answer 1 2 = 11 := by decide

/-- An equal value at a different address does not renew the evidence.
The old record would not notice a later change there. -/
theorem redirected :
    let after := Function.update before 0 5
    permits saved (visit after) = false ∧
    scalar (run after (lookupOperand 7 0)).answer 1 2 = 9 ∧
    scalar (run (Function.update after 5 3) (lookupOperand 7 0)).answer 1 2 = 11 := by decide

theorem same_reads_insufficient :
    permits saved { visit before with grant := none } = false ∧
    permits saved { visit before with grant := some 8 } = false ∧
    permits saved { visit before with query := 1 } = false ∧
    permits saved { visit before with observer := .work } = false := by decide

/-- A proof may be checked again after restoration. The original issue
cannot be reconstructed from current values alone. -/
theorem restored :
    let edits : Nat → Option (Write Nat Nat) :=
      fun i => if i = 0 then some ⟨4, 3⟩ else some ⟨4, 2⟩
    let restored := trace before edits 2
    permits saved (visit restored) = true ∧
      Revisions.stamp edits saved.value.reads 0 ≠ Revisions.stamp edits saved.value.reads 2 := by
  decide

end Controls

end Mettapedia.Languages.MeTTa.Bridges.RetainedMeasure
