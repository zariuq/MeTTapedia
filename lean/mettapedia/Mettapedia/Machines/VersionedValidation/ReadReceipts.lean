module

public import Mettapedia.Machines.VersionedValidation.ReadAuthority

/-!
# Receipts for versioned reads

Admission receipts record the source versions checked across a call.
Keyed receipts also record the queried key, its optional value, and the
prefix of prepared writes visible at the read.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Machines.VersionedValidation.ReadReceipts.Admission

variable {Source Stamp : Type}

structure Read (Source Stamp : Type) where
  source : Source
  captured : Option Stamp
  checked : Option Stamp
  deriving DecidableEq

def Read.licensed (read : Read Source Stamp) : Prop :=
  ∃ stamp, read.captured = some stamp ∧ read.checked = some stamp

def verify [DecidableEq Stamp] : List (Read Source Stamp) → Except ReadAuthority.Failure Unit
  | [] => .ok ()
  | first :: later =>
    match ReadAuthority.compare first.captured first.checked with
    | .ok _ => verify later
    | .error reason => .error reason

theorem verify_iff [DecidableEq Stamp] (reads : List (Read Source Stamp)) :
    verify reads = .ok () ↔ ∀ sample ∈ reads, sample.licensed := by
  induction reads with
  | nil => simp [verify]
  | cons first later ih =>
    cases verdict : ReadAuthority.compare first.captured first.checked with
    | ok accepted =>
      cases accepted
      have permitted : first.licensed := ReadAuthority.compare_ok_iff.mp verdict
      simp [verify, verdict, ih, permitted]
    | error reason =>
      have refused : ¬ first.licensed := by
        intro same
        have accepted := ReadAuthority.compare_ok_iff.mpr same
        simp [verdict] at accepted
      simp [verify, verdict, refused]

/-- Checking the two stamps carried by each observation has exactly the
same outcome as checking the cited sources against those two cuts. -/
theorem verify_at_cuts [DecidableEq Stamp] (entry live : Source → Option Stamp) (order : List Source) :
    verify (order.map fun source => (⟨source, entry source, live source⟩ : Read Source Stamp)) =
      ReadAuthority.check entry live order := by
  induction order with
  | nil => rfl
  | cons first later ih =>
    simp only [List.map_cons, verify, ReadAuthority.check]
    cases ReadAuthority.compare (entry first) (live first)
    · rfl
    · exact ih

/-- A licensed receipt supplies the recorded version for each source at
the entry and publication cuts. A semantic read at either cut therefore
has the same answer when a provider's version identifies its data. -/
theorem read_eq_at_publication [DecidableEq Stamp] {Value : Type}
    {entryStamp liveStamp : Source → Option Stamp} {entry live : Source → Value}
    {order : List Source}
    (same : ∀ source stamp, entryStamp source = some stamp → liveStamp source = some stamp →
      entry source = live source)
    (checked : verify (order.map fun source => (⟨source, entryStamp source, liveStamp source⟩ : Read Source Stamp)) = .ok ()) :
    ∀ source ∈ order, entry source = live source := by
  rw [verify_at_cuts] at checked
  intro source used
  obtain ⟨stamp, before, after⟩ := (ReadAuthority.check_ok_iff entryStamp liveStamp order).mp checked source used
  exact same source stamp before after

/-- When a provider publishes stable, non-reused versions, evidence for
the entry and publication cuts replays the whole adaptive read at entry. -/
theorem licensed_run [DecidableEq Source] [DecidableEq Stamp] {Value Reply : Type}
    {readAt : Nat → Source → Value} {program : ReadAuthority.Query Source Value Reply}
    {events : List (Nat × Source)} {reply : Reply}
    (run : ReadAuthority.Sampled readAt program events reply)
    (stampAt : Nat → Source → Option Stamp) (entry : Nat) (confirmed : Source → Nat)
    (identifies : ∀ a b source token, stampAt a source = some token → stampAt b source = some token →
      readAt a source = readAt b source)
    (nonReuse : ∀ source a b c token, a ≤ b → b ≤ c →
      stampAt a source = some token → stampAt c source = some token → stampAt b source = some token)
    (between : ∀ time source, (time, source) ∈ events → entry ≤ time ∧ time ≤ confirmed source)
    (checked : verify ((events.map Prod.snd).eraseDups.map fun source =>
      (⟨source, stampAt entry source, stampAt (confirmed source) source⟩ : Read Source Stamp)) = .ok ()) :
    program.observe (readAt entry) = (reply, events.map Prod.snd) := by
  rw [verify_at_cuts] at checked
  have repeated : ReadAuthority.check (stampAt entry) (fun source => stampAt (confirmed source) source)
      (events.map Prod.snd) = .ok () := by
    rw [ReadAuthority.check_ok_iff] at checked ⊢
    exact fun source used => checked source (List.mem_eraseDups.mpr used)
  exact run.delivered_from_cut stampAt (fun _ => entry) confirmed entry identifies nonReuse
    (fun time source included => ⟨Nat.le_refl entry, between time source included⟩) repeated

#print axioms verify_at_cuts
#print axioms read_eq_at_publication
#print axioms licensed_run

end Mettapedia.Machines.VersionedValidation.ReadReceipts.Admission

namespace Mettapedia.Machines.VersionedValidation.ReadReceipts.Keyed

variable {Source Key Value : Type}

inductive ReadKind where
  | get
  | absent
  | take
  deriving DecidableEq

structure Address (Source Key : Type) where
  source : Source
  key : Key
  writeCount : Nat
  kind : ReadKind
  deriving DecidableEq

structure Read (Source Key Value : Type) where
  source : Source
  key : Key
  value : Option Value
  writeCount : Nat := 0
  kind : ReadKind := .get

def Read.address (read : Read Source Key Value) : Address Source Key :=
  ⟨read.source, read.key, read.writeCount, read.kind⟩

inductive Trail (Source Key Value : Type) where
  | empty
  | observed (read : Read Source Key Value)
  | append (before after : Trail Source Key Value)

def Trail.reads : Trail Source Key Value → List (Read Source Key Value)
  | .empty => []
  | .observed read => [read]
  | .append before after => before.reads ++ after.reads

abbrev View (Source Key Value : Type) := Source → Key → Option Value

def View.atAddress (view : Nat → View Source Key Value) (address : Address Source Key) : Option Value :=
  view address.writeCount address.source address.key

def Trail.check [DecidableEq Value] (view : Nat → View Source Key Value) : Trail Source Key Value → Bool
  | .empty => true
  | .observed read => decide (view read.writeCount read.source read.key = read.value)
  | .append before after => before.check view && after.check view

theorem Trail.check_iff [DecidableEq Value] (view : Nat → View Source Key Value)
    (trail : Trail Source Key Value) :
    trail.check view = true ↔ ∀ read ∈ trail.reads, view read.writeCount read.source read.key = read.value := by
  induction trail with
  | empty => simp [Trail.check, Trail.reads]
  | observed read => simp [Trail.check, Trail.reads]
  | append before after first later =>
    simp only [Trail.check, Trail.reads, Bool.and_eq_true, first, later, List.mem_append]
    constructor
    · rintro ⟨prior, following⟩ read (here | there)
      · exact prior read here
      · exact following read there
    · intro checked
      exact ⟨fun read here => checked read (.inl here), fun read there => checked read (.inr there)⟩

abbrev Query (Source Key Value Reply : Type) := ReadAuthority.Query (Address Source Key) (Option Value) Reply

/-- Readback feeds each answer to the source query at its actual request.
A shared child is replayed relative to the continuation at its use site. -/
def Trail.feed [DecidableEq Source] [DecidableEq Key] {Reply : Type} :
    Trail Source Key Value → Query Source Key Value Reply → Option (Query Source Key Value Reply)
  | .empty, query => some query
  | .observed read, .read request next =>
    if read.address = request then some (next read.value) else none
  | .observed _, .done _ => none
  | .append before after, query => do
    after.feed (← before.feed query)

theorem Trail.feed_observe [DecidableEq Source] [DecidableEq Key] [DecidableEq Value] {Reply : Type}
    {trail : Trail Source Key Value} {query rest : Query Source Key Value Reply}
    {view : Nat → View Source Key Value} (checked : trail.check view = true)
    (fed : trail.feed query = some rest) :
    query.observe (View.atAddress view) =
      let suffix := rest.observe (View.atAddress view)
      (suffix.1, trail.reads.map Read.address ++ suffix.2) := by
  induction trail generalizing query rest with
  | empty =>
    simp only [Trail.feed, Option.some.injEq] at fed
    simp [fed, Trail.reads]
  | observed read =>
    cases query with
    | done answer => simp [Trail.feed] at fed
    | read request next =>
      by_cases same : read.address = request
      · subst request
        have accepted : next read.value = rest := by simpa [Trail.feed] using fed
        subst rest
        have value : View.atAddress view read.address = read.value := by
          simpa [Trail.check, View.atAddress, Read.address] using checked
        simp [Trail.reads, ReadAuthority.Query.observe, value]
      · simp [Trail.feed, same] at fed
  | append before after prior later =>
    simp only [Trail.check, Bool.and_eq_true] at checked
    simp only [Trail.feed] at fed
    obtain ⟨middle, entry, suffix⟩ := Option.bind_eq_some_iff.mp fed
    rw [prior checked.1 entry, later checked.2 suffix]
    simp [Trail.reads, List.append_assoc]

structure Write (Source Key Value : Type) where
  source : Source
  key : Key
  value : Option Value

def Write.apply [DecidableEq Source] [DecidableEq Key] (view : View Source Key Value)
    (write : Write Source Key Value) : View Source Key Value :=
  fun source key => if source = write.source ∧ key = write.key then write.value else view source key

def Write.advance [DecidableEq Source] [DecidableEq Key] (view : View Source Key Value) :
    Option (Write Source Key Value) → View Source Key Value
  | none => view
  | some write => write.apply view

/-- A write of another store kind advances the same prefix without
changing a keyed map. Projected conclusions do not advance it. -/
def prepared [DecidableEq Source] [DecidableEq Key] (view : View Source Key Value)
    (writes : List (Option (Write Source Key Value))) (count : Nat) : View Source Key Value :=
  (writes.take count).foldl Write.advance view

def Trail.checkPrepared [DecidableEq Source] [DecidableEq Key] [DecidableEq Value]
    (view : View Source Key Value) (writes : List (Option (Write Source Key Value)))
    (trail : Trail Source Key Value) : Bool :=
  trail.reads.all (fun read => decide (read.writeCount ≤ writes.length)) && trail.check (prepared view writes)

theorem Trail.reusable_at_entry [DecidableEq Source] [DecidableEq Key] [DecidableEq Value]
    {trail : Trail Source Key Value} {view : View Source Key Value}
    (checked : trail.checkPrepared view [] = true) :
    ∀ read ∈ trail.reads, read.writeCount = 0 := by
  simp only [Trail.checkPrepared, List.length_nil, Bool.and_eq_true] at checked
  intro read used
  exact Nat.eq_zero_of_le_zero (of_decide_eq_true (List.all_eq_true.mp checked.1 read used))

theorem prepared_agrees [DecidableEq Source] [DecidableEq Key]
    {before after : View Source Key Value} {source : Source} {key : Key} (same : before source key = after source key)
    (writes : List (Option (Write Source Key Value))) (count : Nat) :
    prepared before writes count source key = prepared after writes count source key := by
  unfold prepared
  generalize writes.take count = pending
  induction pending generalizing before after with
  | nil => exact same
  | cons first later ih =>
    change later.foldl Write.advance (Write.advance before first) source key =
      later.foldl Write.advance (Write.advance after first) source key
    apply ih
    cases first <;> simp only [Write.advance, Write.apply, same]

/-- Observations keep the same results, including absence, at every
permitted prefix of the same prepared firing. The stamp provider's law is
used only on sources appearing in the retained observations. -/
theorem check_at_licensed_cut [DecidableEq Source] [DecidableEq Key] [DecidableEq Value]
    {Stamp : Type} [DecidableEq Stamp] {before after : View Source Key Value}
    {captured live : Source → Option Stamp}
    (identifies : ∀ source stamp, captured source = some stamp → live source = some stamp →
      before source = after source)
    {sources : List Source} {trail : Trail Source Key Value}
    (covered : ∀ read ∈ trail.reads, read.source ∈ sources)
    (licensed : Admission.verify
      (sources.map fun source => (⟨source, captured source, live source⟩ : Admission.Read Source Stamp)) = .ok ())
    (writes : List (Option (Write Source Key Value))) (checked : trail.checkPrepared before writes = true) :
    trail.checkPrepared after writes = true := by
  have current := Admission.read_eq_at_publication identifies licensed
  simp only [Trail.checkPrepared, Bool.and_eq_true, Trail.check_iff] at checked ⊢
  refine ⟨checked.1, ?_⟩
  intro read present
  have same := congrFun (current read.source (covered read present)) read.key
  exact (prepared_agrees same writes read.writeCount).symm.trans (checked.2 read present)

/-- A finished retained result has the source query's answer and ordered
observations when the exact keyed replay runs on the receiving cut. -/
theorem Trail.finished_on_view [DecidableEq Source] [DecidableEq Key] [DecidableEq Value] {Reply : Type}
    {trail : Trail Source Key Value} {query : Query Source Key Value Reply} {answer : Reply}
    {view : Nat → View Source Key Value} (checked : trail.check view = true)
    (fed : trail.feed query = some (.done answer)) :
    query.observe (View.atAddress view) = (answer, trail.reads.map Read.address) := by
  simpa [ReadAuthority.Query.observe] using feed_observe checked fed

section Controls

private def before (_ : Unit) (key : Bool) : Option Nat := if key then some 9 else none
private def writes : List (Option (Write Unit Bool Nat)) := [none, some ⟨(), false, some 3⟩]
private def found : Trail Unit Bool Nat := .observed ⟨(), true, some 9, 0, .get⟩
private def missing : Trail Unit Bool Nat := .observed ⟨(), false, none, 0, .absent⟩
private def added : Trail Unit Bool Nat := .observed ⟨(), false, some 3, 2, .get⟩

example : (found.append (missing.append (added.append found))).checkPrepared before writes = true := by decide
example : missing.check (fun _ => prepared before writes 2) = false := by decide
example : added.check (fun _ => before) = false := by decide
example : (Trail.observed ⟨(), true, some 9, 3, .get⟩).checkPrepared before writes = false := by decide

private def asks : Query Unit Bool Nat Bool :=
  .read ⟨(), true, 0, .get⟩ fun choice =>
    .read ⟨(), choice != some 9, 0, .absent⟩ fun value => .done value.isNone

example : (found.append missing).feed asks = some (.done true) := by rfl
example : (missing.append found).feed asks = none := by rfl

end Controls

#print axioms Trail.check_iff
#print axioms Trail.reusable_at_entry
#print axioms Trail.finished_on_view
#print axioms prepared_agrees
#print axioms check_at_licensed_cut

end Mettapedia.Machines.VersionedValidation.ReadReceipts.Keyed
