module

public import Mettapedia.Machines.Cursor.ReadScopeComposition
public import Mettapedia.Machines.OperatorChoice.ObserverContracts
public import Mettapedia.GSLT.Memo.ConditionalInformation

/-!
# Entry views for sequential query trees

A union can open its second branch after its caller has changed the world.
Every such read must still obtain the conjunction's entry view. The finite
query interpreter below retains atomic row lists when they are opened and
opens later branches on demand. Its reference meaning is an independent
list-valued relational join, preserving duplicate occurrences.

The journal construction retains complete semantic read coordinates. A
native head index must prove that its coordinates cover the actual patterns,
including wildcard heads and nonstandard carriers. This is not a C memory,
allocation-failure, or synchronization theorem.

The last section asks what must be kept beside a live store that the consumer
writes. The live store alone serves the later reads exactly when no watched
key may be edited (`live_serves_iff`). Otherwise the journal has to tell apart
runs that reach one live store from different entries
(`journal_reads_entry_iff`). If the reader may refuse, it has to tell them only
from the runs that are answered (`journal_reads_recorded_iff`). Net changes of
the watched keys do this if they are counted from the entry on
(`netChange_from_iff`). A write updates them from the live store and themselves
(`netChange_serves`), and one journal serves readers with different entries
(`netChange_since`). With finitely many keys and rows, the codes needed are as
many as the ways to choose rows for the watched keys that may be edited
(`kept_codes_iff`).

The watched keys are a parameter. With stored atoms as keys, they cover a read
by a selector exactly when every atom that the selector matches is watched,
atoms with variables among them (`selector_coverage_iff`). That an index by
heads achieves this is a separate obligation.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Machines.Cursor.EntryQueryTree

open Mettapedia.Languages.MeTTa.PeTTa.LibTransform (Trace Search)

variable {Key Pattern Row Env World : Type}

inductive Query (Key Pattern : Type) where
  | atom (key : Key) (pattern : Pattern)
  | seq (first second : Query Key Pattern)
  | union (first second : Query Key Pattern)
  deriving DecidableEq, Repr

def dependencies : Query Key Pattern → List Key
  | .atom key _ => [key]
  | .seq first second | .union first second =>
      dependencies first ++ dependencies second

/-- The leftmost atomic read opens before the first answer can return. Every
other atomic read may open later, including a first union's second branch. -/
def laterDependencies : Query Key Pattern → List Key
  | .atom _ _ => []
  | .seq first second | .union first second =>
      laterDependencies first ++ dependencies second

/-- An atomic matcher may itself have several answers. Rows and resulting
bindings remain occurrences, rather than sets of equal payloads. -/
def evaluate (matchRow : Pattern → Row → Env → List Env) (entry : Key → List Row) :
    Query Key Pattern → Env → List Env
  | .atom key pattern, env => (entry key).flatMap fun row => matchRow pattern row env
  | .seq first second, env =>
      (evaluate matchRow entry first env).flatMap (evaluate matchRow entry second)
  | .union first second, env =>
      evaluate matchRow entry first env ++ evaluate matchRow entry second env

/-- A later union branch and each later join leg read from the world supplied
by the caller of their continuation. Only an already opened atomic reader
has closed over its row list. -/
def stream (matchRow : Pattern → Row → Env → List Env)
    (readRows : World → Key → List Row) : Query Key Pattern → Env → Search World Env
  | .atom key pattern, env => fun world =>
      Search.superpose ((readRows world key).flatMap fun row => matchRow pattern row env) world
  | .seq first second, env =>
      (stream matchRow readRows first env).bind (stream matchRow readRows second)
  | .union first second, env => fun world =>
      (stream matchRow readRows first env world).append (stream matchRow readRows second env)

theorem append_superpose (first second : List Env) :
    (fun world : World => (Search.superpose first world).append (Search.superpose second)) =
      Search.superpose (first ++ second) := by
  induction first with
  | nil => rfl
  | cons value later ih =>
      funext world
      simp only [Search.superpose, Trace.append, List.cons_append]
      exact congrArg (Trace.answer value world) ih

theorem bind_superpose (values : List Env) (next : Env → List Env) :
    (Search.superpose values : Search World Env).bind (fun value => Search.superpose (next value)) =
      Search.superpose (values.flatMap next) := by
  induction values with
  | nil => rfl
  | cons value later ih =>
      funext world
      change (Search.superpose (next value) world).append
        ((Search.superpose later).bind (fun value => Search.superpose (next value))) = _
      rw [ih]
      exact congrFun (append_superpose (next value) (later.flatMap next)) world

/-- Equality of complete resumable traces is stronger than equality of their
completed bags: the consumer may supply an arbitrary world after any answer. -/
theorem stream_entry (matchRow : Pattern → Row → Env → List Env)
    (entry : Key → List Row) (readRows : World → Key → List Row)
    (query : Query Key Pattern)
    (covered : ∀ world key, key ∈ dependencies query → readRows world key = entry key)
    (env : Env) :
    stream matchRow readRows query env = Search.superpose (evaluate matchRow entry query env) := by
  induction query generalizing env with
  | atom key pattern =>
      funext world
      simp [stream, evaluate, covered world key (by simp [dependencies])]
  | seq first second firstIH secondIH =>
      have firstCovered : ∀ world key, key ∈ dependencies first →
          readRows world key = entry key := by
        intro world key member
        exact covered world key (List.mem_append_left _ member)
      have secondCovered : ∀ world key, key ∈ dependencies second →
          readRows world key = entry key := by
        intro world key member
        exact covered world key (List.mem_append_right _ member)
      have next : stream matchRow readRows second =
          fun state => Search.superpose (evaluate matchRow entry second state) := by
        funext state
        exact secondIH secondCovered state
      simp only [stream, evaluate, firstIH firstCovered, next]
      exact bind_superpose _ _
  | union first second firstIH secondIH =>
      have firstCovered : ∀ world key, key ∈ dependencies first →
          readRows world key = entry key := by
        intro world key member
        exact covered world key (List.mem_append_left _ member)
      have secondCovered : ∀ world key, key ∈ dependencies second →
          readRows world key = entry key := by
        intro world key member
        exact covered world key (List.mem_append_right _ member)
      simp only [stream, evaluate, firstIH firstCovered, secondIH secondCovered]
      exact append_superpose _ _

/-- This is an extensional model of retained entry authority, not a demand
that a native implementation eagerly copy these lists. -/
def journal [DecidableEq Key] (watched : List Key) (entry live : Key → List Row)
    (key : Key) : List Row := if key ∈ watched then entry key else live key

theorem journal_entry [DecidableEq Key] (matchRow : Pattern → Row → Env → List Env)
    (entry : Key → List Row) (live : World → Key → List Row)
    (query : Query Key Pattern) (watched : List Key)
    (coverage : ∀ key ∈ dependencies query, key ∈ watched) (env : Env) :
    stream matchRow (fun world => journal watched entry (live world)) query env =
      Search.superpose (evaluate matchRow entry query env) := by
  apply stream_entry
  intro world key member
  simp [journal, coverage key member]

/-- The first atomic reader may use the live store at opening, then retain
its own rows. Only reads that can open later require persistent entry authority. -/
theorem stream_entry_at_open (matchRow : Pattern → Row → Env → List Env)
    (entry : Key → List Row) (readRows : World → Key → List Row)
    (query : Query Key Pattern) (opened : World)
    (atOpen : ∀ key ∈ dependencies query, readRows opened key = entry key)
    (later : ∀ world key, key ∈ laterDependencies query → readRows world key = entry key)
    (env : Env) :
    stream matchRow readRows query env opened =
      Search.superpose (evaluate matchRow entry query env) opened := by
  induction query generalizing env with
  | atom key pattern => simp [stream, evaluate, atOpen key (by simp [dependencies])]
  | seq first second firstIH _ =>
      have firstOpen : ∀ key ∈ dependencies first, readRows opened key = entry key := by
        intro key member
        exact atOpen key (List.mem_append_left _ member)
      have firstLater : ∀ world key, key ∈ laterDependencies first →
          readRows world key = entry key := by
        intro world key member
        exact later world key (List.mem_append_left _ member)
      have next : stream matchRow readRows second =
          fun state => Search.superpose (evaluate matchRow entry second state) := by
        funext state
        apply stream_entry
        intro world key member
        exact later world key (List.mem_append_right _ member)
      change (stream matchRow readRows first env opened).bind
        (stream matchRow readRows second) = _
      rw [firstIH firstOpen firstLater env, next]
      exact congrFun (bind_superpose _ _) opened
  | union first second firstIH _ =>
      have firstOpen : ∀ key ∈ dependencies first, readRows opened key = entry key := by
        intro key member
        exact atOpen key (List.mem_append_left _ member)
      have firstLater : ∀ world key, key ∈ laterDependencies first →
          readRows world key = entry key := by
        intro world key member
        exact later world key (List.mem_append_left _ member)
      have next : stream matchRow readRows second env =
          Search.superpose (evaluate matchRow entry second env) := by
        apply stream_entry
        intro world key member
        exact later world key (List.mem_append_right _ member)
      change (stream matchRow readRows first env opened).append
        (stream matchRow readRows second env) = _
      rw [firstIH firstOpen firstLater env, next]
      exact congrFun (append_superpose _ _) opened

theorem journal_at_open [DecidableEq Key] (matchRow : Pattern → Row → Env → List Env)
    (live : World → Key → List Row) (query : Query Key Pattern) (watched : List Key)
    (coverage : ∀ key ∈ laterDependencies query, key ∈ watched) (env : Env) (opened : World) :
    stream matchRow (fun world => journal watched (live opened) (live world)) query env opened =
      Search.superpose (evaluate matchRow (live opened) query env) opened := by
  apply stream_entry_at_open
  · intro key _
    simp [journal]
  · intro world key member
    simp [journal, coverage key member]

/-- A native implementation can combine pinned atomic readers and journals;
the theorem requires their union to cover every possible later read. -/
theorem pinned_or_journaled_entry (matchRow : Pattern → Row → Env → List Env)
    (entry : Key → List Row) (pinned journaled : Key → Prop)
    (readRows : World → Key → List Row) (query : Query Key Pattern)
    (coverage : ∀ key ∈ dependencies query, pinned key ∨ journaled key)
    (pinLaw : ∀ key, pinned key → ∀ world, readRows world key = entry key)
    (journalLaw : ∀ key, journaled key → ∀ world, readRows world key = entry key)
    (env : Env) :
    stream matchRow readRows query env = Search.superpose (evaluate matchRow entry query env) := by
  apply stream_entry
  intro world key member
  rcases coverage key member with retained | watched
  · exact pinLaw key retained world
  · exact journalLaw key watched world

theorem seq_associative (matchRow : Pattern → Row → Env → List Env)
    (entry : Key → List Row) (first second third : Query Key Pattern) (env : Env) :
    evaluate matchRow entry (.seq (.seq first second) third) env =
      evaluate matchRow entry (.seq first (.seq second third)) env := by
  simp [evaluate, List.flatMap_assoc]

theorem union_dependencies (first second : Query Key Pattern) (key : Key) :
    key ∈ dependencies (.union first second) ↔
      key ∈ dependencies first ∨ key ∈ dependencies second := by
  simp [dependencies]

/-! ## The entry beside a live store that is written

A query under way has a store at its entry and a live store. Its consumer
writes the live store, and its later reads ask for rows of the entry at the
watched keys. -/

section Written

open Mettapedia.Machines.OperatorChoice.ObserverContracts (exists_service_iff)
open Mettapedia.GSLT.Memo.ConditionalInformation (supplements Compatible alphabet readable_iff)

variable {Rows : Type}

/-- **The condition on a journal.** `Run` is any record of queries under way,
with the store at the entry, the live store, and what the journal holds. A
reader who has the live store and the journal can return the entry's rows at
every watched key exactly when runs with one live store and one journal had
the same rows there at their entries. -/
theorem journal_reads_entry_iff {Run Journal : Type*} (entry live : Run → Key → Rows)
    (journal : Run → Journal) (watched : Set Key) :
    (∃ read : (Key → Rows) → Journal → Option (watched → Rows),
        ∀ run, read (live run) (journal run) = some fun key : watched => entry run key) ↔
      ∀ first second, live first = live second → journal first = journal second →
        ∀ key ∈ watched, entry first key = entry second key := by
  refine (readable_iff live (fun run (key : watched) => entry run key) journal).trans ?_
  exact forall₄_congr fun first second _ _ => funext_iff.trans Subtype.forall

/-- **A reader that may refuse**, but answers every run of `recorded` and never
returns other rows than those of the entry. There is one exactly when every run
that looks like a recorded one, by its live store and its journal, had the same
rows at the watched keys at its entry. So a write that the journal leaves out
has to leave a mark in it, unless the entry had the same rows anyway. -/
theorem journal_reads_recorded_iff {Run Journal : Type*} (entry live : Run → Key → Rows)
    (journal : Run → Journal) (recorded : Set Run) (watched : Set Key) :
    (∃ read : (Key → Rows) → Journal → Option (watched → Rows),
        (∀ run ∈ recorded, read (live run) (journal run) =
          some fun key : watched => entry run key) ∧
        ∀ run rows, read (live run) (journal run) = some rows →
          rows = fun key : watched => entry run key) ↔
      ∀ first ∈ recorded, ∀ second, live first = live second → journal first = journal second →
        ∀ key ∈ watched, entry first key = entry second key := by
  constructor
  · rintro ⟨read, answers, sound⟩ first listed second store kept key asked
    exact congrFun (sound second _ (store ▸ kept ▸ answers first listed)) ⟨key, asked⟩
  · intro determined
    classical
    refine ⟨fun store kept =>
      if alike : ∃ run ∈ recorded, live run = store ∧ journal run = kept then
        some fun key => entry alike.choose key else none, fun run listed => ?_,
      fun run rows answer => ?_⟩
    · have alike : ∃ other ∈ recorded, live other = live run ∧ journal other = journal run :=
        ⟨run, listed, rfl, rfl⟩
      obtain ⟨listed', store, kept⟩ := alike.choose_spec
      exact (dite_eq_left alike).trans
        (congrArg some (funext fun key => determined _ listed' run store kept key key.property))
    · beta_reduce at answer
      split at answer
      · next alike =>
          obtain ⟨listed', store, kept⟩ := alike.choose_spec
          rw [← Option.some.inj answer]
          exact funext fun key => determined _ listed' run store kept key key.property
      · cases answer

/-- **Selector coverage**: which atoms have to be watched for a read by a
selector. `matching` gives the answers of the selector at one stored atom,
under the bindings of the read. The copies of the watched atoms determine its
answers over every bag of stored atoms exactly when every atom that it matches
is watched. A stored atom with variables counts like any other, and for a
selector that may match any atom all atoms have to be watched. -/
theorem selector_coverage_iff {Atom : Type*} [DecidableEq Atom] (matching : Atom → Multiset Env)
    (watched : Set Atom) :
    (∀ first second : Multiset Atom, (∀ atom ∈ watched, first.count atom = second.count atom) →
        first.bind matching = second.bind matching) ↔
      ∀ atom, matching atom ≠ 0 → atom ∈ watched := by
  classical
  constructor
  · intro determined atom met
    by_contra unwatched
    have same := determined {atom} 0 fun other asked => by
      have apart : other ≠ atom := fun equal => unwatched (equal ▸ asked)
      simp [apart]
    exact met (by simpa using same)
  · intro coverage first second same
    have only (stored : Multiset Atom) :
        stored.bind matching = (stored.filter (· ∈ watched)).bind matching := by
      rw [Multiset.bind_filter]
      refine Multiset.bind_congr fun atom _ => ?_
      split
      · rfl
      · next unwatched => exact not_not.mp fun met => unwatched (coverage atom met)
    have filtered : first.filter (· ∈ watched) = second.filter (· ∈ watched) := by
      ext atom
      simp only [Multiset.count_filter]
      split
      · next asked => exact same atom asked
      · rfl
    rw [only first, only second, filtered]

/-- The live store differs from the store at the entry only at keys that may
be edited. -/
def EditedOnly (edited : Set Key) (stores : (Key → Rows) × (Key → Rows)) : Prop :=
  ∀ key, key ∉ edited → stores.2 key = stores.1 key

variable [DecidableEq Key]

/-- What happens to a query under way: its consumer writes the rows of a key
that may be edited, or a later read asks for the rows that a watched key had
at the entry. -/
def serve (watched edited : Set Key) (stores : (Key → Rows) × (Key → Rows)) :
    (edited × Rows) ⊕ watched → Option Rows × ((Key → Rows) × (Key → Rows))
  | .inl (key, rows) => (none, stores.1, Function.update stores.2 key rows)
  | .inr key => (some (stores.1 key), stores)

theorem serve_editedOnly (watched edited : Set Key) (stores : (Key → Rows) × (Key → Rows))
    (only : EditedOnly edited stores) (request : (edited × Rows) ⊕ watched) :
    EditedOnly edited (serve watched edited stores request).2 := by
  rcases request with ⟨key, rows⟩ | key
  · intro other kept
    have apart : other ≠ key := fun same => kept (same ▸ key.property)
    exact (Function.update_of_ne apart _ _).trans (only other kept)
  · exact only

/-- With finitely many keys that may be edited, every such live store is
reached from the entry by writes. -/
theorem editedOnly_reached (watched : Set Key) (edited : Finset Key)
    (stores : (Key → Rows) × (Key → Rows)) (only : EditedOnly (edited : Set Key) stores) :
    Relation.ReflTransGen
      (fun before after => ∃ request, after = (serve watched (edited : Set Key) before request).2)
      (stores.1, stores.1) stores := by
  obtain ⟨entry, live⟩ := stores
  have partly : ∀ written ⊆ edited, Relation.ReflTransGen
      (fun before after => ∃ request, after = (serve watched (edited : Set Key) before request).2)
      (entry, entry) (entry, fun key => if key ∈ written then live key else entry key) := by
    intro written
    induction written using Finset.induction_on with
    | empty => intro _; simpa using Relation.ReflTransGen.refl
    | insert key written _ ih =>
        intro inside
        refine (ih fun other member => inside (Finset.mem_insert_of_mem member)).tail
          ⟨.inl (⟨key, inside (Finset.mem_insert_self key written)⟩, live key), ?_⟩
        refine Prod.ext rfl (funext fun other => ?_)
        by_cases same : other = key
        · subst same; simp [serve]
        · simp [serve, same]
  have whole : (fun key => if key ∈ edited then live key else entry key) = live := by
    funext key
    by_cases member : key ∈ edited
    · simp [member]
    · simpa [member] using (only key (by simpa using member)).symm
  simpa only [whole] using partly edited subset_rfl

/-- **The live store serves the reads of the entry exactly when no watched key
may be edited.** It can always be updated from itself; what fails after a
write at a watched key is the reply. -/
theorem live_serves_iff [Nontrivial Rows] (watched edited : Set Key) :
    (∃ target : (Key → Rows) → (edited × Rows) ⊕ watched → Option Rows × (Key → Rows),
        ∀ stores, EditedOnly edited stores → ∀ request, target stores.2 request =
          ((serve watched edited stores request).1, (serve watched edited stores request).2.2)) ↔
      Disjoint watched edited := by
  obtain ⟨rows, other, different⟩ := exists_pair_ne Rows
  refine (exists_service_iff (serve watched edited) Prod.snd (EditedOnly edited)
    ⟨(fun _ => rows, fun _ => rows), fun _ _ => rfl⟩).trans ?_
  constructor
  · intro congruent
    rw [Set.disjoint_left]
    intro key asked allowed
    have replies := (congruent (fun _ => rows, fun _ => rows)
      (Function.update (fun _ => rows) key other, fun _ => rows) (fun _ _ => rfl)
      (fun elsewhere kept => by
        have apart : elsewhere ≠ key := fun same => kept (same ▸ allowed)
        exact (Function.update_of_ne apart _ _).symm)
      rfl (.inr ⟨key, asked⟩)).1
    exact different (by simpa [serve] using replies)
  · rintro apart ⟨entry, live⟩ ⟨entry', live'⟩ only only' same request
    obtain rfl : live = live' := same
    rcases request with ⟨key, rows⟩ | key
    · exact ⟨rfl, rfl⟩
    · have kept : key.val ∉ edited := Set.disjoint_left.mp apart key.property
      exact ⟨congrArg some ((only key kept).symm.trans (only' key kept)), rfl⟩

section NetChange

variable [AddCommGroup Rows]

/-- The net change of the watched keys: their rows now less their rows at the
entry. The rows are counted with signs, such as the copies of an atom. -/
def netChange (watched : Set Key) (stores : (Key → Rows) × (Key → Rows)) (key : watched) :
    Rows := stores.2 key - stores.1 key

omit [DecidableEq Key] in
/-- Beside one live store, equal net changes are equal rows at the entry: the
net change is what a journal has to determine. -/
theorem netChange_eq_iff (watched : Set Key) {first second : (Key → Rows) × (Key → Rows)}
    (live : first.2 = second.2) : netChange watched first = netChange watched second ↔
      ∀ key ∈ watched, first.1 key = second.1 key := by
  simp [netChange, funext_iff, live]

omit [DecidableEq Key] in
/-- One journal serves readers that began at different times. With the changes
counted from an earlier store, the net changes of a reader are the count now
less the count at its entry. -/
theorem netChange_since (watched : Set Key) (start entry live : Key → Rows) :
    netChange watched (start, live) - netChange watched (start, entry) =
      netChange watched (entry, live) :=
  funext fun key => sub_sub_sub_cancel_right (live key) (entry key) (start key)

omit [DecidableEq Key] in
/-- **When a journal has to begin.** Beside the live store, net changes counted
from `start` determine the watched rows at `start`. So they serve the reads of
the entry exactly when these rows and the live store determine the watched rows
at the entry, as they do when no watched key is written before the journal
begins. -/
theorem netChange_from_iff {Run : Type*} (entry start live : Run → Key → Rows)
    (watched : Set Key) :
    (∃ read : (Key → Rows) → (watched → Rows) → Option (watched → Rows), ∀ run,
        read (live run) (netChange watched (start run, live run)) =
          some fun key : watched => entry run key) ↔
      ∀ first second, live first = live second →
        (∀ key ∈ watched, start first key = start second key) →
        ∀ key ∈ watched, entry first key = entry second key :=
  (journal_reads_entry_iff entry live (fun run => netChange watched (start run, live run))
    watched).trans
    (forall₃_congr fun _ _ same => imp_congr_left (netChange_eq_iff watched same))

/-- From the live store and the net changes: a write at a watched key adds the
new rows less the old ones, and a later read takes the net change off the live
rows. -/
def serveByNetChange (watched edited : Set Key) (kept : (Key → Rows) × (watched → Rows)) :
    (edited × Rows) ⊕ watched → Option Rows × ((Key → Rows) × (watched → Rows))
  | .inl (key, rows) => (none, Function.update kept.1 key rows,
      fun seen => if seen.val = key then kept.2 seen + (rows - kept.1 key) else kept.2 seen)
  | .inr key => (some (kept.1 key - kept.2 key), kept)

/-- **A journal of net changes serves every request**, whatever is written and
however often, from the live store and the journal alone. -/
theorem netChange_serves (watched edited : Set Key) (stores : (Key → Rows) × (Key → Rows))
    (request : (edited × Rows) ⊕ watched) :
    serveByNetChange watched edited (stores.2, netChange watched stores) request =
      ((serve watched edited stores request).1,
        (serve watched edited stores request).2.2,
        netChange watched (serve watched edited stores request).2) := by
  rcases request with ⟨key, rows⟩ | key
  · simp only [serveByNetChange, serve, Prod.mk.injEq, true_and]
    funext seen
    by_cases same : seen.val = key.val
    · simp only [netChange, same, ite_true, Function.update_self]
      abel
    · simp [netChange, same]
  · simp [serveByNetChange, serve, netChange]

end NetChange

section Count

variable [Fintype Key] [Fintype Rows] [DecidableEq Rows]

instance (edited : Finset Key) :
    DecidablePred (EditedOnly (Rows := Rows) (edited : Set Key)) := fun stores =>
  decidable_of_iff (∀ key, key ∉ edited → stores.2 key = stores.1 key) (by simp [EditedOnly])

/-- **How much has to be kept beside the live store**: one entry's rows for
each watched key that may be edited, and no less. The live store is free here
because it is there anyway; what is kept is counted. -/
theorem kept_codes_iff [Nonempty Rows] (watched edited : Finset Key) (Code : Type*)
    [Fintype Code] :
    supplements
        (fun run : {stores : (Key → Rows) × (Key → Rows) // EditedOnly (edited : Set Key) stores} =>
          run.val.2)
        (fun run (key : watched) => run.val.1 key) Code ↔
      Fintype.card Rows ^ (watched ∩ edited).card ≤ Fintype.card Code := by
  rw [alphabet]
  have each : ∀ live : Key → Rows, (Finset.univ.image fun run : Compatible
      (fun run : {stores : (Key → Rows) × (Key → Rows) // EditedOnly (edited : Set Key) stores} =>
        run.val.2) live => fun key : watched => run.val.val.1 key).card =
        Fintype.card Rows ^ (watched ∩ edited).card := by
    intro live
    let old (rows : ↥(watched ∩ edited) → Rows) (key : watched) : Rows :=
      if changed : key.val ∈ edited then
        rows ⟨key, Finset.mem_inter.mpr ⟨key.property, changed⟩⟩ else live key
    have injective : Function.Injective old := by
      intro first second same
      funext key
      have inside := Finset.mem_inter.mp key.property
      simpa [old, inside.2] using congrFun same ⟨key, inside.1⟩
    have image : (Finset.univ.image fun run : Compatible
        (fun run : {stores : (Key → Rows) × (Key → Rows) // EditedOnly (edited : Set Key) stores} =>
          run.val.2) live => fun key : watched => run.val.val.1 key) = Finset.univ.image old := by
      ext rows
      simp only [Finset.mem_image, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨⟨⟨⟨entry, now⟩, only⟩, rfl⟩, rfl⟩
        refine ⟨fun key => entry key, funext fun key => ?_⟩
        by_cases changed : key.val ∈ edited
        · simp [old, changed]
        · simpa [old, changed] using only key (by simpa using changed)
      · rintro ⟨rows, rfl⟩
        let entry : Key → Rows := fun key =>
          if inside : key ∈ watched ∩ edited then rows ⟨key, inside⟩ else live key
        have only : EditedOnly (edited : Set Key) (entry, live) := fun key kept => by
          have outside : key ∉ watched ∩ edited := fun inside =>
            kept (by simpa using (Finset.mem_inter.mp inside).2)
          change live key = entry key
          simp only [entry]
          rw [dite_eq_right outside]
        refine ⟨⟨⟨(entry, live), only⟩, rfl⟩, funext fun key => ?_⟩
        by_cases changed : key.val ∈ edited <;> simp [entry, old, changed]
    rw [image, Finset.card_image_of_injective _ injective, Finset.card_univ, Fintype.card_fun,
      Fintype.card_coe]
  constructor
  · intro enough
    obtain ⟨rows⟩ := ‹Nonempty Rows›
    exact (each fun _ => rows) ▸ enough fun _ => rows
  · intro enough live
    exact (each live).trans_le enough

end Count

/-- The reads of a query are those of the entry, in every live store that its
consumer may reach, when the journal holds the entry's rows of those
dependencies that may be edited. The others need no journal. -/
theorem stream_journal_of_edits (matchRow : Pattern → Row → Env → List Env)
    (entry : Key → List Row) (edited : Set Key) (kept : List Key) (query : Query Key Pattern)
    (coverage : ∀ key ∈ dependencies query, key ∈ edited → key ∈ kept) (env : Env) :
    stream matchRow (fun live : {live : Key → List Row // EditedOnly edited (entry, live)} =>
        journal kept entry live.val) query env =
      Search.superpose (evaluate matchRow entry query env) := by
  apply stream_entry
  intro live key member
  unfold journal
  split
  · rfl
  · next missing =>
      exact live.property key fun allowed => missing (coverage key member allowed)

namespace Controls

/-- A journal that starts after the first write cannot be read. One copy at
the entry, removed by that write, and no copy at the entry leave the same live
store and the same empty journal. -/
theorem the_first_write_has_to_be_recorded :
    ¬ ∃ read : (Unit → ℤ) → List ℤ → Option (↥(Set.univ : Set Unit) → ℤ), ∀ copy : Bool,
      read (fun _ => 0) [] = some fun _ => if copy then 1 else 0 := by
  intro reads
  have same := (journal_reads_entry_iff
    (fun (copy : Bool) (_ : Unit) => if copy then (1 : ℤ) else 0) (fun _ _ => 0)
    (fun _ => ([] : List ℤ)) Set.univ).mp reads true false rfl rfl () trivial
  exact absurd same (by decide)

/-- The same two runs for a reader that may refuse. It has to answer the run
without a copy, in which no write was left out. Without a mark it is then wrong
about the other run; with a mark it refuses that one. -/
theorem a_write_left_out_has_to_leave_a_mark :
    (¬ ∃ read : (Unit → ℤ) → List ℤ → Option (↥(Set.univ : Set Unit) → ℤ),
        read (fun _ => 0) [] = some (fun _ => 0) ∧
        ∀ (copy : Bool) rows, read (fun _ => 0) [] = some rows →
          rows = fun _ => if copy then 1 else 0) ∧
      ∃ read : (Unit → ℤ) → Bool → Option (↥(Set.univ : Set Unit) → ℤ),
        read (fun _ => 0) false = some (fun _ => 0) ∧
        ∀ (copy : Bool) rows, read (fun _ => 0) copy = some rows →
          rows = fun _ => if copy then 1 else 0 := by
  constructor
  · rintro ⟨read, answers, sound⟩
    exact absurd (congrFun (sound true _ answers) ⟨(), trivial⟩) (by decide)
  · refine ⟨fun _ leftOut => if leftOut then none else some fun _ => 0, rfl, ?_⟩
    rintro (_ | _) rows answer
    · exact (Option.some.inj answer).symm
    · cases answer

/-- Stored atoms by their heads, `none` for a variable at the head. A selector
with the head `0` matches atoms of both kinds: it is not enough to watch its
own head, and it is enough to watch the variable heads as well. -/
theorem variable_heads_have_to_be_watched :
    let matching : Option ℕ → Multiset Unit := fun head =>
      if head = none ∨ head = some 0 then {()} else 0
    (¬ ∀ atom, matching atom ≠ 0 → atom ∈ ({some 0} : Set (Option ℕ))) ∧
      ∀ atom, matching atom ≠ 0 → atom ∈ ({none, some 0} : Set (Option ℕ)) := by
  intro matching
  refine ⟨fun covered => ?_, fun atom met => ?_⟩
  · exact absurd (covered none (by simp [matching])) (by simp)
  · by_contra unwatched
    exact met (by simpa [matching] using unwatched)

end Controls

end Written

end Mettapedia.Machines.Cursor.EntryQueryTree
