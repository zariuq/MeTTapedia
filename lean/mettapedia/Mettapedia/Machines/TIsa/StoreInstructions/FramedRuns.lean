module

public import Mettapedia.Machines.TIsa.StoreInstructions.DeclarationStepRefinement

/-!
# Runs of invocations with frames

The compiled firing loop with frames (`ContextualFrames.framedProgram`) is invoked once per firing,
as t-ISA leaf invocations are, and the host resumes the run between two invocations. One invocation
needs fourteen hypotheses (`ContextualFrames.program_refines_contextual_step`); this module shows
which of them a run keeps by itself, which the host must supply between invocations, and that a run
of invocations refines a run of steps with every activation it opens resident and every two apart.

**The invariant** (`Placed`): the store well formed and within its allowance, the placement law
(`CellTable`), the frame invariant of the ledger with the cell table as the captured cells, coherent
descriptors, and every live activation fitting the stride and capturing only identities the store
has allocated. One invocation re-establishes it (`invocation`): after a firing for the ledger with
the firing's activation opened, after a refusal or an exhaustion for the same ledger.

**What the program cannot re-establish.** An invocation writes neither its frame words nor its
regions (`FiringLoop.Published`), so two facts are the host's:

* **the argument** (`FreshArgument`): the frame word holding the invocation's argument is the offset
  of the ledger's fresh frame. A firing opens the fresh scope and the next fresh scope is the next
  number (`ContextualFrames.Ledger.open_fresh`), so the argument of the firing's invocation is stale
  for the next one;
* **room** (`Room`, the growth contract): before each invocation the frame region has room for the
  fresh frame, the cell table has a cell for every identity the store has allocated, and the store
  fits the loop cap. Each firing consumes room: one frame, one identity per value its rule makes, and
  at most that many more occurrences.

**The host obligation between invocations** (`Resumes`): the host passes the store, the allowance
and the receipt on; keeps the words of every live activation's slots; keeps the base and the mode of
the frame region and of the cell table and may lengthen them in place, keeping the frame region
below `2^64` and the cell table below the frames; keeps the descriptors coherent; and writes the
offset of the next fresh frame into the argument. Meeting it re-establishes the invariant and the
argument (`Placed.resume`). The bases are fixed because the words of the slots are addresses: a
private slot holds its own address and a captured slot the address of a cell.

**Runs** (`Invoked`): from a state, each invocation has room, fires the first firing the evaluator
finds, the firing's activation joins the ledger, and the host resumes. **The theorem**
(`invoked_refines`): the run's firings are the scheduler's, each publication a step of the step
theory (`Scheduled`); the ledger's live scopes are the old ones and one fresh scope per firing, each
holding its firing's activation, the old layouts kept; one unit is paid per firing; and the invariant
holds at the end, so every two live activations, opened by the run or before it, are apart and never
share a private slot (`invoked_private_separate`). Identities are never rewritten: an identity a run
keeps carries the value it had (`publish_stable`, `scheduled_stable`), so a captured cell names the
same occurrence value for the whole run.

**The host that writes the argument and nothing else** (`argue`) meets the obligation at every
state with the invariant (`argue_resumes`). With regions that have room for `n` firings from the
start, the compiled program invoked `n` times through it (`invokeFramed`) fires `n` times, or stops
at a refusal or an exhaustion, and what it fires is a hosted run (`invokeFramed_runs`). At
declaration frames (`declaration_run`) the run's stores are the lowerings of ground stores, each a
step at declaration frames from the one before.

**Controls.** Through the argument host, a rule with a binder fires twice and both activations are
resident and apart (`Controls.two_firings`). A host that skips the argument: the second firing opens
its activation over the first's frame, a store through the second's private slot is read in the
first's, and the ledger of the two activations does not hold (`Controls.skipped_argument_shares_a_slot`,
`Controls.skipped_argument_breaks_holds`). A store that rewrites an occurrence in place keeps its
identity, hence its cell, and changes its value, which publication never does
(`Controls.rewriting_in_place_breaks_a_capture`).
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Machines.TIsa.StoreInstructions.FramedRuns

open SourceSyntax Derivation ContextualActivations ContextualFrames
open Derivation.ContextualSemantics
open ActivationOpening (cellAt Celled argumentSlot)
open Mettapedia.Logic.LP (ScopedVar)
open Mettapedia.GSLT.LanguageDef.SignatureIndexedABT (Term)
open Mettapedia.Languages.ProcessCalculi.MeTTaCalculus.OccurrenceCommits.Sources (Subst)

/-! ## Stores along a run -/

section Stores

universe v w

variable {V : Type v} {B : Type w}

/-- Publication allocates one identity per made value. -/
theorem publish_fresh (s : Store V) (m : Match V B) : (publish s m).fresh = s.fresh + m.made.length :=
  (publish_occurrences s m).2

/-- Publication adds at most one occurrence per made value. -/
theorem publish_length (s : Store V) (m : Match V B) :
    (publish s m).occurrences.length ≤ s.occurrences.length + m.made.length := by
  rw [(publish_occurrences s m).1, List.length_append, List.length_map, List.length_zipIdx]
  have := List.length_filter_le (fun x : ℕ × V => !(m.taken.contains x.1)) s.occurrences
  omega

/-- **Publication never rewrites an occurrence**: an occurrence of the published store whose
identity the store had already allocated is an occurrence of the store, with the same value. -/
theorem publish_stable (s : Store V) (m : Match V B) {o : ℕ} {v : V}
    (inside : (o, v) ∈ (publish s m).occurrences) (old : o < s.fresh) : (o, v) ∈ s.occurrences := by
  rw [(publish_occurrences s m).1] at inside
  rcases List.mem_append.mp inside with kept | made
  · exact (List.mem_filter.mp kept).1
  · obtain ⟨x, _, same⟩ := List.mem_map.mp made
    simp only [Prod.mk.injEq] at same
    omega

/-- Publication keeps every occurrence it does not take. -/
theorem publish_keeps (s : Store V) (m : Match V B) {o : ℕ} {v : V} (inside : (o, v) ∈ s.occurrences)
    (untaken : o ∉ m.taken) : (o, v) ∈ (publish s m).occurrences := by
  rw [(publish_occurrences s m).1]
  exact List.mem_append_left _ (List.mem_filter.mpr ⟨inside, by simpa using untaken⟩)

end Stores

/-! ## The invariant, the argument and room -/

section Invariant

variable {Head Name : Type}

/-- The states of the compiled program on terms with binders. -/
abbrev CState (Head Name : Type) := State (Closed Head) (Subst Name (Term Head))

/-- **The invariant of a run** at a ledger: the store well formed and within its allowance, the
placement law, the frame invariant of the ledger with the cell table as the captured cells, coherent
descriptors, and every live activation fitting the stride and capturing only identities the store
has allocated. -/
structure Placed (frames : Frames) (cells : Region) (stride : ℕ) (ledger : Ledger Name ℕ)
    (st : CState Head Name) : Prop where
  wf : st.store.WellFormed
  funds : st.machine.spent.toNat ≤ st.machine.budget.toNat
  table : CellTable frames cells stride st.machine
  holds : ledger.Holds frames (cellAt (st.machine.regions cells).base.toNat) st.machine
  coherent : FrameWords.Coherent st.machine
  fitting : ∀ scope ∈ ledger.live, frameBytes frames (ledger.layouts scope) ≤ stride
  allocated : ∀ scope ∈ ledger.live, ∀ name, Sum.inr name ∈ ledger.layouts scope → name < st.store.fresh

/-- **The argument names the fresh frame**: the frame word holding the invocation's argument is the
offset of the frame of the ledger's fresh scope. -/
def FreshArgument (stride : ℕ) (ledger : Ledger Name ℕ) (st : CState Head Name) : Prop :=
  st.machine.frame argumentSlot = BitVec.ofNat 64 (stride * ledger.fresh)

/-- **Room for an invocation**, the growth contract: the frame region has room for the frame of the
ledger's fresh scope, the cell table has a cell for every identity the store has allocated, and the
store fits the loop cap. -/
structure Room (cap : BitVec 32) (frames : Frames) (cells : Region) (stride : ℕ) (ledger : Ledger Name ℕ)
    (st : CState Head Name) : Prop where
  frame : stride * ledger.fresh + stride ≤ (st.machine.regions frames.region).length.toNat
  cells : 8 * st.store.fresh ≤ (st.machine.regions cells).length.toNat
  capped : st.store.occurrences.length ≤ cap.toNat

variable {frames : Frames} {cells : Region} {stride : ℕ} {ledger : Ledger Name ℕ} {st : CState Head Name}

/-- With room, every present identity has a cell. -/
theorem Room.present {cap : BitVec 32} (placed : Placed frames cells stride ledger st)
    (room : Room cap frames cells stride ledger st) : ∀ o ∈ st.store.ids, Celled cells st.machine o := by
  intro o member
  obtain ⟨v, inside⟩ := Store.mem_ids.mp member
  have below := placed.wf.2 _ inside
  have enough := room.cells
  unfold Celled
  simp only at below
  omega

/-- With room, every identity a live activation captures has a cell. -/
theorem Room.captured {cap : BitVec 32} (placed : Placed frames cells stride ledger st)
    (room : Room cap frames cells stride ledger st) :
    ∀ scope ∈ ledger.live, ∀ name, Sum.inr name ∈ ledger.layouts scope → Celled cells st.machine name := by
  intro scope live name captured
  have below := placed.allocated scope live name captured
  have enough := room.cells
  unfold Celled
  omega

end Invariant

/-! ## One invocation -/

section Invocation

variable {Head Name : Type} [DecidableEq Head] [DecidableEq Name]
  {frames : Frames} {cells : Region} {stride : ℕ}

/-- **One invocation re-establishes the invariant.** From a state with the invariant at a ledger,
the argument naming the ledger's fresh frame, and room, one invocation of the compiled program with
frames either

* FIRES the first firing `(r, m)` the evaluator finds: one unit paid, the store published, which is
  one step of the step theory, the regions and the frame words kept, and the memory the frame
  `openFrame` writes for the firing's activation at the fresh scope; the invariant holds for the
  ledger with that activation opened;
* REFUSES: the evaluator finds no firing, no step is possible, nothing is done, and the invariant,
  the argument and room hold as before; or
* is EXHAUSTED: a firing is found, so a step is possible, no unit is left, nothing is done, and the
  invariant, the argument and room hold as before. -/
theorem invocation (cap : BitVec 32) (P : List (CRule Head Name))
    (small : ∀ r ∈ P, r.body.take.length + r.body.read.length ≤ 8)
    (ranged : ∀ r ∈ P, RangeRestricted matcher r)
    (fits : ∀ r ∈ P, 8 * (frames.metadata + (ruleNames r).length + r.body.read.length) ≤ stride)
    {ledger : Ledger Name ℕ} {st : CState Head Name} (placed : Placed frames cells stride ledger st)
    (argued : FreshArgument stride ledger st) (room : Room cap frames cells stride ledger st) :
    (∃ payload after r m rest,
        execute matcher st (framedProgram cap frames cells P) = .returned .completed payload after ∧
        firings matcher P st.store = (r, m) :: rest ∧
        Published st.store m (openFrame frames (cellAt (st.machine.regions cells).base.toNat)
          (firingLayout r m) ledger.fresh st.machine).memory st after ∧
        after.machine.spent.toNat = st.machine.spent.toNat + 1 ∧
        semantics.GroundStep P st.store after.store ∧
        Placed frames cells stride (ledger.open (firingLayout r m)) after) ∨
    (∃ payload after,
        execute matcher st (framedProgram cap frames cells P) = .returned .refused payload after ∧
        firings matcher P st.store = [] ∧ Unpaid st.store st after ∧
        (∀ next, ¬ semantics.GroundStep P st.store next) ∧
        Placed frames cells stride ledger after ∧ FreshArgument stride ledger after ∧
        Room cap frames cells stride ledger after) ∨
    (∃ payload after,
        execute matcher st (framedProgram cap frames cells P) = .returned .exhausted payload after ∧
        firings matcher P st.store ≠ [] ∧ Unpaid st.store st after ∧
        st.machine.budget.toNat ≤ st.machine.spent.toNat ∧ (∃ next, semantics.GroundStep P st.store next) ∧
        Placed frames cells stride ledger after ∧ FreshArgument stride ledger after ∧
        Room cap frames cells stride ledger after) := by
  have fired := framedProgram_fires cap P st room.capped placed.funds small frames cells stride ledger.fresh
    placed.table placed.coherent argued (room.present placed) fits room.frame
  -- an invocation that does nothing keeps the invariant, the argument and room
  have kept : ∀ after : CState Head Name, Unpaid st.store st after →
      Placed frames cells stride ledger after ∧ FreshArgument stride ledger after ∧
        Room cap frames cells stride ledger after := by
    intro after unpaid
    have regions := unpaid.regions
    refine ⟨⟨unpaid.store ▸ placed.wf, by rw [unpaid.spent, unpaid.budget]; exact placed.funds,
      placed.table.congr regions, ?_, ?_, placed.fitting, by rw [unpaid.store]; exact placed.allocated⟩, ?_, ?_⟩
    · rw [regions]
      exact placed.holds.congr regions unpaid.memory
    · intro region
      rw [unpaid.frame, regions]
      exact placed.coherent region
    · unfold FreshArgument
      rw [unpaid.frame]
      exact argued
    · exact ⟨by rw [regions]; exact room.frame, by rw [unpaid.store, regions]; exact room.cells,
        by rw [unpaid.store]; exact room.capped⟩
  cases found : firings matcher P st.store with
  | nil =>
      rw [found] at fired
      obtain ⟨payload, after, flowing, unpaid⟩ := fired
      exact .inr (.inl ⟨payload, after, flowing, rfl, unpaid,
        (semantics.firings_eq_nil_iff P st.store placed.wf ranged).mp found, kept after unpaid⟩)
  | cons first rest =>
      rw [found] at fired
      have member : (first.1, first.2) ∈ firings matcher P st.store := by
        rw [found]
        exact List.mem_cons_self
      have step := semantics.groundStep_publish P placed.wf member
      have inP : first.1 ∈ P := ((mem_firings P st.store first.1 first.2).mp member).1
      have solved := ((mem_firings P st.store first.1 first.2).mp member).2
      rcases fired with ⟨paying, payload, after, flowing, published⟩ | ⟨broke, payload, after, flowing, unpaid⟩
      · have spentAfter : after.machine.spent.toNat = st.machine.spent.toNat + 1 := by
          rw [published.spent, BitVec.toNat_add_of_lt]
          · rfl
          · have := st.machine.budget.isLt
            change st.machine.spent.toNat + 1 < 2 ^ 64
            omega
        refine .inl ⟨payload, after, first.1, first.2, rest, flowing, rfl, published, spentAfter, ?_, ?_⟩
        · rw [published.store]
          exact step
        · have regions := published.regions
          have layoutFits := firingLayout_fits st.store solved (fits _ inP)
          have readPresent : ∀ o ∈ first.2.read, o ∈ st.store.ids := firing_reads_present st.store solved
          have opened := placed.holds.open placed.table.placement (firingLayout first.1 first.2) layoutFits
            (fun name captured => room.present placed name (readPresent name (firingLayout_captures captured)))
            placed.fitting (room.captured placed) room.frame
          have grows : st.store.fresh ≤ after.store.fresh := by
            rw [published.store, publish_fresh]
            omega
          refine ⟨?_, ?_, placed.table.congr regions, ?_, ?_, ?_, ?_⟩
          · rw [published.store]
            exact publish_wellFormed placed.wf first.2
          · rw [spentAfter, published.budget]
            omega
          · rw [regions]
            exact opened.congr (by rw [regions]; exact ((writeSlots_regions _ st.machine).1).symm)
              published.memory
          · intro region
            rw [published.frame, regions]
            exact placed.coherent region
          · intro scope member
            by_cases atFresh : scope = ledger.fresh
            · subst atFresh
              rw [Ledger.open_layouts_fresh]
              exact layoutFits
            · rw [Ledger.open_layouts_ne _ _ atFresh]
              exact placed.fitting scope ((Finset.mem_insert.mp member).resolve_left atFresh)
          · intro scope member name captured
            by_cases atFresh : scope = ledger.fresh
            · subst atFresh
              rw [Ledger.open_layouts_fresh] at captured
              obtain ⟨v, inside⟩ := Store.mem_ids.mp (readPresent name (firingLayout_captures captured))
              have below := placed.wf.2 _ inside
              simp only at below
              omega
            · rw [Ledger.open_layouts_ne _ _ atFresh] at captured
              have below := placed.allocated scope ((Finset.mem_insert.mp member).resolve_left atFresh) name
                captured
              omega
      · exact .inr (.inr ⟨payload, after, flowing, by simp, unpaid, broke, ⟨_, step⟩, kept after unpaid⟩)

end Invocation

/-! ## The host between invocations -/

section Host

variable {Head Name : Type} {frames : Frames} {cells : Region} {stride : ℕ}

/-- **A capability extended in place**: the same base and mode, and a length no shorter. -/
structure Extended (before after : WordExecution.Capability) : Prop where
  base : after.base = before.base
  mode : after.mode = before.mode
  longer : before.length.toNat ≤ after.length.toNat

/-- **The host obligation between two invocations**, from the state an invocation returns (`after`)
to the state the next one starts from (`next`), with the activations of `ledger` live: the store,
the allowance and the receipt passed on; the words of every live activation's slots kept; the frame
region and the cell table extended in place, the frame region still below `2^64` and the cell table
below the frames; the descriptors coherent; and the argument naming the ledger's fresh frame. -/
structure Resumes (frames : Frames) (cells : Region) (stride : ℕ) (ledger : Ledger Name ℕ)
    (after next : CState Head Name) : Prop where
  store : next.store = after.store
  budget : next.machine.budget = after.machine.budget
  spent : next.machine.spent = after.machine.spent
  slots : ∀ scope ∈ ledger.live, ∀ slot : Fin (ledger.layouts scope).length,
    next.machine.word (cellOf frames (cellAt (after.machine.regions cells).base.toNat) after.machine
        (.inl (ScopedVar.at scope slot))) =
      after.machine.word (cellOf frames (cellAt (after.machine.regions cells).base.toNat) after.machine
        (.inl (ScopedVar.at scope slot)))
  frameRegion : Extended (after.machine.regions frames.region) (next.machine.regions frames.region)
  cellTable : Extended (after.machine.regions cells) (next.machine.regions cells)
  fits : (next.machine.regions frames.region).base.toNat + (next.machine.regions frames.region).length.toNat <
    2 ^ 64
  below : (next.machine.regions cells).base.toNat + (next.machine.regions cells).length.toNat ≤
    (next.machine.regions frames.region).base.toNat
  coherent : FrameWords.Coherent next.machine
  argument : FreshArgument stride ledger next

/-- **Meeting the host obligation re-establishes the invariant and the argument.** -/
theorem Placed.resume {ledger : Ledger Name ℕ} {after next : CState Head Name}
    (placed : Placed frames cells stride ledger after) (resumes : Resumes frames cells stride ledger after next) :
    Placed frames cells stride ledger next ∧ FreshArgument stride ledger next := by
  have table := placed.table
  refine ⟨⟨resumes.store ▸ placed.wf, by rw [resumes.spent, resumes.budget]; exact placed.funds,
    ⟨table.spaced, table.aligned, table.short,
      ⟨by rw [resumes.frameRegion.mode]; exact table.region.writable,
        by rw [resumes.frameRegion.base]; exact table.region.aligned, Nat.zero_le _, resumes.fits⟩,
      by rw [resumes.cellTable.mode]; exact table.live, resumes.below⟩,
    ?_, resumes.coherent, placed.fitting, by rw [resumes.store]; exact placed.allocated⟩, resumes.argument⟩
  rw [resumes.cellTable.base]
  exact placed.holds.extend resumes.frameRegion.base resumes.frameRegion.mode resumes.frameRegion.longer
    resumes.fits resumes.slots

end Host

/-! ## Hosted runs -/

section Runs

variable {Head Name : Type} [DecidableEq Head] [DecidableEq Name]
  {frames : Frames} {cells : Region} {stride : ℕ}

/-- **The firings of a run are the scheduler's, each a step**: `Scheduled P s fired s'` when each
listed firing is the first the evaluator finds at its store, its publication is a step of the step
theory, and the last publication is `s'`. -/
def Scheduled (P : List (CRule Head Name)) :
    Store (Closed Head) → List (CRule Head Name × CMatch Head Name) → Store (Closed Head) → Prop
  | s, [], s' => s' = s
  | s, (r, m) :: fired, s' => (∃ rest, firings matcher P s = (r, m) :: rest) ∧
      semantics.GroundStep P s (publish s m) ∧ Scheduled P (publish s m) fired s'

/-- **A hosted run**: `Invoked cap frames cells stride P ledger st fired ledger' final` when, from
`st` with the activations of `ledger` live, each invocation of the compiled program with frames has
room, fires the first firing the evaluator finds, and the firing's activation joins the ledger,
the host resuming after each firing (`Resumes`); the run fires `fired` in order and reaches `final`
with the activations of `ledger'` live. -/
inductive Invoked (cap : BitVec 32) (frames : Frames) (cells : Region) (stride : ℕ)
    (P : List (CRule Head Name)) :
    Ledger Name ℕ → CState Head Name → List (CRule Head Name × CMatch Head Name) → Ledger Name ℕ →
      CState Head Name → Prop
  | done (ledger : Ledger Name ℕ) (st : CState Head Name) : Invoked cap frames cells stride P ledger st [] ledger st
  | fire {ledger ledger' : Ledger Name ℕ} {st after next final : CState Head Name} {payload : Word}
      {r : CRule Head Name} {m : CMatch Head Name} {rest fired : List (CRule Head Name × CMatch Head Name)}
      (room : Room cap frames cells stride ledger st)
      (fires : execute matcher st (framedProgram cap frames cells P) = .returned .completed payload after)
      (first : firings matcher P st.store = (r, m) :: rest)
      (resumes : Resumes frames cells stride (ledger.open (firingLayout r m)) after next)
      (later : Invoked cap frames cells stride P (ledger.open (firingLayout r m)) next fired ledger' final) :
      Invoked cap frames cells stride P ledger st ((r, m) :: fired) ledger' final

/-- **A hosted run of invocations refines a run of steps, and every activation it opens is resident
and apart from every other.** From a state with the invariant and the argument naming the fresh
frame, a hosted run fires the scheduler's firings, each a step (`Scheduled`); the invariant and the
argument hold at its end; the ledger's fresh scope advanced by one per firing; its live scopes are the
old ones and the run's, the `i`-th firing's activation at the `i`-th fresh scope, the old layouts
kept; and one unit was paid per firing. -/
theorem invoked_refines (cap : BitVec 32) (P : List (CRule Head Name))
    (small : ∀ r ∈ P, r.body.take.length + r.body.read.length ≤ 8)
    (ranged : ∀ r ∈ P, RangeRestricted matcher r)
    (fits : ∀ r ∈ P, 8 * (frames.metadata + (ruleNames r).length + r.body.read.length) ≤ stride)
    {ledger ledger' : Ledger Name ℕ} {st final : CState Head Name}
    {fired : List (CRule Head Name × CMatch Head Name)}
    (run : Invoked cap frames cells stride P ledger st fired ledger' final)
    (placed : Placed frames cells stride ledger st) (argued : FreshArgument stride ledger st) :
    Scheduled P st.store fired final.store ∧
      Placed frames cells stride ledger' final ∧ FreshArgument stride ledger' final ∧
      ledger'.fresh = ledger.fresh + fired.length ∧
      ledger'.live = ledger.live ∪ Finset.Ico ledger.fresh (ledger.fresh + fired.length) ∧
      (∀ scope ∈ ledger.live, ledger'.layouts scope = ledger.layouts scope) ∧
      (∀ (i : ℕ) (inside : i < fired.length),
        ledger'.layouts (ledger.fresh + i) = firingLayout fired[i].1 fired[i].2) ∧
      final.machine.spent.toNat = st.machine.spent.toNat + fired.length := by
  induction run with
  | done ledger st =>
      refine ⟨rfl, placed, argued, by simp, by simp, fun _ _ => rfl, fun i inside => absurd inside (by simp),
        by simp⟩
  | @fire ledger ledger' st after next final payload r m rest fired room fires first resumes later ih =>
      rcases invocation cap P small ranged fits placed argued room with
        ⟨payload', after', r', m', rest', fires', first', published, spentAfter, step, placed'⟩ |
          ⟨_, _, fires', _⟩ | ⟨_, _, fires', _⟩
      · rw [fires] at fires'
        cases fires'
        rw [first] at first'
        cases first'
        obtain ⟨placedNext, arguedNext⟩ := placed'.resume resumes
        obtain ⟨scheduled, placedFinal, arguedFinal, freshEq, liveEq, oldLayouts, newLayouts, spentEq⟩ :=
          ih placedNext arguedNext
        have openFresh := Ledger.open_fresh ledger (firingLayout r m)
        have notLive := ledger.fresh_not_live
        refine ⟨⟨⟨rest, first⟩, published.store ▸ step, ?_⟩, placedFinal, arguedFinal, ?_, ?_, ?_, ?_, ?_⟩
        · rw [← published.store, ← resumes.store]
          exact scheduled
        · rw [freshEq, openFresh]
          simp only [List.length_cons]
          omega
        · rw [liveEq, openFresh]
          ext scope
          simp only [Ledger.open, Finset.mem_union, Finset.mem_insert, Finset.mem_Ico, List.length_cons]
          constructor
          · rintro ((same | live) | ⟨low, high⟩)
            · exact .inr ⟨by omega, by omega⟩
            · exact .inl live
            · exact .inr ⟨by omega, by omega⟩
          · rintro (live | ⟨low, high⟩)
            · exact .inl (.inr live)
            · by_cases same : scope = ledger.fresh
              · exact .inl (.inl same)
              · exact .inr ⟨by omega, by omega⟩
        · intro scope live
          have different : scope ≠ ledger.fresh := fun same => notLive (same ▸ live)
          rw [oldLayouts scope (Finset.mem_insert_of_mem live), Ledger.open_layouts_ne _ _ different]
        · intro i inside
          cases i with
          | zero =>
              rw [Nat.add_zero, oldLayouts ledger.fresh (Finset.mem_insert_self _ _),
                Ledger.open_layouts_fresh]
              rfl
          | succ j =>
              have shifted : ledger.fresh + (j + 1) = (ledger.open (firingLayout r m)).fresh + j := by
                rw [openFresh]
                omega
              rw [shifted, newLayouts j (by simpa using inside)]
              rfl
        · rw [spentEq, resumes.spent, spentAfter]
          simp only [List.length_cons]
          omega
      · rw [fires] at fires'
        cases fires'
      · rw [fires] at fires'
        cases fires'

/-- **No two activations of a hosted run share a private slot**: at the end of the run, a private
slot of a live activation, one the run opened or one it started with, never reads as any slot of
another live activation. -/
theorem invoked_private_separate (cap : BitVec 32) (P : List (CRule Head Name))
    (small : ∀ r ∈ P, r.body.take.length + r.body.read.length ≤ 8)
    (ranged : ∀ r ∈ P, RangeRestricted matcher r)
    (fits : ∀ r ∈ P, 8 * (frames.metadata + (ruleNames r).length + r.body.read.length) ≤ stride)
    {ledger ledger' : Ledger Name ℕ} {st final : CState Head Name}
    {fired : List (CRule Head Name × CMatch Head Name)}
    (run : Invoked cap frames cells stride P ledger st fired ledger' final)
    (placed : Placed frames cells stride ledger st) (argued : FreshArgument stride ledger st)
    {scope scope' : ℕ} (live : scope ∈ ledger'.live) (live' : scope' ∈ ledger'.live) (different : scope ≠ scope')
    (slot : Fin (ledger'.layouts scope).length) {name : Name} (located : (ledger'.layouts scope)[slot] = .inl name)
    (slot' : Fin (ledger'.layouts scope').length) :
    wordOf frames (cellAt (final.machine.regions cells).base.toNat) final.machine
        (identityAt (ledger'.layouts scope) scope slot) ≠
      wordOf frames (cellAt (final.machine.regions cells).base.toNat) final.machine
        (identityAt (ledger'.layouts scope') scope' slot') :=
  (invoked_refines cap P small ranged fits run placed argued).2.1.holds.private_separate live live' different slot
    located slot'

/-- **A scheduled run never rewrites an identity**: an occurrence of the last store whose identity
the first store had allocated is an occurrence of the first store, with the same value. A captured
cell, the cell of an identity, therefore names the same occurrence value along the whole run. -/
theorem scheduled_stable (P : List (CRule Head Name)) :
    ∀ (fired : List (CRule Head Name × CMatch Head Name)) (s s' : Store (Closed Head)),
      Scheduled P s fired s' → ∀ {o : ℕ} {v : Closed Head}, (o, v) ∈ s'.occurrences → o < s.fresh →
        (o, v) ∈ s.occurrences
  | [], s, s', scheduled, _, _, inside, _ => by
      change s' = s at scheduled
      rw [← scheduled]
      exact inside
  | (_, m) :: fired, s, s', ⟨_, _, later⟩, _, _, inside, old => by
      have grows : s.fresh ≤ (publish s m).fresh := by
        rw [publish_fresh]
        omega
      exact publish_stable s m (scheduled_stable P fired _ s' later inside (by omega)) old

end Runs

/-! ## The host that writes the argument -/

section Argue

variable {Head Name : Type} [DecidableEq Head] [DecidableEq Name]
  {frames : Frames} {cells : Region} {stride : ℕ}

/-- **The host that writes the argument and nothing else**: the offset of the frame of `scope` into
the argument word. -/
def argue (stride scope : ℕ) (st : CState Head Name) : CState Head Name :=
  {st with machine := {st.machine with
    frame := Function.update st.machine.frame argumentSlot (BitVec.ofNat 64 (stride * scope))}}

omit [DecidableEq Head] [DecidableEq Name] in
/-- **The host that writes the argument meets the host obligation** at every state with the
invariant, for the ledger whose fresh scope it names. -/
theorem argue_resumes {ledger : Ledger Name ℕ} {after : CState Head Name}
    (placed : Placed frames cells stride ledger after) :
    Resumes frames cells stride ledger after (argue stride ledger.fresh after) where
  store := rfl
  budget := rfl
  spent := rfl
  slots _ _ _ := rfl
  frameRegion := ⟨rfl, rfl, le_rfl⟩
  cellTable := ⟨rfl, rfl, le_rfl⟩
  fits := placed.table.region.fits
  below := placed.table.below
  coherent := by
    intro region
    have pointer : FrameWords.pointerSlot region ≠ argumentSlot := by
      intro same
      have values := congrArg Fin.val same
      simp only [FrameWords.pointerSlot, argumentSlot] at values
      have := region.isLt
      omega
    have length : FrameWords.lengthSlot region ≠ argumentSlot := by
      intro same
      have values := congrArg Fin.val same
      simp only [FrameWords.lengthSlot, argumentSlot] at values
      have := region.isLt
      omega
    simp only [argue, Function.update_of_ne pointer, Function.update_of_ne length]
    exact placed.coherent region
  argument := by
    simp [FreshArgument, argue]

/-- The most values a rule of a program makes. -/
def produced : List (CRule Head Name) → ℕ
  | [] => 0
  | r :: rs => max r.body.produce.length (produced rs)

theorem le_produced : ∀ {P : List (CRule Head Name)} {r : CRule Head Name}, r ∈ P →
    r.body.produce.length ≤ produced P
  | _ :: _, _, member => by
      rcases List.mem_cons.mp member with rfl | later
      · exact le_max_left _ _
      · exact le_trans (le_produced later) (le_max_right _ _)

/-- **Invoke the compiled program with frames once per firing**, at most `n` times, the argument
naming the frame of `scope`: after each firing the host `resume` gives the next invocation's state,
for the next scope. -/
def invokeFramed (cap : BitVec 32) (frames : Frames) (cells : Region) (P : List (CRule Head Name))
    (resume : ℕ → CState Head Name → CState Head Name) :
    ℕ → ℕ → CState Head Name → Flow (Closed Head) (Subst Name (Term Head))
  | 0, _, st => .continuing st
  | n + 1, scope, st =>
      match execute matcher st (framedProgram cap frames cells P) with
      | .returned .completed _ after => invokeFramed cap frames cells P resume n (scope + 1) (resume (scope + 1) after)
      | flow => flow

/-- **Invoked `n` times through the host that writes the argument, with room for `n` firings, the
compiled program with frames fires `n` times or stops at a refusal or an exhaustion, and what it fires
is a hosted run.** The growth contract is met from the start: the frame region has room for the
frames of the next `n` scopes, the cell table a cell for every identity `n` firings can allocate, and
the loop cap covers the store `n` firings can grow. -/
theorem invokeFramed_runs (cap : BitVec 32) (P : List (CRule Head Name))
    (small : ∀ r ∈ P, r.body.take.length + r.body.read.length ≤ 8)
    (ranged : ∀ r ∈ P, RangeRestricted matcher r)
    (fits : ∀ r ∈ P, 8 * (frames.metadata + (ruleNames r).length + r.body.read.length) ≤ stride) :
    ∀ (n : ℕ) (ledger : Ledger Name ℕ) (st : CState Head Name),
      Placed frames cells stride ledger st → FreshArgument stride ledger st →
      stride * (ledger.fresh + n) ≤ (st.machine.regions frames.region).length.toNat →
      8 * (st.store.fresh + n * produced P) ≤ (st.machine.regions cells).length.toNat →
      st.store.occurrences.length + n * produced P ≤ cap.toNat →
      ∃ (fired : List (CRule Head Name × CMatch Head Name)) (ledger' : Ledger Name ℕ) (final : CState Head Name),
        Invoked cap frames cells stride P ledger st fired ledger' final ∧
        ((fired.length = n ∧
            invokeFramed cap frames cells P (argue stride) n ledger.fresh st = .continuing final) ∨
          (fired.length < n ∧ ∃ payload after,
            invokeFramed cap frames cells P (argue stride) n ledger.fresh st = .returned .refused payload after ∧
            Unpaid final.store final after ∧ ∀ next, ¬ semantics.GroundStep P final.store next) ∨
          (fired.length < n ∧ ∃ payload after,
            invokeFramed cap frames cells P (argue stride) n ledger.fresh st = .returned .exhausted payload after ∧
            Unpaid final.store final after ∧ final.machine.budget.toNat ≤ final.machine.spent.toNat ∧
            ∃ next, semantics.GroundStep P final.store next))
  | 0, ledger, st, _, _, _, _, _ => ⟨[], ledger, st, .done ledger st, .inl ⟨rfl, rfl⟩⟩
  | n + 1, ledger, st, placed, argued, frameRoom, cellRoom, capRoom => by
      have frameStep : stride * ledger.fresh + stride ≤ stride * (ledger.fresh + (n + 1)) := by
        rw [Nat.mul_add, Nat.mul_succ]
        omega
      have later : (n + 1) * produced P = n * produced P + produced P := Nat.succ_mul n (produced P)
      have room : Room cap frames cells stride ledger st :=
        ⟨le_trans frameStep frameRoom, by omega, by omega⟩
      rcases invocation cap P small ranged fits placed argued room with
        ⟨payload, after, r, m, rest, fires, first, published, _, _, placed'⟩ |
          ⟨payload, after, fires, _, unpaid, none, _⟩ | ⟨payload, after, fires, _, unpaid, broke, some, _⟩
      · have member : (r, m) ∈ firings matcher P st.store := by
          rw [first]
          exact List.mem_cons_self
        obtain ⟨inP, solved⟩ := (mem_firings P st.store r m).mp member
        have made : m.made.length ≤ produced P := by
          rw [(solve_goals_lengths matcher st.store r m solved).2]
          exact le_produced inP
        let next : CState Head Name := argue stride (ledger.open (firingLayout r m)).fresh after
        have resumes : Resumes frames cells stride (ledger.open (firingLayout r m)) after next :=
          argue_resumes placed'
        obtain ⟨placedNext, arguedNext⟩ := placed'.resume resumes
        have openFresh := Ledger.open_fresh ledger (firingLayout r m)
        have storeNext : next.store = publish st.store m := published.store
        have regionsNext : next.machine.regions = st.machine.regions := published.regions
        obtain ⟨fired, ledger', final, run, ends⟩ := invokeFramed_runs cap P small ranged fits n
          (ledger.open (firingLayout r m)) next placedNext arguedNext
          (by
            rw [regionsNext, openFresh]
            have : stride * (ledger.fresh + 1 + n) = stride * (ledger.fresh + (n + 1)) := by
              congr 1
              omega
            rw [this]
            exact frameRoom)
          (by
            rw [storeNext, regionsNext, publish_fresh]
            omega)
          (by
            have length := publish_length st.store m
            rw [storeNext]
            omega)
        have unfolded : invokeFramed cap frames cells P (argue stride) (n + 1) ledger.fresh st =
            invokeFramed cap frames cells P (argue stride) n (ledger.open (firingLayout r m)).fresh next := by
          simp only [invokeFramed, fires, next, openFresh]
        refine ⟨(r, m) :: fired, ledger', final, .fire room fires first resumes run, ?_⟩
        rw [unfolded]
        simp only [List.length_cons]
        rcases ends with ⟨length, ran⟩ | ⟨length, rest⟩ | ⟨length, rest⟩
        · exact .inl ⟨by omega, ran⟩
        · exact .inr (.inl ⟨by omega, rest⟩)
        · exact .inr (.inr ⟨by omega, rest⟩)
      · refine ⟨[], ledger, st, .done ledger st, .inr (.inl ⟨by simp, payload, after, ?_, unpaid, none⟩)⟩
        simp only [invokeFramed, fires]
      · refine ⟨[], ledger, st, .done ledger st, .inr (.inr ⟨by simp, payload, after, ?_, unpaid, broke, some⟩)⟩
        simp only [invokeFramed, fires]

end Argue

/-! ## Runs at declaration frames -/

section Declarations

open Mettapedia.OSLF.Binding hiding instantiate instantiateArgs
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting
open Interface.Frames (Frame)
open Derivation.ContextualLowering
open Derivation.DeclarationFrames

variable {S : Signature} [DecidableEq S.Srt] [∀ s, DecidableEq (S.Op s)] [Inhabited S.Srt]
  {Name : Type} [DecidableEq Name]

/-- **The scheduled firings of a translated program from a lowered ground store are steps at
declaration frames**: the stores they pass through are the lowerings of well-formed ground stores,
each a step at declaration frames from the one before. -/
theorem scheduled_declaration_steps (P : List (NamedRule S Name)) (checked : ∀ d ∈ P, d.Checked)
    (ranged : ∀ d ∈ P, d.Ranged) (F : Frame S) :
    ∀ (fired : List (CRule (RawHead S) Name × CMatch (RawHead S) Name)) (s : Store (Ground S))
      (x : Store (Closed (RawHead S))), s.WellFormed →
      Scheduled (P.map NamedRule.translate) (lowerStore s) fired x →
      ∃ grounds : List (Store (Ground S)), grounds.length = fired.length ∧
        List.IsChain (DeclStep P F) (s :: grounds) ∧ (grounds.getLastD s).WellFormed ∧
        x = lowerStore (grounds.getLastD s)
  | [], s, x, wf, scheduled => ⟨[], rfl, .singleton s, wf, scheduled⟩
  | (r, m) :: fired, s, x, wf, ⟨⟨rest, first⟩, _, later⟩ => by
      have found : (r, m) ∈ firings matcher (P.map NamedRule.translate) (lowerStore s) := by
        rw [first]
        exact List.mem_cons_self
      obtain ⟨d, _, occurrence, s', _, publishEq, admitted, reads, _⟩ :=
        canonical_step_of_firing P checked ranged F s wf found
      have wf' : s'.WellFormed := by
        have published := publish_wellFormed ((lowerStore_wellFormed s).mpr wf) m
        rw [publishEq] at published
        exact (lowerStore_wellFormed s').mp published
      rw [publishEq] at later
      obtain ⟨grounds, length, chain, lastWf, last⟩ :=
        scheduled_declaration_steps P checked ranged F fired s' x wf' later
      refine ⟨s' :: grounds, by simp [length], .cons_cons ⟨_, admitted, reads⟩ chain, ?_, ?_⟩
      · rw [List.getLastD_cons]
        exact lastWf
      · rw [List.getLastD_cons]
        exact last

/-- **`n` invocations of the compiled program of a program at declaration frames, through the host
that writes the argument and with room for `n` firings, are `n` steps at declaration frames, or
fewer ending in a refusal (no step at declaration frames) or an exhaustion (a step, no unit left).**
The run's stores are the lowerings of the ground stores of the steps; the ledger's live scopes are
the old ones and one fresh scope per step, and at the end every live activation is resident and every
two are apart, so no two activations of the run, or of the ledger it started from, share a private
slot. -/
theorem declaration_run (cap : BitVec 32) (P : List (NamedRule S Name)) (checked : ∀ d ∈ P, d.Checked)
    (ranged : ∀ d ∈ P, d.Ranged) (F : Frame S) {frames : Frames} {cells : Region} {stride : ℕ}
    (small : ∀ d ∈ P, d.body.take.length + d.body.read.length ≤ 8)
    (fits : ∀ d ∈ P, 8 * (frames.metadata + (ruleNames d.translate).length + d.body.read.length) ≤ stride)
    (n : ℕ) (ledger : Ledger Name ℕ) (st : CState (RawHead S) Name) (s : Store (Ground S))
    (lowered : st.store = lowerStore s) (placed : Placed frames cells stride ledger st)
    (argued : FreshArgument stride ledger st)
    (frameRoom : stride * (ledger.fresh + n) ≤ (st.machine.regions frames.region).length.toNat)
    (cellRoom : 8 * (st.store.fresh + n * produced (P.map NamedRule.translate)) ≤
      (st.machine.regions cells).length.toNat)
    (capRoom : st.store.occurrences.length + n * produced (P.map NamedRule.translate) ≤ cap.toNat) :
    ∃ (grounds : List (Store (Ground S))) (ledger' : Ledger Name ℕ) (final : CState (RawHead S) Name),
      grounds.length ≤ n ∧ List.IsChain (DeclStep P F) (s :: grounds) ∧
      final.store = lowerStore (grounds.getLastD s) ∧
      ledger'.live = ledger.live ∪ Finset.Ico ledger.fresh (ledger.fresh + grounds.length) ∧
      ledger'.Holds frames (cellAt (final.machine.regions cells).base.toNat) final.machine ∧
      ((grounds.length = n ∧
          invokeFramed cap frames cells (P.map NamedRule.translate) (argue stride) n ledger.fresh st =
            .continuing final) ∨
        (grounds.length < n ∧ ∃ payload after,
          invokeFramed cap frames cells (P.map NamedRule.translate) (argue stride) n ledger.fresh st =
            .returned .refused payload after ∧ after.store = final.store ∧
          ledger'.Holds frames (cellAt (final.machine.regions cells).base.toNat) after.machine ∧
          ∀ s', ¬ DeclStep P F (grounds.getLastD s) s') ∨
        (grounds.length < n ∧ ∃ payload after,
          invokeFramed cap frames cells (P.map NamedRule.translate) (argue stride) n ledger.fresh st =
            .returned .exhausted payload after ∧ after.store = final.store ∧
          ledger'.Holds frames (cellAt (final.machine.regions cells).base.toNat) after.machine ∧
          ∃ s', DeclStep P F (grounds.getLastD s) s')) := by
  have allRanged : ∀ r ∈ P.map NamedRule.translate, RangeRestricted matcher r := by
    intro r member
    obtain ⟨d, inP, rfl⟩ := List.mem_map.mp member
    exact ranged_translate d (checked d inP) (ranged d inP)
  have allSmall : ∀ r ∈ P.map NamedRule.translate, r.body.take.length + r.body.read.length ≤ 8 := by
    intro r member
    obtain ⟨d, inP, rfl⟩ := List.mem_map.mp member
    simpa [NamedRule.translate, RuleInstance.map] using small d inP
  have allFits : ∀ r ∈ P.map NamedRule.translate,
      8 * (frames.metadata + (ruleNames r).length + r.body.read.length) ≤ stride := by
    intro r member
    obtain ⟨d, inP, rfl⟩ := List.mem_map.mp member
    simpa [NamedRule.translate, RuleInstance.map] using fits d inP
  have wf := (lowerStore_wellFormed s).mp (lowered ▸ placed.wf)
  obtain ⟨fired, ledger', final, run, ends⟩ := invokeFramed_runs cap (P.map NamedRule.translate) allSmall
    allRanged allFits n ledger st placed argued frameRoom cellRoom capRoom
  obtain ⟨scheduled, placedFinal, _, _, liveEq, _, _, _⟩ :=
    invoked_refines cap (P.map NamedRule.translate) allSmall allRanged allFits run placed argued
  rw [lowered] at scheduled
  obtain ⟨grounds, length, chain, lastWf, last⟩ :=
    scheduled_declaration_steps P checked ranged F fired s final.store wf scheduled
  have lowWf : (lowerStore (grounds.getLastD s)).WellFormed := (lowerStore_wellFormed _).mpr lastWf
  refine ⟨grounds, ledger', final, ?_, chain, last, by rw [length]; exact liveEq, placedFinal.holds, ?_⟩
  · rcases ends with ⟨equal, _⟩ | ⟨less, _⟩ | ⟨less, _⟩ <;> omega
  · rcases ends with ⟨equal, ran⟩ | ⟨less, payload, after, ran, unpaid, none⟩ |
        ⟨less, payload, after, ran, unpaid, _, some⟩
    · exact .inl ⟨by omega, ran⟩
    · refine .inr (.inl ⟨by omega, payload, after, ran, unpaid.store, ?_, fun s' declStep => ?_⟩)
      · exact placedFinal.holds.congr unpaid.regions unpaid.memory
      · have step := (declStep_iff P checked ranged F _ s' lastWf).mp declStep
        rw [← last] at step
        exact none _ step
    · refine .inr (.inr ⟨by omega, payload, after, ran, unpaid.store, ?_, ?_⟩)
      · exact placedFinal.holds.congr unpaid.regions unpaid.memory
      · obtain ⟨next, step⟩ := some
        rw [last] at step
        cases first : firings matcher (P.map NamedRule.translate) (lowerStore (grounds.getLastD s)) with
        | nil =>
            exact absurd step ((semantics.firings_eq_nil_iff _ _ lowWf allRanged).mp first next)
        | cons f rest =>
            have found : (f.1, f.2) ∈ firings matcher (P.map NamedRule.translate)
                (lowerStore (grounds.getLastD s)) := by
              rw [first]
              exact List.mem_cons_self
            obtain ⟨d, _, occurrence, s', _, _, admitted, reads, _⟩ :=
              canonical_step_of_firing P checked ranged F _ lastWf found
            exact ⟨s', _, admitted, reads⟩

end Declarations

/-! ## Controls -/

namespace Controls

open ContextualFrames.Controls (weaken weaken_ranged frames empty empty_fresh machine store keepWeaken
  storeFive constant)
open Derivation.ContextualSemantics.Controls (underBinder underBinder_checked identity)

/-- The machine of the controls with an allowance of two units. -/
def machine₂ : WordExecution.State := {machine with budget := 2}

/-- One occurrence of `λx. x`, no live activation, two units. -/
def initial₂ : CState Nat Nat := ⟨machine₂, store, fun _ => Match.start matcher⟩

theorem placed₂ : Placed frames 1 16 empty initial₂ where
  wf := ⟨by decide, by decide⟩
  funds := by decide
  table := ContextualFrames.Controls.table.congr rfl
  holds := ⟨fun _ member => by simp [empty] at member, fun _ member => by simp [empty] at member⟩
  coherent := FrameWords.record_coherent machine₂ _ rfl
  fitting _ member := by simp [empty] at member
  allocated _ member := by simp [empty] at member

theorem argued₂ : FreshArgument 16 empty initial₂ := by
  unfold FreshArgument
  rw [empty_fresh]
  decide

theorem weaken_small : ∀ r ∈ [weaken], r.body.take.length + r.body.read.length ≤ 8 := by
  intro r member
  simp only [List.mem_singleton] at member
  subst member
  decide

theorem weaken_rangedAll : ∀ r ∈ [weaken], RangeRestricted matcher r := by
  intro r member
  simp only [List.mem_singleton] at member
  subst member
  exact weaken_ranged

theorem weaken_fits : ∀ r ∈ [weaken], 8 * (frames.metadata + (ruleNames r).length + r.body.read.length) ≤ 16 := by
  intro r member
  simp only [List.mem_singleton] at member
  subst member
  decide

/-- The frame region's base, and the words at 80 and 96, the private slots of scopes 1 and 2, when a
run continues. -/
def observe : Flow (Closed Nat) (Subst Nat (Term Nat)) → Option (Word × Option Word × Option Word)
  | .continuing final => some ((final.machine.regions 0).base, final.machine.word 80, final.machine.word 96)
  | .returned .. => none

/-- **Through the host that writes the argument, a rule with a binder fires twice, and both
activations are resident and apart.** Invoked twice from `λx. x`, the compiled program of
`λx. ?F[x] ⟹ λx. λy. ?F[x]` fires twice, each firing the scheduler's and a step; the ledger of the
run has the scopes 1 and 2 live and holds at the end, so the two activations are resident and apart;
their private slots are the distinct cells 80 and 96, each holding its own address. -/
theorem two_firings :
    ∃ (fired : List (CRule Nat Nat × CMatch Nat Nat)) (ledger' : Ledger Nat ℕ) (final : CState Nat Nat),
      invokeFramed 4 frames 1 [weaken] (argue 16) 2 1 initial₂ = .continuing final ∧
      fired.length = 2 ∧ Scheduled [weaken] store fired final.store ∧ ledger'.live = {1, 2} ∧
      ledger'.Holds frames (cellAt (final.machine.regions 1).base.toNat) final.machine ∧
      final.machine.word 80 = some 80 ∧ final.machine.word 96 = some 96 := by
  obtain ⟨fired, ledger', final, run, ends⟩ := invokeFramed_runs 4 [weaken] weaken_small weaken_rangedAll
    weaken_fits 2 empty initial₂ placed₂ argued₂ (by rw [empty_fresh]; decide) (by decide) (by decide)
  have refined := invoked_refines 4 [weaken] weaken_small weaken_rangedAll weaken_fits run placed₂ argued₂
  have computed : observe (invokeFramed 4 frames 1 [weaken] (argue 16) 2 1 initial₂) =
      some (64, some 80, some 96) := by
    decide +kernel
  rw [empty_fresh] at ends
  rcases ends with ⟨length, ran⟩ | ⟨_, payload, after, ran, _⟩ | ⟨_, payload, after, ran, _⟩
  · rw [ran] at computed
    simp only [observe, Option.some.injEq, Prod.mk.injEq] at computed
    refine ⟨fired, ledger', final, ran, length, refined.1, ?_, refined.2.1.holds, computed.2.1, computed.2.2⟩
    rw [refined.2.2.2.2.1, length, empty_fresh]
    decide
  · rw [ran] at computed
    simp [observe] at computed
  · rw [ran] at computed
    simp [observe] at computed

/-- The frame pointer of the last activation opened, and the first activation's private slot, the
cell 80, after a store of `7` through the last activation's private slot, when a run continues. -/
def sharing : Flow (Closed Nat) (Subst Nat (Term Nat)) → Option (Word × Option Word)
  | .continuing final => some (final.machine.registers ActivationOpening.frameReg,
      (final.machine.store (final.machine.registers ActivationOpening.frameReg).toNat 7).word 80)
  | .returned .. => none

/-- **A host that skips the argument makes two activations share a private slot.** Invoked twice
through a host that leaves the argument as it was, the rule with a binder fires twice, but the second
firing opens its activation at the frame the stale argument names, scope 1's, at 80: a store through
the second activation's private slot is read in the first activation's private slot. Through the host
that writes the argument, the second activation's frame is at 96, and the first's private slot still
holds its own address. -/
theorem skipped_argument_shares_a_slot :
    sharing (invokeFramed 4 frames 1 [weaken] (fun _ st => st) 2 1 initial₂) = some (80, some 7) ∧
      sharing (invokeFramed 4 frames 1 [weaken] (argue 16) 2 1 initial₂) = some (96, some 80) := by
  decide +kernel

/-- The ledger of two activations of `λx. ?F[x] ⟹ λx. λy. ?F[x]`, at scopes 1 and 2. -/
def twoOpened : Ledger Nat ℕ := (empty.open [.inl 0]).open [.inl 0]

/-- **Skipping the argument breaks the frame invariant**: after two firings through the host that
leaves the argument as it was, the ledger of the two activations, at scopes 1 and 2, does not hold:
the frame of scope 2 was never written. -/
theorem skipped_argument_breaks_holds (final : CState Nat Nat)
    (ran : invokeFramed 4 frames 1 [weaken] (fun _ st => st) 2 1 initial₂ = .continuing final) :
    ¬ twoOpened.Holds frames (cellAt (final.machine.regions 1).base.toNat) final.machine := by
  intro holds
  have computed : observe (invokeFramed 4 frames 1 [weaken] (fun _ st => st) 2 1 initial₂) =
      some (64, some 80, none) := by
    decide +kernel
  rw [ran] at computed
  simp only [observe, Option.some.injEq, Prod.mk.injEq] at computed
  obtain ⟨base, _, empty96⟩ := computed
  have resident := holds.resident 2 (by decide)
  have one : (twoOpened.layouts 2).length = 1 := by decide
  have slot := resident.slots ⟨0, by rw [one]; decide⟩
  have cell : cellOf frames (cellAt (final.machine.regions 1).base.toNat) final.machine
      (.inl (ScopedVar.at 2 (⟨0, by rw [one]; decide⟩ : Fin (twoOpened.layouts 2).length))) = 96 := by
    simp only [cellOf, frames, ScopedVar.at, PreparedFrames.registerByte, base]
    rfl
  rw [cell, empty96] at slot
  cases slot

/-- **A store that rewrites an occurrence in place**: the value of the occurrence with an identity
replaced, the identity kept. -/
def rewriteInPlace {V : Type} (s : Store V) (o : ℕ) (v : V) : Store V :=
  ⟨s.occurrences.map fun x => if x.1 = o then (o, v) else x, s.fresh⟩

/-- **Rewriting an occurrence in place breaks a captured cell's meaning; publication never does.**
The firing of `read λx. ?F[x] ⟹ make λx. λy. ?F[x]` on `λx. x`, the occurrence with identity 5,
captures identity 5, whose cell is 40, binds `?F` so that its read premise is the value of identity 5,
and makes `λx. λy. x`. A store that writes the made value into the read occurrence, as a store without
takes may (tcalc's slot mode), keeps identity 5, so the captured slot still names the cell 40, and
replaces its value: the cell no longer names the occurrence the premise matched. Publication makes
the value under the fresh identity 6 and keeps identity 5's value (`publish_stable`). -/
theorem rewriting_in_place_breaks_a_capture :
    (firings matcher [keepWeaken] storeFive).map (fun f => (f.2.read, firingLayout f.1 f.2, f.2.made)) =
        [([5], [.inl 0, .inr 5], [constant])] ∧
      cellAt 0 5 = 40 ∧
      (firings matcher [keepWeaken] storeFive).map
          (fun f => matcher.instantiate f.2.bindings (.of underBinder underBinder_checked)) = [some identity] ∧
      storeFive.valueOf 5 = some identity ∧
      (firings matcher [keepWeaken] storeFive).map
          (fun f => ((publish storeFive f.2).valueOf 5, (publish storeFive f.2).valueOf 6)) =
        [(some identity, some constant)] ∧
      (rewriteInPlace storeFive 5 constant).valueOf 5 = some constant ∧ constant ≠ identity := by
  decide

end Controls

end Mettapedia.Machines.TIsa.StoreInstructions.FramedRuns
