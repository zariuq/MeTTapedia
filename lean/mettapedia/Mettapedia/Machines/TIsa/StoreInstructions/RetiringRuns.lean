module

public import Mettapedia.Machines.TIsa.StoreInstructions.FramedRuns

/-!
# Runs of invocations with retirement and frame reuse

A hosted run (`FramedRuns.Invoked`) only opens activations. Here the host may also **retire** a live
activation between two invocations. The ledger's fresh scope is one past its greatest live scope, so
retiring the greatest live scope lowers it, and the next opening **reuses** that scope's frame.

**When reuse is safe.** No live activation observes another's frame: its slots hold its own private
addresses and captured cells' addresses (`live_unobserved`). Besides the live activations, the host
holds **references**: words it may read or compare later, such as the identity of a binder a result
still mentions. A reference **observes** a frame when it points into it (`Into`). The invariant on references (`Referenced`):
each points below the frame region, where the captured cells lie (identities are never reused, so
neither are their cells), or into the frame of a live activation. A scope may retire only when no
reference the host keeps points into its frame (`Unobserved`); the host may drop references when it
retires one, and may acquire references below the frame region or into the frame a firing opens.

**The theorem** (`retiring_keeps`): a run of firings and retirements (`Retiring`) refines the scheduler's
run of steps (`Scheduled`), pays one unit per firing, and keeps the invariant of `FramedRuns.Placed`, the
argument naming the fresh frame, and the invariant on references; and **every opening is fresh**: no
reference the host holds when a firing opens its activation points into the opened frame, even when
the frame is a retired one's. So every two live activations are still apart and never share a private
slot (`retiring_private_separate`), now with frames reused.

**Why the condition is needed** (`Controls.premature_reuse_breaks_freshness`): after one firing, a host
that keeps the reference 80 to the first activation's binder and retires it anyway reuses its frame:
the next opening is at the retired scope, its frame contains 80, and in the run a store through the
second activation's private slot is read through the kept reference. With the reference dropped first,
the retirement is unobserved and the same reuse is a run of the theorem.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Machines.TIsa.StoreInstructions.RetiringRuns

open SourceSyntax Derivation ContextualActivations ContextualFrames FramedRuns
open Derivation.ContextualSemantics
open ActivationOpening (cellAt Celled argumentSlot)
open Mettapedia.Logic.LP (ScopedVar)
open Mettapedia.GSLT.LanguageDef.SignatureIndexedABT (Term)
open Mettapedia.Languages.ProcessCalculi.MeTTaCalculus.OccurrenceCommits.Sources (Subst)

/-! ## References and the frames they observe -/

section References

variable {Name : Type} {frames : Frames}

/-- **A word points into the frame** of an activation of a layout at a scope. -/
def Into (frames : Frames) (machine : WordExecution.State) (layout : Layout Name ℕ) (scope : ℕ) (word : Word) :
    Prop :=
  frameStart frames machine scope ≤ word.toNat ∧ word.toNat < frameStart frames machine scope + frameBytes frames layout

/-- **The references a host holds**: each points below the frame region, where the captured cells lie,
or into the frame of a live activation. -/
def Referenced (frames : Frames) (ledger : Ledger Name ℕ) (machine : WordExecution.State) (pending : Finset Word) :
    Prop :=
  ∀ word ∈ pending, word.toNat < (machine.regions frames.region).base.toNat ∨
    ∃ scope ∈ ledger.live, Into frames machine (ledger.layouts scope) scope word

/-- **No reference observes the frame of a scope**: none points into it. -/
def Unobserved (frames : Frames) (ledger : Ledger Name ℕ) (machine : WordExecution.State) (pending : Finset Word)
    (scope : ℕ) : Prop :=
  ∀ word ∈ pending, ¬ Into frames machine (ledger.layouts scope) scope word

/-- Pointing into a frame reads only the frame region's base. -/
theorem Into.congr {machine machine' : WordExecution.State} {layout : Layout Name ℕ} {scope : ℕ} {word : Word}
    (into : Into frames machine layout scope word)
    (base : (machine'.regions frames.region).base = (machine.regions frames.region).base) :
    Into frames machine' layout scope word := by
  unfold Into frameStart at into ⊢
  rw [base]
  exact into

/-- **Opening keeps the references when the host acquires only safe ones**: references it held, words
below the frame region, and words into the frame the opening allocates, at a state with the same frame
region base. -/
theorem Referenced.opened {ledger : Ledger Name ℕ} {machine machine' : WordExecution.State}
    {pending pending' : Finset Word} (referenced : Referenced frames ledger machine pending)
    (base : (machine'.regions frames.region).base = (machine.regions frames.region).base)
    (layout : Layout Name ℕ)
    (acquires : ∀ word ∈ pending', word ∈ pending ∨ word.toNat < (machine'.regions frames.region).base.toNat ∨
      Into frames machine' layout ledger.fresh word) :
    Referenced frames (ledger.open layout) machine' pending' := by
  intro word member
  rcases acquires word member with held | below | opened
  · rcases referenced word held with below | ⟨scope, live, into⟩
    · left
      rw [base]
      exact below
    · have different : scope ≠ ledger.fresh := fun same => ledger.fresh_not_live (same ▸ live)
      right
      refine ⟨scope, Finset.mem_insert_of_mem live, ?_⟩
      rw [Ledger.open_layouts_ne _ _ different]
      exact into.congr base
  · exact .inl below
  · right
    refine ⟨ledger.fresh, Finset.mem_insert_self _ _, ?_⟩
    rw [Ledger.open_layouts_fresh]
    exact opened

/-- **Retirement keeps the references when no kept reference observes the retired frame.** -/
theorem Referenced.retired {ledger : Ledger Name ℕ} {machine machine' : WordExecution.State}
    {pending pending' : Finset Word} {scope : ℕ} (referenced : Referenced frames ledger machine pending)
    (drops : pending' ⊆ pending) (unobserved : Unobserved frames ledger machine pending' scope)
    (base : (machine'.regions frames.region).base = (machine.regions frames.region).base) :
    Referenced frames (ledger.retire scope) machine' pending' := by
  intro word member
  rcases referenced word (drops member) with below | ⟨other, live, into⟩
  · left
    rw [base]
    exact below
  · have different : other ≠ scope := fun same => unobserved word member (same ▸ into)
    exact .inr ⟨other, Finset.mem_erase.mpr ⟨different, live⟩, into.congr base⟩

/-- **No live activation observes another's frame**: under the frame invariant, the word in each slot
of a live activation, a private slot's own address or a captured cell's address, points into no other
live activation's frame. Only references the host holds can observe a frame about to retire. -/
theorem live_unobserved {ledger : Ledger Name ℕ} {shared : ℕ → ℕ} {state : WordExecution.State}
    (holds : ledger.Holds frames shared state) {scope other : ℕ} (live : scope ∈ ledger.live)
    (otherLive : other ∈ ledger.live) (different : other ≠ scope) (slot : Fin (ledger.layouts other).length) :
    ¬ Into frames state (ledger.layouts scope) scope
      (wordOf frames shared state (identityAt (ledger.layouts other) other slot)) := by
  have apart := holds.apart other otherLive scope live different
  unfold identityAt
  cases located : (ledger.layouts other)[slot] with
  | inl name =>
    obtain ⟨low, high, small⟩ := private_cell_bounds (holds.resident other otherLive) slot.isLt
    have disjoint := apart.disjoint
    unfold Into wordOf
    simp only [openedAt, BitVec.toNat_ofNat, Nat.mod_eq_of_lt small]
    unfold frameStart at low high ⊢
    omega
  | inr name =>
    have captured : Sum.inr name ∈ ledger.layouts other := located ▸ List.getElem_mem slot.isLt
    have outside := (apart.outside name (.inl captured)).2
    have small := apart.representable name (.inl captured)
    unfold Into wordOf
    simp only [openedAt, cellOf, BitVec.toNat_ofNat, Nat.mod_eq_of_lt small]
    unfold Outside at outside
    omega

end References

/-! ## The invariant through retirement, and fresh openings -/

section Fresh

variable {Head Name : Type} {frames : Frames} {cells : Region} {stride : ℕ}

/-- **Retirement keeps the invariant of a run**: the retired activation leaves the ledger, and every
other one stays resident, apart, fitting and capturing allocated identities. -/
theorem Placed.retire {ledger : Ledger Name ℕ} {st : CState Head Name}
    (placed : Placed frames cells stride ledger st) (scope : ℕ) :
    Placed frames cells stride (ledger.retire scope) st :=
  ⟨placed.wf, placed.funds, placed.table, placed.holds.retire scope, placed.coherent,
    fun other live => placed.fitting other (Finset.mem_of_mem_erase live),
    fun other live => placed.allocated other (Finset.mem_of_mem_erase live)⟩

/-- **Every opening is fresh**: under the invariant, no reference the host holds points into the frame
of the ledger's fresh scope, for any layout fitting the stride; this holds whether the fresh scope is
new or a retired one's. -/
theorem opening_unobserved {ledger : Ledger Name ℕ} {st : CState Head Name} {pending : Finset Word}
    (placed : Placed frames cells stride ledger st) (referenced : Referenced frames ledger st.machine pending)
    {layout : Layout Name ℕ} (fits : frameBytes frames layout ≤ stride) :
    ∀ word ∈ pending, word.toNat < frameStart frames st.machine ledger.fresh ∨
      frameStart frames st.machine ledger.fresh + frameBytes frames layout ≤ word.toNat := by
  intro word member
  rcases referenced word member with below | ⟨scope, live, into⟩
  · left
    unfold frameStart
    omega
  · have different : scope ≠ ledger.fresh := fun same => ledger.fresh_not_live (same ▸ live)
    have scopeFits := placed.fitting scope live
    have spaced := placed.table.spaced
    unfold Into frameStart at into
    unfold frameStart
    rw [spaced] at into ⊢
    rcases Nat.lt_or_gt_of_ne different with lower | higher
    · left
      have step : stride * (scope + 1) ≤ stride * ledger.fresh := Nat.mul_le_mul_left stride lower
      rw [Nat.mul_succ] at step
      omega
    · right
      have step : stride * (ledger.fresh + 1) ≤ stride * scope := Nat.mul_le_mul_left stride higher
      rw [Nat.mul_succ] at step
      omega

end Fresh

/-! ## Runs with retirement -/

section Runs

variable {Head Name : Type} [DecidableEq Head] [DecidableEq Name]
  {frames : Frames} {cells : Region} {stride : ℕ}

/-- **What a run with retirement does**: a firing, with the references the host held when its
activation opened and the bytes of the opened frame, or the retirement of a scope. -/
inductive Event (Head Name : Type) [DecidableEq Head] [DecidableEq Name] where
  | fired (r : CRule Head Name) (m : CMatch Head Name) (pending : Finset Word) (start stop : ℕ)
  | retired (scope : ℕ)

/-- The firing of an event, if it is one. -/
def Event.firing : Event Head Name → Option (CRule Head Name × CMatch Head Name)
  | .fired r m _ _ _ => some (r, m)
  | .retired _ => none

/-- **A hosted run with retirement**: `Retiring cap frames cells stride P ledger pending st events ledger'
pending' final` when, from `st` with the activations of `ledger` live and the references `pending` held,

* a **firing**: the invocation has room and fires the first firing the evaluator finds, its activation
  joins the ledger, the host resumes, and keeps references it held, words below the frame region, or
  words into the opened frame; or
* a **retirement**: the host drops references so that none it keeps observes a live scope's frame,
  retires that scope, and resumes, the argument naming the retired ledger's fresh frame;

and so on through `events`, reaching `final` with the activations of `ledger'` live and the references
`pending'` held. A firing's event records the references held when its activation opened and the bytes
of the frame it opened. -/
inductive Retiring (cap : BitVec 32) (frames : Frames) (cells : Region) (stride : ℕ)
    (P : List (CRule Head Name)) :
    Ledger Name ℕ → Finset Word → CState Head Name → List (Event Head Name) → Ledger Name ℕ → Finset Word →
      CState Head Name → Prop
  | done (ledger : Ledger Name ℕ) (pending : Finset Word) (st : CState Head Name) :
      Retiring cap frames cells stride P ledger pending st [] ledger pending st
  | fire {ledger ledger' : Ledger Name ℕ} {pending pending' pending'' : Finset Word}
      {st after next final : CState Head Name} {payload : Word} {r : CRule Head Name} {m : CMatch Head Name}
      {rest : List (CRule Head Name × CMatch Head Name)} {events : List (Event Head Name)}
      (room : Room cap frames cells stride ledger st)
      (fires : execute matcher st (framedProgram cap frames cells P) = .returned .completed payload after)
      (first : firings matcher P st.store = (r, m) :: rest)
      (resumes : Resumes frames cells stride (ledger.open (firingLayout r m)) after next)
      (acquires : ∀ word ∈ pending', word ∈ pending ∨
        word.toNat < (next.machine.regions frames.region).base.toNat ∨
        Into frames next.machine (firingLayout r m) ledger.fresh word)
      (later : Retiring cap frames cells stride P (ledger.open (firingLayout r m)) pending' next events ledger'
        pending'' final) :
      Retiring cap frames cells stride P ledger pending st
        (.fired r m pending (frameStart frames st.machine ledger.fresh)
          (frameStart frames st.machine ledger.fresh + frameBytes frames (firingLayout r m)) :: events)
        ledger' pending'' final
  | retire {ledger ledger' : Ledger Name ℕ} {pending pending' pending'' : Finset Word}
      {st next final : CState Head Name} {scope : ℕ} {events : List (Event Head Name)}
      (live : scope ∈ ledger.live) (drops : pending' ⊆ pending)
      (unobserved : Unobserved frames ledger st.machine pending' scope)
      (resumes : Resumes frames cells stride (ledger.retire scope) st next)
      (later : Retiring cap frames cells stride P (ledger.retire scope) pending' next events ledger' pending''
        final) :
      Retiring cap frames cells stride P ledger pending st (.retired scope :: events) ledger' pending'' final

/-- **A run with retirement refines a run of steps, keeps the invariant, and opens every activation
fresh.** From a state with the invariant, the argument naming the fresh frame, and references
that point below the frame region or into live frames: the run's firings are the scheduler's, each a
step; one unit was paid per firing; at the end the invariant, the argument and the references' invariant
hold; and at every firing no reference the host held pointed into the frame it opened, whether a new
frame or a retired one's. -/
theorem retiring_keeps (cap : BitVec 32) (P : List (CRule Head Name))
    (small : ∀ r ∈ P, r.body.take.length + r.body.read.length ≤ 8)
    (ranged : ∀ r ∈ P, RangeRestricted matcher r)
    (fits : ∀ r ∈ P, 8 * (frames.metadata + (ruleNames r).length + r.body.read.length) ≤ stride)
    {ledger ledger' : Ledger Name ℕ} {pending pending' : Finset Word} {st final : CState Head Name}
    {events : List (Event Head Name)}
    (run : Retiring cap frames cells stride P ledger pending st events ledger' pending' final)
    (placed : Placed frames cells stride ledger st) (argued : FreshArgument stride ledger st)
    (referenced : Referenced frames ledger st.machine pending) :
    Scheduled P st.store (events.filterMap Event.firing) final.store ∧
      Placed frames cells stride ledger' final ∧ FreshArgument stride ledger' final ∧
      Referenced frames ledger' final.machine pending' ∧
      final.machine.spent.toNat = st.machine.spent.toNat + (events.filterMap Event.firing).length ∧
      ∀ r m held start stop, Event.fired r m held start stop ∈ events →
        ∀ word ∈ held, word.toNat < start ∨ stop ≤ word.toNat := by
  induction run with
  | done ledger pending st =>
      exact ⟨rfl, placed, argued, referenced, by simp, fun _ _ _ _ _ member => by cases member⟩
  | @fire ledger ledger' pending pending' pending'' st after next final payload r m rest events room fires first
      resumes acquires later ih =>
      rcases invocation cap P small ranged fits placed argued room with
        ⟨payload', after', r', m', rest', fires', first', published, spentAfter, step, placed'⟩ |
          ⟨_, _, fires', _⟩ | ⟨_, _, fires', _⟩
      · rw [fires] at fires'
        cases fires'
        rw [first] at first'
        cases first'
        obtain ⟨placedNext, arguedNext⟩ := placed'.resume resumes
        have base : (next.machine.regions frames.region).base = (st.machine.regions frames.region).base := by
          rw [resumes.frameRegion.base, published.regions]
        obtain ⟨scheduled, placedFinal, arguedFinal, referencedFinal, spentEq, fresh⟩ :=
          ih placedNext arguedNext (referenced.opened base (firingLayout r m) acquires)
        have member : (r, m) ∈ firings matcher P st.store := by
          rw [first]
          exact List.mem_cons_self
        obtain ⟨inP, solved⟩ := (mem_firings P st.store r m).mp member
        have opened := opening_unobserved placed referenced (firingLayout_fits st.store solved (fits r inP))
        refine ⟨?_, placedFinal, arguedFinal, referencedFinal, ?_, ?_⟩
        · simp only [List.filterMap_cons, Event.firing]
          refine ⟨⟨rest, first⟩, published.store ▸ step, ?_⟩
          rw [← published.store, ← resumes.store]
          exact scheduled
        · simp only [List.filterMap_cons, Event.firing, List.length_cons]
          rw [spentEq, resumes.spent, spentAfter]
          omega
        · intro r' m' held start stop event
          rcases List.mem_cons.mp event with now | earlier
          · cases now
            exact opened
          · exact fresh r' m' held start stop earlier
      · rw [fires] at fires'
        cases fires'
      · rw [fires] at fires'
        cases fires'
  | @retire ledger ledger' pending pending' pending'' st next final scope events live drops unobserved resumes
      later ih =>
      obtain ⟨placedNext, arguedNext⟩ := (Placed.retire placed scope).resume resumes
      have base : (next.machine.regions frames.region).base = (st.machine.regions frames.region).base :=
        resumes.frameRegion.base
      obtain ⟨scheduled, placedFinal, arguedFinal, referencedFinal, spentEq, fresh⟩ :=
        ih placedNext arguedNext (referenced.retired drops unobserved base)
      refine ⟨?_, placedFinal, arguedFinal, referencedFinal, ?_, ?_⟩
      · simp only [List.filterMap_cons, Event.firing]
        rw [← resumes.store]
        exact scheduled
      · simp only [List.filterMap_cons, Event.firing]
        rw [spentEq, resumes.spent]
      · intro r m held start stop event
        rcases List.mem_cons.mp event with now | earlier
        · cases now
        · exact fresh r m held start stop earlier

/-- **No two activations share a private slot, with frames reused**: at the end of a run with
retirement, a private slot of a live activation never reads as any slot of another live one. -/
theorem retiring_private_separate (cap : BitVec 32) (P : List (CRule Head Name))
    (small : ∀ r ∈ P, r.body.take.length + r.body.read.length ≤ 8)
    (ranged : ∀ r ∈ P, RangeRestricted matcher r)
    (fits : ∀ r ∈ P, 8 * (frames.metadata + (ruleNames r).length + r.body.read.length) ≤ stride)
    {ledger ledger' : Ledger Name ℕ} {pending pending' : Finset Word} {st final : CState Head Name}
    {events : List (Event Head Name)}
    (run : Retiring cap frames cells stride P ledger pending st events ledger' pending' final)
    (placed : Placed frames cells stride ledger st) (argued : FreshArgument stride ledger st)
    (referenced : Referenced frames ledger st.machine pending)
    {scope scope' : ℕ} (live : scope ∈ ledger'.live) (live' : scope' ∈ ledger'.live) (different : scope ≠ scope')
    (slot : Fin (ledger'.layouts scope).length) {name : Name} (located : (ledger'.layouts scope)[slot] = .inl name)
    (slot' : Fin (ledger'.layouts scope').length) :
    wordOf frames (cellAt (final.machine.regions cells).base.toNat) final.machine
        (identityAt (ledger'.layouts scope) scope slot) ≠
      wordOf frames (cellAt (final.machine.regions cells).base.toNat) final.machine
        (identityAt (ledger'.layouts scope') scope' slot') :=
  (retiring_keeps cap P small ranged fits run placed argued referenced).2.1.holds.private_separate live live'
    different slot located slot'

end Runs

/-! ## Controls -/

namespace Controls

open Mettapedia.Languages.ProcessCalculi
open ContextualFrames.Controls (weaken frames empty empty_fresh store constant one_firing)
open FramedRuns.Controls (initial₂ placed₂ argued₂ weaken_small weaken_rangedAll weaken_fits sharing)

/-- The ledger after the first firing of `λx. ?F[x] ⟹ λx. λy. ?F[x]`: its activation, `?F`'s private
slot, at scope 1. -/
def opened : Ledger Nat ℕ := empty.open [.inl 0]

theorem opened_live : opened.live = {1} := by
  show insert empty.fresh empty.live = {1}
  rw [empty_fresh]
  simp [empty]

/-- **Retiring the only activation makes its scope fresh again**: the next opening reuses its frame. -/
theorem retired_fresh : (opened.retire 1).fresh = 1 := by
  show ConstraintMultisetRewriting.ContextualActivationScopes.start (opened.live.erase 1) = 1
  rw [opened_live]
  simp [ConstraintMultisetRewriting.ContextualActivationScopes.start]

/-- **Premature reuse breaks freshness.** After the first firing the activation at scope 1 has its
private slot at 80, its frame `[80, 88)`. A host that keeps the reference 80 may not retire it, since
the reference observes its frame. Retiring it anyway makes scope 1 fresh again, so the next opening's
frame contains the kept reference. In the run, through a host that retires scope 1 and argues the
fresh frame, the second firing opens at 80, and a store through the second activation's private slot
is read through the kept reference 80; through the host that keeps scope 1 live, the second
activation opens at 96 and the reference still reads the first activation's slot. -/
theorem premature_reuse_breaks_freshness :
    ¬ Unobserved frames opened initial₂.machine {80} 1 ∧ (opened.retire 1).fresh = 1 ∧
      Into frames initial₂.machine [.inl 0] (opened.retire 1).fresh 80 ∧
      sharing (invokeFramed 4 frames 1 [weaken] (fun _ st => argue 16 1 st) 2 1 initial₂) = some (80, some 7) ∧
      sharing (invokeFramed 4 frames 1 [weaken] (argue 16) 2 1 initial₂) = some (96, some 80) := by
  have into : Into frames initial₂.machine [.inl 0] 1 80 := by
    unfold Into frameStart frameBytes
    decide
  refine ⟨fun unobserved => unobserved 80 (Finset.mem_singleton_self _) ?_, retired_fresh, ?_, ?_⟩
  · have layout : opened.layouts 1 = [.inl 0] := by
      simp [opened, Ledger.open, empty_fresh]
    rw [layout]
    exact into
  · rw [retired_fresh]
    exact into
  · constructor <;> decide +kernel

/-- **Retire with no reference held, then reuse**: one firing, the retirement of its activation, and a
second firing whose activation reuses the retired frame form a run with retirement through the host
that writes the argument. Both openings are at 80, the run ends with scope 1 live, and the invariant
holds there. -/
theorem retire_then_reuse :
    ∃ (events : List (Event Nat Nat)) (ledger' : Ledger Nat ℕ) (final : CState Nat Nat),
      Retiring 4 frames 1 16 [weaken] empty ∅ initial₂ events ledger' ∅ final ∧
      (∃ r m r' m', events = [.fired r m ∅ 80 88, .retired 1, .fired r' m' ∅ 80 88]) ∧
      ledger'.live = {1} ∧ Placed frames 1 16 ledger' final ∧ FreshArgument 16 ledger' final := by
  have room₀ : Room 4 frames 1 16 empty initial₂ := ⟨by rw [empty_fresh]; decide, by decide, by decide⟩
  rcases invocation 4 [weaken] weaken_small weaken_rangedAll weaken_fits placed₂ argued₂ room₀ with
    ⟨payload, after, r, m, rest, fires, first, published, spentAfter, _, placed₁⟩ |
      ⟨_, _, _, none, _⟩ | ⟨_, _, _, _, _, exhausted, _⟩
  rotate_left
  · have found := one_firing.2
    rw [show firings matcher [weaken] store = [] from none] at found
    cases found
  · exact absurd exhausted (by decide)
  have shapes := one_firing
  rw [show firings matcher [weaken] store = (r, m) :: rest from first] at shapes
  simp only [List.map_cons, List.cons.injEq, List.map_eq_nil_iff] at shapes
  obtain ⟨⟨tuple, -⟩, layout, -⟩ := shapes
  have stored : publish store m = ⟨[(1, constant)], 2⟩ := congrArg Prod.fst tuple
  have published₁ : after.store = ⟨[(1, constant)], 2⟩ := published.store.trans stored
  -- the host resumes, then retires scope 1, then resumes for the retired ledger
  let ledger₁ := empty.open (firingLayout r m)
  have opened₁ : ledger₁ = opened := by simp only [ledger₁, layout, opened]
  let next₁ := argue 16 ledger₁.fresh after
  have resumes₁ : Resumes frames 1 16 ledger₁ after next₁ := argue_resumes placed₁
  obtain ⟨placedNext₁, arguedNext₁⟩ := placed₁.resume resumes₁
  let ledger₂ := ledger₁.retire 1
  let next₂ := argue 16 ledger₂.fresh next₁
  have resumes₂ : Resumes frames 1 16 ledger₂ next₁ next₂ := argue_resumes (Placed.retire placedNext₁ 1)
  obtain ⟨placedNext₂, arguedNext₂⟩ := (Placed.retire placedNext₁ 1).resume resumes₂
  have fresh₂ : ledger₂.fresh = 1 := by
    simp only [ledger₂]
    rw [opened₁]
    exact retired_fresh
  have regions₂ : next₂.machine.regions = initial₂.machine.regions := published.regions
  have store₂ : next₂.store = ⟨[(1, constant)], 2⟩ := published₁
  have spent₂ : next₂.machine.spent = 1 := by
    show after.machine.spent = 1
    rw [published.spent]
    rfl
  have budget₂ : next₂.machine.budget = 2 := by
    show after.machine.budget = 2
    rw [published.budget]
    rfl
  have room₂ : Room 4 frames 1 16 ledger₂ next₂ := by
    refine ⟨?_, ?_, ?_⟩
    · rw [fresh₂, regions₂]
      decide
    · rw [store₂, regions₂]
      decide
    · rw [store₂]
      decide
  rcases invocation 4 [weaken] weaken_small weaken_rangedAll weaken_fits placedNext₂ arguedNext₂ room₂ with
    ⟨payload', after', r', m', rest', fires', first', published', spentAfter', _, placed₃⟩ |
      ⟨_, _, _, none', _⟩ | ⟨_, _, _, _, _, exhausted', _⟩
  rotate_left
  · rw [store₂] at none'
    exact absurd none' (by decide)
  · rw [budget₂, spent₂] at exhausted'
    exact absurd exhausted' (by decide)
  have layout' : firingLayout r' m' = [.inl 0] := by
    have shapes' : (firings matcher [weaken] (⟨[(1, constant)], 2⟩ : Store (Closed Nat))).map
        (fun f => firingLayout f.1 f.2) = [[.inl 0]] := by decide
    rw [← store₂, first'] at shapes'
    simp only [List.map_cons, List.cons.injEq] at shapes'
    exact shapes'.1
  let ledger₃ := ledger₂.open (firingLayout r' m')
  let final := argue 16 ledger₃.fresh after'
  have resumes₃ : Resumes frames 1 16 ledger₃ after' final := argue_resumes placed₃
  have run : Retiring 4 frames 1 16 [weaken] empty ∅ initial₂
      [.fired r m ∅ (frameStart frames initial₂.machine empty.fresh)
          (frameStart frames initial₂.machine empty.fresh + frameBytes frames (firingLayout r m)),
        .retired 1,
        .fired r' m' ∅ (frameStart frames next₂.machine ledger₂.fresh)
          (frameStart frames next₂.machine ledger₂.fresh + frameBytes frames (firingLayout r' m'))]
      ledger₃ ∅ final :=
    .fire room₀ fires first resumes₁ (fun _ member => by cases member)
      (.retire (by show 1 ∈ insert empty.fresh empty.live; rw [empty_fresh]; exact Finset.mem_insert_self _ _)
        (Finset.Subset.refl _)
        (fun _ member => by cases member) resumes₂
        (.fire room₂ fires' first' resumes₃ (fun _ member => by cases member) (.done ledger₃ ∅ final)))
  obtain ⟨-, placedFinal, arguedFinal, -⟩ := retiring_keeps 4 [weaken] weaken_small weaken_rangedAll
    weaken_fits run placed₂ argued₂ (fun _ member => by cases member)
  refine ⟨_, ledger₃, final, run, ⟨r, m, r', m', ?_⟩, ?_, placedFinal, arguedFinal⟩
  · rw [empty_fresh, fresh₂, layout, layout']
    have starts : frameStart frames initial₂.machine 1 = 80 ∧ frameStart frames next₂.machine 1 = 80 := by
      unfold frameStart
      rw [regions₂]
      decide
    rw [starts.1, starts.2]
    rfl
  · show insert ledger₂.fresh ledger₂.live = {1}
    rw [fresh₂]
    have empty₂ : ledger₂.live = ∅ := by
      show (empty.open (firingLayout r m)).live.erase 1 = ∅
      rw [layout]
      change opened.live.erase 1 = ∅
      rw [opened_live]
      simp
    rw [empty₂]
    rfl

end Controls

end Mettapedia.Machines.TIsa.StoreInstructions.RetiringRuns
