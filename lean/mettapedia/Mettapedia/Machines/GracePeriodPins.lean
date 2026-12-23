module

public import Mathlib.Data.Set.Basic
public import Mathlib.Logic.Function.Basic
public import Mathlib.Logic.Relation

@[expose] public section

set_option autoImplicit false
set_option linter.unusedSectionVars false

/-!
# Grace periods through pinned generations

Safe memory reclamation in the form that epoch-based reclamation, RCU and
generation-based clause garbage collection share: an object is reclaimed only
after a *grace period* in which no reader can still reach it.

Objects live from a birth generation until the generation at which they are
erased.  Readers *pin* generations; a reader may hold an object only if it
found the object visible at one of its pins.  A collector run takes the
current generation as its start, marks the pins of every reader, and frees
the objects that are invisible from the start on and at every marked pin.
An object may be a container that leads to other objects, such as an index:
a reader that walks it holds the container as well as what it finds there.

* `Step` is the protocol.  A writer allocates an object at the next
  generation (`alloc`) only when it is visible at no pinned generation, which
  also takes it out of the freed objects, and erases a live one (`erase`).
  A reader adds a pin at the current generation (`pin`), and may replace its
  pins by a subset of them (`repin`) only while every object it holds stays
  visible at a remaining pin.  The collector marks a reader's pins in one
  step (`scan`): it reads them atomically with respect to the reader's own
  pin updates.
* `inv_step`, `safe_of_reach`: no reachable state has a reader holding a
  freed object, for every interleaving of readers, writers and collector.
  `visible_step`: under the invariant, no step changes which objects are
  visible at a pinned generation.  `unseen_reach`, `freed_reusable`: from a
  state satisfying `Inv` with nothing freed (`unseen_init`), freed objects
  stay invisible from the current generation on and at every pinned
  generation (`Unseen`, not implied by `Inv`), so they may be allocated again.
* Six counterexamples show that each condition is needed:
  - `unpinned_view_unsafe`: a reader reads at a generation it has not
    pinned;
  - `unchecked_repin_unsafe`: a reader moves its pin to the current
    generation while it still holds an object only the old pin protects;
  - `slotwise_scan_unsafe`: the collector reads a reader's pins one at a
    time, and the reader moves a pin between two of these reads, even though
    each reader step keeps everything it holds covered;
  - `held_alloc_unsafe`: a writer allocates again an object a reader holds;
  - `alloc_rebirths_visible`: a writer allocates again an object no reader
    holds but a pinned generation sees, which changes what that generation
    sees;
  - `born_freed`: an allocation that leaves the object freed gives an object
    that is visible and yet freed, so no reader may take it.
  Positive controls: a freed object is allocated again and taken
  (`freed_reused`, the twin of `not_reusable_pinned`), and an object inserted
  after a finished reclamation is taken and held (`Store.reclaimed_then_held`).
* `Store` keeps objects in order with this state: insertion at either end,
  under an identity visible at no generation, is an `alloc` step, erasure of a
  live object by identity an `erase` step and reclamation a `finish` step,
  and the read at every pinned generation survives reclamation (see the
  section on stores).

Liveness of the collector and weak-memory orderings are outside this model:
every step is atomic and sequentially consistent.  A system implements the
scan assumption with a lock (or an equivalent handshake) that the collector
holds while it reads one reader's pins.

Reference: Gotsman, Rinetzky and Yang, "Verifying concurrent memory
reclamation algorithms with grace" (ESOP 2013), identify the grace period as
the pattern that hazard pointers, RCU and epoch-based reclamation share, and
verify such algorithms with it.
-/

namespace Mettapedia.Machines.GracePeriodPins

/-- An object exists from generation `born` on, up to but excluding `died`
once it is erased. -/
structure Life where
  born : ℕ
  died : Option ℕ

/-- The object exists at generation `g`. -/
def Life.Visible (l : Life) (g : ℕ) : Prop :=
  l.born ≤ g ∧ ∀ d, l.died = some d → g < d

/-- An object erased at the next generation is still visible at every
generation up to the current one. -/
theorem Life.visible_erase {l : Life} {g n : ℕ}
    (hv : l.Visible g) (hg : g ≤ n) : (Life.mk l.born (some (n + 1))).Visible g := by
  refine ⟨hv.1, ?_⟩
  intro d hd
  simp only [Option.some.injEq] at hd
  omega

/-- Erasing a live object at the next generation keeps its visibility at every generation up
to the current one. -/
theorem Life.visible_erase_iff {l : Life} {g n : ℕ} (alive : l.died = none) (hg : g ≤ n) :
    (Life.mk l.born (some (n + 1))).Visible g ↔ l.Visible g :=
  ⟨fun hv => ⟨hv.1, fun d hd => by simp [alive] at hd⟩, fun hv => Life.visible_erase hv hg⟩

instance Life.decidableVisible (l : Life) (g : ℕ) : Decidable (l.Visible g) :=
  match l with
  | ⟨born, none⟩ => decidable_of_iff (born ≤ g) (by simp [Life.Visible])
  | ⟨born, some died⟩ => decidable_of_iff (born ≤ g ∧ g < died) (by simp [Life.Visible])

/-- A collector between runs, or during a run with its start generation, the
generations it marked so far and the readers it scanned. -/
inductive Phase (R : Type) where
  | idle
  | running (start : ℕ) (marks : Set ℕ) (scanned : Set R)

structure St (R O : Type) where
  gen : ℕ
  life : O → Life
  freed : Set O
  pins : R → List ℕ
  held : R → List O
  phase : Phase R

variable {R O : Type} [DecidableEq R] [DecidableEq O]

/-- Invisible from the run's start on, and at every marked generation. -/
def Garbage (s : St R O) (start : ℕ) (marks : Set ℕ) (o : O) : Prop :=
  (∃ d, (s.life o).died = some d ∧ d ≤ start) ∧ ∀ m ∈ marks, ¬ (s.life o).Visible m

/-- The reclamation protocol. -/
inductive Step : St R O → St R O → Prop where
  /-- A writer adds an object: generations advance. -/
  | tick (s : St R O) : Step s { s with gen := s.gen + 1 }
  /-- A writer allocates an object visible at no pinned generation, born at the next
  generation; it is no longer freed. -/
  | alloc (s : St R O) (o : O) (fresh : ∀ r, ∀ p ∈ s.pins r, ¬ (s.life o).Visible p) :
      Step s { s with gen := s.gen + 1, life := Function.update s.life o ⟨s.gen + 1, none⟩,
                      freed := s.freed \ {o} }
  /-- A writer erases a live object at the next generation. -/
  | erase (s : St R O) (o : O) (h : (s.life o).died = none) :
      Step s { s with gen := s.gen + 1,
                      life := Function.update s.life o ⟨(s.life o).born, some (s.gen + 1)⟩ }
  /-- A reader pins the current generation. -/
  | pin (s : St R O) (r : R) :
      Step s { s with pins := Function.update s.pins r (s.pins r ++ [s.gen]) }
  /-- A reader keeps a subset of its pins that still covers what it holds. -/
  | repin (s : St R O) (r : R) (ps : List ℕ)
      (hsub : ∀ p ∈ ps, p ∈ s.pins r)
      (hcov : ∀ o ∈ s.held r, ∃ p ∈ ps, (s.life o).Visible p) :
      Step s { s with pins := Function.update s.pins r ps }
  /-- A reader takes an unfreed object visible at one of its pins. -/
  | acquire (s : St R O) (r : R) (o : O) (hfree : o ∉ s.freed)
      (hvis : ∃ p ∈ s.pins r, (s.life o).Visible p) :
      Step s { s with held := Function.update s.held r (o :: s.held r) }
  /-- A reader lets go of an object. -/
  | release (s : St R O) (r : R) (o : O) :
      Step s { s with held := Function.update s.held r ((s.held r).erase o) }
  /-- A collector run starts at the current generation. -/
  | start (s : St R O) (h : s.phase = .idle) :
      Step s { s with phase := .running s.gen ∅ ∅ }
  /-- The collector marks all pins of one reader in one step. -/
  | scan (s : St R O) (r : R) (S : ℕ) (M : Set ℕ) (Sc : Set R)
      (h : s.phase = .running S M Sc) :
      Step s { s with phase := .running S (M ∪ {p | p ∈ s.pins r}) (insert r Sc) }
  /-- Once every reader is scanned, the garbage is freed. -/
  | finish (s : St R O) (S : ℕ) (M : Set ℕ) (Sc : Set R)
      (h : s.phase = .running S M Sc) (hall : ∀ r, r ∈ Sc) :
      Step s { s with freed := s.freed ∪ {o | Garbage s S M o}, phase := .idle }

/-- The invariant: pins are not in the future, every held object is visible
at a pin of its reader and unfreed, and a running collector has marked, for
each reader it scanned, every pin older than its start. -/
structure Inv (s : St R O) : Prop where
  pins_le : ∀ r p, p ∈ s.pins r → p ≤ s.gen
  covered : ∀ r o, o ∈ s.held r → ∃ p ∈ s.pins r, (s.life o).Visible p
  safe : ∀ r o, o ∈ s.held r → o ∉ s.freed
  running : ∀ S M Sc, s.phase = .running S M Sc →
    S ≤ s.gen ∧ ∀ r ∈ Sc, ∀ p ∈ s.pins r, p ∈ M ∨ S ≤ p

/-- After `pin`, a pin is an earlier pin or the generation pinned. -/
theorem mem_pin {s : St R O} {r r' : R} {p : ℕ}
    (hp : p ∈ Function.update s.pins r (s.pins r ++ [s.gen]) r') : p ∈ s.pins r' ∨ p = s.gen := by
  by_cases he : r' = r
  · subst he
    simpa only [Function.update_self, List.mem_append, List.mem_singleton] using hp
  · exact .inl (by simpa only [Function.update_of_ne he] using hp)

/-- After `repin`, a pin is an earlier pin. -/
theorem mem_repin {s : St R O} {r r' : R} {ps : List ℕ} (hsub : ∀ p ∈ ps, p ∈ s.pins r) {p : ℕ}
    (hp : p ∈ Function.update s.pins r ps r') : p ∈ s.pins r' := by
  by_cases he : r' = r
  · subst he
    exact hsub p (by simpa only [Function.update_self] using hp)
  · simpa only [Function.update_of_ne he] using hp

theorem inv_step {s t : St R O} (hs : Inv s) (h : Step s t) : Inv t := by
  cases h with
  | tick =>
    refine ⟨fun r p hp => Nat.le_succ_of_le (hs.pins_le r p hp), hs.covered, hs.safe, ?_⟩
    intro S M Sc hph
    obtain ⟨hle, hsc⟩ := hs.running S M Sc hph
    exact ⟨Nat.le_succ_of_le hle, hsc⟩
  | alloc o fresh =>
    refine ⟨fun r p hp => Nat.le_succ_of_le (hs.pins_le r p hp), ?_,
      fun r o' ho' hfr => hs.safe r o' ho' hfr.1, ?_⟩
    · intro r o' ho'
      obtain ⟨p, hp, hv⟩ := hs.covered r o' ho'
      have he : o' ≠ o := by
        rintro rfl
        exact fresh r p hp hv
      exact ⟨p, hp, by simpa only [Function.update_of_ne he] using hv⟩
    · intro S M Sc hph
      obtain ⟨hle, hsc⟩ := hs.running S M Sc hph
      exact ⟨Nat.le_succ_of_le hle, hsc⟩
  | erase o _ =>
    refine ⟨fun r p hp => Nat.le_succ_of_le (hs.pins_le r p hp), ?_, hs.safe, ?_⟩
    · intro r o' ho'
      obtain ⟨p, hp, hv⟩ := hs.covered r o' ho'
      refine ⟨p, hp, ?_⟩
      by_cases he : o' = o
      · subst he
        simp only [Function.update_self]
        exact Life.visible_erase hv (hs.pins_le r p hp)
      · simpa only [Function.update_of_ne he] using hv
    · intro S M Sc hph
      obtain ⟨hle, hsc⟩ := hs.running S M Sc hph
      exact ⟨Nat.le_succ_of_le hle, hsc⟩
  | pin r =>
    refine ⟨fun r' p hp => (mem_pin hp).elim (hs.pins_le r' p) Eq.le, ?_, hs.safe, ?_⟩
    · intro r' o ho
      obtain ⟨p, hp, hv⟩ := hs.covered r' o ho
      refine ⟨p, ?_, hv⟩
      by_cases he : r' = r
      · subst he
        simp only [Function.update_self, List.mem_append]
        exact Or.inl hp
      · simpa only [Function.update_of_ne he] using hp
    · intro S M Sc hph
      obtain ⟨hle, hsc⟩ := hs.running S M Sc hph
      exact ⟨hle, fun r' hr' p hp => (mem_pin hp).elim (hsc r' hr' p) fun e => .inr (by omega)⟩
  | repin r ps hsub hcov =>
    refine ⟨fun r' p hp => hs.pins_le r' p (mem_repin hsub hp), ?_, hs.safe, ?_⟩
    · intro r' o ho
      by_cases he : r' = r
      · subst he
        simpa only [Function.update_self] using hcov o ho
      · simpa only [Function.update_of_ne he] using hs.covered r' o ho
    · intro S M Sc hph
      obtain ⟨hle, hsc⟩ := hs.running S M Sc hph
      exact ⟨hle, fun r' hr' p hp => hsc r' hr' p (mem_repin hsub hp)⟩
  | acquire r o hfree hvis =>
    refine ⟨hs.pins_le, ?_, ?_, hs.running⟩
    · intro r' o' ho'
      by_cases he : r' = r
      · subst he
        simp only [Function.update_self, List.mem_cons] at ho'
        rcases ho' with rfl | ho'
        · exact hvis
        · exact hs.covered r' o' ho'
      · simp only [Function.update_of_ne he] at ho'
        exact hs.covered r' o' ho'
    · intro r' o' ho'
      by_cases he : r' = r
      · subst he
        simp only [Function.update_self, List.mem_cons] at ho'
        rcases ho' with rfl | ho'
        · exact hfree
        · exact hs.safe r' o' ho'
      · simp only [Function.update_of_ne he] at ho'
        exact hs.safe r' o' ho'
  | release r o =>
    refine ⟨hs.pins_le, ?_, ?_, hs.running⟩
    · intro r' o' ho'
      by_cases he : r' = r
      · subst he
        simp only [Function.update_self] at ho'
        exact hs.covered r' o' (List.mem_of_mem_erase ho')
      · simp only [Function.update_of_ne he] at ho'
        exact hs.covered r' o' ho'
    · intro r' o' ho'
      by_cases he : r' = r
      · subst he
        simp only [Function.update_self] at ho'
        exact hs.safe r' o' (List.mem_of_mem_erase ho')
      · simp only [Function.update_of_ne he] at ho'
        exact hs.safe r' o' ho'
  | start h =>
    refine ⟨hs.pins_le, hs.covered, hs.safe, ?_⟩
    intro S M Sc hph
    simp only [Phase.running.injEq] at hph
    obtain ⟨rfl, rfl, rfl⟩ := hph
    exact ⟨le_rfl, fun r hr => absurd hr (Set.notMem_empty r)⟩
  | scan r S M Sc h =>
    refine ⟨hs.pins_le, hs.covered, hs.safe, ?_⟩
    intro S' M' Sc' hph
    simp only [Phase.running.injEq] at hph
    obtain ⟨rfl, rfl, rfl⟩ := hph
    obtain ⟨hle, hsc⟩ := hs.running S M Sc h
    refine ⟨hle, ?_⟩
    intro r' hr' p hp
    rcases hr' with rfl | hr'
    · exact Or.inl (Or.inr hp)
    · rcases hsc r' hr' p hp with hm | hS
      · exact Or.inl (Or.inl hm)
      · exact Or.inr hS
  | finish S M Sc h hall =>
    refine ⟨hs.pins_le, hs.covered, ?_, ?_⟩
    · intro r o ho hfr
      rcases hfr with hfr | ⟨⟨d, hd, hdS⟩, hinv⟩
      · exact hs.safe r o ho hfr
      · obtain ⟨p, hp, hv⟩ := hs.covered r o ho
        obtain ⟨_, hsc⟩ := hs.running S M Sc h
        rcases hsc r (hall r) p hp with hm | hS
        · exact hinv p hm hv
        · have := hv.2 d hd
          omega
    · intro S' M' Sc' hph
      cases hph

/-- Reachability under the protocol. -/
abbrev Reach : St R O → St R O → Prop := Relation.ReflTransGen Step

theorem inv_of_reach {s t : St R O} (hs : Inv s) (h : Reach s t) : Inv t := by
  induction h with
  | refl => exact hs
  | tail _ hst ih => exact inv_step ih hst

/-- Safety: from a state satisfying the invariant, no reader ever holds a
freed object. -/
theorem safe_of_reach {s t : St R O} (hs : Inv s) (h : Reach s t) :
    ∀ r o, o ∈ t.held r → o ∉ t.freed :=
  (inv_of_reach hs h).safe

/-- **No step changes what a pinned generation sees**: under the invariant, every step keeps
every object's visibility at every generation a reader pins before it. -/
theorem visible_step {s t : St R O} (hs : Inv s) (h : Step s t) {r : R} {p : ℕ}
    (hp : p ∈ s.pins r) (o : O) : (t.life o).Visible p ↔ (s.life o).Visible p := by
  cases h with
  | alloc o' fresh =>
    by_cases he : o = o'
    · subst he
      have := hs.pins_le r p hp
      simp only [Function.update_self]
      exact ⟨fun hv => absurd (show s.gen + 1 ≤ p from hv.1) (by omega),
        fun hv => absurd hv (fresh r p hp)⟩
    · simp only [Function.update_of_ne he]
  | erase o' alive =>
    by_cases he : o = o'
    · subst he
      simp only [Function.update_self]
      exact Life.visible_erase_iff alive (hs.pins_le r p hp)
    · simp only [Function.update_of_ne he]
  | _ => exact Iff.rfl

/-- **Freed objects are out of sight**: invisible from the current generation on and at every
pinned generation. -/
def Unseen (s : St R O) : Prop :=
  ∀ o ∈ s.freed, ∀ g, (s.gen ≤ g ∨ ∃ r, g ∈ s.pins r) → ¬ (s.life o).Visible g

/-- Under the invariant every step keeps freed objects out of sight. -/
theorem unseen_step {s t : St R O} (hs : Inv s) (hu : Unseen s) (h : Step s t) : Unseen t := by
  have later : ∀ g, s.gen + 1 ≤ g ∨ (∃ r, g ∈ s.pins r) → s.gen ≤ g ∨ ∃ r, g ∈ s.pins r :=
    fun _ => Or.imp_left Nat.le_of_succ_le
  cases h with
  | tick => exact fun o ho g hg => hu o ho g (later g hg)
  | alloc o' _ =>
    intro o ho g hg
    simpa only [Function.update_of_ne (show o ≠ o' from ho.2)] using hu o ho.1 g (later g hg)
  | erase o' alive =>
    intro o ho g hg
    have he : o ≠ o' := fun e => hu o ho (s.gen + (s.life o).born) (.inl (Nat.le_add_right _ _))
      ⟨Nat.le_add_left _ _, fun d hd => by simp [e, alive] at hd⟩
    simpa only [Function.update_of_ne he] using hu o ho g (later g hg)
  | pin r => exact fun o ho g hg => hu o ho g (hg.elim .inl fun ⟨r', hp⟩ =>
      (mem_pin hp).elim (fun hp => .inr ⟨r', hp⟩) fun e => .inl e.ge)
  | repin r ps hsub _ =>
    exact fun o ho g hg => hu o ho g (hg.imp_right fun ⟨r', hp⟩ => ⟨r', mem_repin hsub hp⟩)
  | finish S M Sc h hall =>
    rintro o (ho | ⟨⟨d, hd, hdS⟩, hinv⟩) g hg seen
    · exact hu o ho g hg seen
    have := seen.2 d hd
    obtain ⟨hle, hsc⟩ := hs.running S M Sc h
    rcases hg with hg | ⟨r, hp⟩
    · exact absurd (show s.gen ≤ g from hg) (by omega)
    · exact (hsc r (hall r) g hp).elim (fun hm => hinv g hm seen) fun _ => by omega
  | _ => exact hu

/-- Where nothing is freed, freed objects are out of sight. -/
theorem unseen_init (s : St R O) (h : s.freed = ∅) : Unseen s :=
  fun o ho => (Set.eq_empty_iff_forall_notMem.mp h o ho).elim

/-- **Reachable states keep freed objects out of sight**, from a state satisfying the invariant
whose freed objects are out of sight. `Inv` alone does not give `Unseen`: it says nothing of
freed objects that no reader holds. -/
theorem unseen_reach {s t : St R O} (hs : Inv s) (hu : Unseen s) (h : Reach s t) : Unseen t := by
  induction h with
  | refl => exact hu
  | tail before step ih => exact unseen_step (inv_of_reach hs before) ih step

/-- **A freed object may be allocated again**: in every state reachable as in `unseen_reach`,
each freed object is visible at no pinned generation, which is `alloc`'s premise. -/
theorem freed_reusable {s t : St R O} (hs : Inv s) (hu : Unseen s) (h : Reach s t) :
    ∀ o ∈ t.freed, ∀ r, ∀ p ∈ t.pins r, ¬ (t.life o).Visible p :=
  fun o ho r p hp => unseen_reach hs hu h o ho p (.inr ⟨r, hp⟩)

/-- A state with no holdings and an idle collector satisfies the invariant
when its pins are not in the future. -/
theorem inv_init (s : St R O) (hpins : ∀ r p, p ∈ s.pins r → p ≤ s.gen)
    (hheld : ∀ r, s.held r = []) (hidle : s.phase = .idle) : Inv s := by
  refine ⟨hpins, ?_, ?_, ?_⟩
  · intro r o ho
    simp [hheld r] at ho
  · intro r o ho
    simp [hheld r] at ho
  · intro S M Sc hph
    rw [hidle] at hph
    cases hph

/-! ## Each condition is needed

The counterexamples use one reader and two objects.  `false` is an object
born at generation `0`; `true` is born at generation `1`, after the reader
pinned generation `0`. -/

section Counterexamples

/-- The protocol with extra steps. -/
inductive StepWith {R O : Type} [DecidableEq R] [DecidableEq O]
    (extra : St R O → St R O → Prop) : St R O → St R O → Prop where
  | base {s t : St R O} : Step s t → StepWith extra s t
  | extra {s t : St R O} : extra s t → StepWith extra s t

/-- One reader, two objects. -/
def mk (gen : ℕ) (life : Bool → Life) (freed : Set Bool) (pins : List ℕ) (held : List Bool)
    (phase : Phase Unit) : St Unit Bool :=
  ⟨gen, life, freed, fun _ => pins, fun _ => held, phase⟩

theorem update_unit {β : Type} (f : Unit → β) (v : β) : Function.update f () v = fun _ => v := by
  funext x
  cases x
  simp

theorem step_to {s t t' : St Unit Bool} (h : Step s t) (e : t = t') : Step s t' := e ▸ h

theorem all_unit (r : Unit) : r ∈ (insert () ∅ : Set Unit) := by
  cases r
  exact Or.inl rfl

/-- `false` is born at generation `0`, `true` at generation `1`. -/
def lives : Bool → Life := fun o => if o then ⟨1, none⟩ else ⟨0, none⟩

theorem inv_start (pins : List ℕ) (g : ℕ) (h : ∀ p ∈ pins, p ≤ g) :
    Inv (mk g lives ∅ pins [] .idle) :=
  inv_init _ (fun _ p hp => h p hp) (fun _ => rfl) rfl

/-- Reading at a generation the reader has not pinned, as a frame whose
generation is refreshed without moving the pin. -/
def UnpinnedAcquire (s t : St Unit Bool) : Prop :=
  ∃ r o g, g ≤ s.gen ∧ o ∉ s.freed ∧ (s.life o).Visible g ∧
    t = { s with held := Function.update s.held r (o :: s.held r) }

/-- The reader pins generation `0` and reads `true` at generation `1`; a writer
erases it; a collector run marks only the pin `0` and frees it while the
reader holds it. -/
theorem unpinned_view_unsafe :
    Inv (mk 0 lives ∅ [0] [] .idle) ∧
    ∃ t, Relation.ReflTransGen (StepWith UnpinnedAcquire) (mk 0 lives ∅ [0] [] .idle) t ∧
      true ∈ t.held () ∧ true ∈ t.freed := by
  refine ⟨inv_start [0] 0 (by simp), ?_⟩
  let erased : Bool → Life := Function.update lives true ⟨1, some 2⟩
  let s5 := mk 3 erased ∅ [0] [true] (.running 3 ∅ ∅)
  let M : Set ℕ := ∅ ∪ {p | p ∈ s5.pins ()}
  have h1 : StepWith UnpinnedAcquire (mk 0 lives ∅ [0] [] .idle) (mk 1 lives ∅ [0] [] .idle) :=
    .base (Step.tick _)
  have h2 : StepWith UnpinnedAcquire (mk 1 lives ∅ [0] [] .idle) (mk 1 lives ∅ [0] [true] .idle) :=
    .extra ⟨(), true, 1, le_rfl, by simp [mk],
      ⟨by simp [mk, lives], fun d hd => by simp [mk, lives] at hd⟩,
      by simp [mk, update_unit]⟩
  have h3 : StepWith UnpinnedAcquire (mk 1 lives ∅ [0] [true] .idle) (mk 2 erased ∅ [0] [true] .idle) :=
    .base (step_to (Step.erase _ true (by simp [mk, lives])) (by simp [mk, erased, lives]))
  have h4 : StepWith UnpinnedAcquire (mk 2 erased ∅ [0] [true] .idle) (mk 3 erased ∅ [0] [true] .idle) :=
    .base (Step.tick _)
  have h5 : StepWith UnpinnedAcquire (mk 3 erased ∅ [0] [true] .idle) s5 :=
    .base (Step.start _ rfl)
  have h6 := StepWith.base (extra := UnpinnedAcquire) (Step.scan s5 () 3 ∅ ∅ rfl)
  have h7 := StepWith.base (extra := UnpinnedAcquire)
    (Step.finish { s5 with phase := .running 3 M (insert () ∅) } 3 M (insert () ∅) rfl all_unit)
  refine ⟨_, .tail (.tail (.tail (.tail (.tail (.tail (.single h1) h2) h3) h4) h5) h6) h7, ?_, ?_⟩
  · simp [s5, mk]
  · refine Or.inr ⟨⟨2, by simp [s5, mk, erased], by omega⟩, ?_⟩
    intro m hm hv
    simp [M, s5, mk] at hm
    subst hm
    simp [Life.Visible, s5, mk, erased] at hv

/-- Moving the pin in place to the current generation, without checking what
the reader still holds. -/
def UncheckedRepin (s t : St Unit Bool) : Prop :=
  ∃ r, t = { s with pins := Function.update s.pins r [s.gen] }

/-- The reader holds `false`, found at its pin `0`; a writer erases it; the
reader moves its pin to the current generation, where `false` is invisible;
a collector run frees it while the reader holds it. -/
theorem unchecked_repin_unsafe :
    Inv (mk 0 lives ∅ [0] [] .idle) ∧
    ∃ t, Relation.ReflTransGen (StepWith UncheckedRepin) (mk 0 lives ∅ [0] [] .idle) t ∧
      false ∈ t.held () ∧ false ∈ t.freed := by
  refine ⟨inv_start [0] 0 (by simp), ?_⟩
  let erased : Bool → Life := Function.update lives false ⟨0, some 1⟩
  let s5 := mk 2 erased ∅ [1] [false] (.running 2 ∅ ∅)
  let M : Set ℕ := ∅ ∪ {p | p ∈ s5.pins ()}
  have h1 : StepWith UncheckedRepin (mk 0 lives ∅ [0] [] .idle) (mk 0 lives ∅ [0] [false] .idle) :=
    .base (step_to (Step.acquire _ () false (by simp [mk])
      ⟨0, by simp [mk], by simp [mk, lives], fun d hd => by simp [mk, lives] at hd⟩)
      (by simp [mk, update_unit]))
  have h2 : StepWith UncheckedRepin (mk 0 lives ∅ [0] [false] .idle)
      (mk 1 erased ∅ [0] [false] .idle) :=
    .base (step_to (Step.erase _ false (by simp [mk, lives])) (by simp [mk, erased, lives]))
  have h3 : StepWith UncheckedRepin (mk 1 erased ∅ [0] [false] .idle)
      (mk 1 erased ∅ [1] [false] .idle) :=
    .extra ⟨(), by simp [mk, update_unit]⟩
  have h4 : StepWith UncheckedRepin (mk 1 erased ∅ [1] [false] .idle)
      (mk 2 erased ∅ [1] [false] .idle) :=
    .base (Step.tick _)
  have h5 : StepWith UncheckedRepin (mk 2 erased ∅ [1] [false] .idle) s5 :=
    .base (Step.start _ rfl)
  have h6 := StepWith.base (extra := UncheckedRepin) (Step.scan s5 () 2 ∅ ∅ rfl)
  have h7 := StepWith.base (extra := UncheckedRepin)
    (Step.finish { s5 with phase := .running 2 M (insert () ∅) } 2 M (insert () ∅) rfl all_unit)
  refine ⟨_, .tail (.tail (.tail (.tail (.tail (.tail (.single h1) h2) h3) h4) h5) h6) h7, ?_, ?_⟩
  · simp [s5, mk]
  · refine Or.inr ⟨⟨1, by simp [s5, mk, erased], by omega⟩, ?_⟩
    intro m hm hv
    simp [M, s5, mk] at hm
    subst hm
    simp [Life.Visible, s5, mk, erased] at hv

/-- A collector that reads one reader's pins in two steps: the first pin, and
later the others. -/
def SlotwiseScan (s t : St Unit Bool) : Prop :=
  (∃ r S M Sc p ps, s.phase = .running S M Sc ∧ s.pins r = p :: ps ∧
    t = { s with phase := .running S (M ∪ {p}) Sc }) ∨
  (∃ r S M Sc, s.phase = .running S M Sc ∧
    t = { s with phase := .running S (M ∪ {q | q ∈ (s.pins r).tail}) (insert r Sc) })

/-- The reader pins `0`, pins `1` and holds `true`, found at `1`; a writer
erases it.  The collector reads the first pin, `0`.  The reader then keeps
only its pin `1`, which still covers `true`: a protocol step.  The collector
reads the remaining pins, of which there are none, and frees `true`. -/
theorem slotwise_scan_unsafe :
    Inv (mk 0 lives ∅ [0] [] .idle) ∧
    ∃ t, Relation.ReflTransGen (StepWith SlotwiseScan) (mk 0 lives ∅ [0] [] .idle) t ∧
      true ∈ t.held () ∧ true ∈ t.freed := by
  refine ⟨inv_start [0] 0 (by simp), ?_⟩
  let erased : Bool → Life := Function.update lives true ⟨1, some 2⟩
  let s9 := mk 3 erased ∅ [1] [true] (.running 3 (∅ ∪ {0} ∪ {q | q ∈ ([1] : List ℕ).tail}) (insert () ∅))
  have h1 : StepWith SlotwiseScan (mk 0 lives ∅ [0] [] .idle) (mk 1 lives ∅ [0] [] .idle) :=
    .base (Step.tick _)
  have h2 : StepWith SlotwiseScan (mk 1 lives ∅ [0] [] .idle) (mk 1 lives ∅ [0, 1] [] .idle) :=
    .base (step_to (Step.pin _ ()) (by simp [mk, update_unit]))
  have h3 : StepWith SlotwiseScan (mk 1 lives ∅ [0, 1] [] .idle) (mk 1 lives ∅ [0, 1] [true] .idle) :=
    .base (step_to (Step.acquire _ () true (by simp [mk])
      ⟨1, by simp [mk], by simp [mk, lives], fun d hd => by simp [mk, lives] at hd⟩)
      (by simp [mk, update_unit]))
  have h4 : StepWith SlotwiseScan (mk 1 lives ∅ [0, 1] [true] .idle)
      (mk 2 erased ∅ [0, 1] [true] .idle) :=
    .base (step_to (Step.erase _ true (by simp [mk, lives])) (by simp [mk, erased, lives]))
  have h5 : StepWith SlotwiseScan (mk 2 erased ∅ [0, 1] [true] .idle)
      (mk 3 erased ∅ [0, 1] [true] .idle) :=
    .base (Step.tick _)
  have h6 : StepWith SlotwiseScan (mk 3 erased ∅ [0, 1] [true] .idle)
      (mk 3 erased ∅ [0, 1] [true] (.running 3 ∅ ∅)) :=
    .base (Step.start _ rfl)
  have h7 : StepWith SlotwiseScan (mk 3 erased ∅ [0, 1] [true] (.running 3 ∅ ∅))
      (mk 3 erased ∅ [0, 1] [true] (.running 3 (∅ ∪ {0}) ∅)) :=
    .extra (Or.inl ⟨(), 3, ∅, ∅, 0, [1], rfl, rfl, by simp [mk]⟩)
  have h8 : StepWith SlotwiseScan (mk 3 erased ∅ [0, 1] [true] (.running 3 (∅ ∪ {0}) ∅))
      (mk 3 erased ∅ [1] [true] (.running 3 (∅ ∪ {0}) ∅)) :=
    .base (step_to (Step.repin _ () [1] (by simp [mk])
      (by
        intro o ho
        simp [mk] at ho
        subst ho
        exact ⟨1, by simp, by simp [mk, erased], fun d hd => by simp [mk, erased] at hd; omega⟩))
      (by simp [mk, update_unit]))
  have h9 : StepWith SlotwiseScan (mk 3 erased ∅ [1] [true] (.running 3 (∅ ∪ {0}) ∅)) s9 :=
    .extra (Or.inr ⟨(), 3, ∅ ∪ {0}, ∅, rfl, by simp [s9, mk]⟩)
  have h10 := StepWith.base (extra := SlotwiseScan)
    (Step.finish s9 3 (∅ ∪ {0} ∪ {q | q ∈ ([1] : List ℕ).tail}) (insert () ∅) rfl all_unit)
  refine ⟨_, .tail (.tail (.tail (.tail (.tail (.tail (.tail (.tail (.tail (.single h1) h2) h3)
    h4) h5) h6) h7) h8) h9) h10, ?_, ?_⟩
  · simp [s9, mk]
  · refine Or.inr ⟨⟨2, by simp [s9, mk, erased], by omega⟩, ?_⟩
    intro m hm hv
    simp at hm
    subst hm
    simp [Life.Visible, s9, mk, erased] at hv

/-- Allocating an object without checking that no reader holds it. -/
def HeldAlloc (s t : St Unit Bool) : Prop :=
  ∃ o, t = { s with gen := s.gen + 1, life := Function.update s.life o ⟨s.gen + 1, none⟩ }

/-- The reader pins `0` and holds `false`, found there; a writer allocates `false` again at
generation `1` and erases it; a collector run marks the pin `0`, where the new `false` is
invisible, and frees it while the reader holds it. -/
theorem held_alloc_unsafe :
    Inv (mk 0 lives ∅ [0] [] .idle) ∧
    ∃ t, Relation.ReflTransGen (StepWith HeldAlloc) (mk 0 lives ∅ [0] [] .idle) t ∧
      false ∈ t.held () ∧ false ∈ t.freed := by
  refine ⟨inv_start [0] 0 (by simp), ?_⟩
  let again : Bool → Life := Function.update lives false ⟨1, none⟩
  let erased : Bool → Life := Function.update lives false ⟨1, some 2⟩
  let s4 := mk 2 erased ∅ [0] [false] (.running 2 ∅ ∅)
  let M : Set ℕ := ∅ ∪ {p | p ∈ s4.pins ()}
  have h1 : StepWith HeldAlloc (mk 0 lives ∅ [0] [] .idle) (mk 0 lives ∅ [0] [false] .idle) :=
    .base (step_to (Step.acquire _ () false (by simp [mk])
      ⟨0, by simp [mk], by simp [mk, lives], fun d hd => by simp [mk, lives] at hd⟩)
      (by simp [mk, update_unit]))
  have h2 : StepWith HeldAlloc (mk 0 lives ∅ [0] [false] .idle) (mk 1 again ∅ [0] [false] .idle) :=
    .extra ⟨false, by simp [mk, again]⟩
  have h3 : StepWith HeldAlloc (mk 1 again ∅ [0] [false] .idle) (mk 2 erased ∅ [0] [false] .idle) :=
    .base (step_to (Step.erase _ false (by simp [mk, again])) (by simp [mk, again, erased]))
  have h4 : StepWith HeldAlloc (mk 2 erased ∅ [0] [false] .idle) s4 := .base (Step.start _ rfl)
  have h5 := StepWith.base (extra := HeldAlloc) (Step.scan s4 () 2 ∅ ∅ rfl)
  have h6 := StepWith.base (extra := HeldAlloc)
    (Step.finish { s4 with phase := .running 2 M (insert () ∅) } 2 M (insert () ∅) rfl all_unit)
  refine ⟨_, .tail (.tail (.tail (.tail (.tail (.single h1) h2) h3) h4) h5) h6, ?_, ?_⟩
  · simp [s4, mk]
  · exact Or.inr ⟨⟨2, by simp [s4, mk, erased], le_rfl⟩, fun m hm hv => by
      simp [M, s4, mk] at hm; subst hm; simp [Life.Visible, s4, mk, erased] at hv⟩

/-- Allocating an object that no reader holds, without checking the pinned generations. -/
def UnheldAlloc (s t : St Unit Bool) : Prop :=
  ∃ o, (∀ r, o ∉ s.held r) ∧
    t = { s with gen := s.gen + 1, life := Function.update s.life o ⟨s.gen + 1, none⟩ }

/-- The reader pins `0`, where `false` is visible, and holds nothing; a writer allocates `false`
again at generation `1`; the reader's pin `0` no longer sees it. -/
theorem alloc_rebirths_visible :
    Inv (mk 0 lives ∅ [0] [] .idle) ∧ (lives false).Visible 0 ∧
    ∃ t, StepWith UnheldAlloc (mk 0 lives ∅ [0] [] .idle) t ∧ 0 ∈ t.pins () ∧
      ¬ (t.life false).Visible 0 :=
  ⟨inv_start [0] 0 (by simp), by simp [lives, Life.Visible], _,
    .extra ⟨false, fun _ held => by simp [mk] at held, rfl⟩, by simp [mk],
    fun seen => by simp [Life.Visible, mk] at seen⟩

/-- `false` is born at generation `0`; `true` is not allocated yet, and visible nowhere. -/
def unallocated : Bool → Life := fun o => if o then ⟨0, some 0⟩ else ⟨0, none⟩

/-- Allocating an object visible at no pinned generation, but leaving it freed. -/
def FreedAlloc (s t : St Unit Bool) : Prop :=
  ∃ o, (∀ r, ∀ p ∈ s.pins r, ¬ (s.life o).Visible p) ∧
    t = { s with gen := s.gen + 1, life := Function.update s.life o ⟨s.gen + 1, none⟩ }

/-- A collector run frees `true`, which is not allocated yet; a writer allocates it, leaving it
freed; the reader pins the new generation, which sees `true`, and yet no reader may take it. -/
theorem born_freed :
    Inv (mk 0 unallocated ∅ [0] [] .idle) ∧
    ∃ t, Relation.ReflTransGen (StepWith FreedAlloc) (mk 0 unallocated ∅ [0] [] .idle) t ∧
      t.gen ∈ t.pins () ∧ (t.life true).Visible t.gen ∧ true ∈ t.freed := by
  refine ⟨inv_init _ (fun _ p hp => by simp only [mk, List.mem_singleton] at hp ⊢; omega)
    (fun _ => rfl) rfl, ?_⟩
  let s1 := mk 0 unallocated ∅ [0] [] (.running 0 ∅ ∅)
  let M : Set ℕ := ∅ ∪ {p | p ∈ s1.pins ()}
  let s2 := { s1 with phase := .running 0 M (insert () ∅) }
  let F : Set Bool := s2.freed ∪ {o | Garbage s2 0 M o}
  let L := Function.update unallocated true ⟨1, none⟩
  have h1 : StepWith FreedAlloc (mk 0 unallocated ∅ [0] [] .idle) s1 := .base (Step.start _ rfl)
  have h2 := StepWith.base (extra := FreedAlloc) (Step.scan s1 () 0 ∅ ∅ rfl)
  have h3 := StepWith.base (extra := FreedAlloc) (Step.finish s2 0 M (insert () ∅) rfl all_unit)
  have h4 : StepWith FreedAlloc { s2 with freed := F, phase := .idle } (mk 1 L F [0] [] .idle) :=
    .extra ⟨true, fun _ p _ seen => Nat.not_lt_zero p (seen.2 0 rfl), rfl⟩
  have h5 : StepWith FreedAlloc (mk 1 L F [0] [] .idle) (mk 1 L F [0, 1] [] .idle) :=
    .base (step_to (Step.pin _ ()) (by simp [mk, update_unit]))
  exact ⟨_, .tail (.tail (.tail (.tail (.single h1) h2) h3) h4) h5, by simp [mk], by decide,
    Or.inr ⟨⟨0, rfl, le_rfl⟩, fun m _ seen => Nat.not_lt_zero m (seen.2 0 rfl)⟩⟩

/-- `false` erased at generation `1`. -/
def erasedFalse : Bool → Life := Function.update lives false ⟨0, some 1⟩

/-- While the reader pins `0`, which sees `false`, `alloc` may not take `false`. -/
theorem not_reusable_pinned :
    ¬ ∀ r, ∀ p ∈ (mk 1 erasedFalse ∅ [0, 1] [] .idle).pins r, ¬ (erasedFalse false).Visible p :=
  fun fresh => fresh () 0 (by decide) (by decide)

/-- **A freed object is allocated again and taken**, the positive twin of `not_reusable_pinned`:
the reader keeps only its pin `1`, and a collector run frees `false`; `freed_reusable` gives
`alloc`'s premise at that pin; the reader pins `2` and takes `false`. -/
theorem freed_reused : ∃ u t, Reach (mk 1 erasedFalse ∅ [0, 1] [] .idle) u ∧ false ∈ u.freed ∧
    Reach u t ∧ false ∈ t.held () := by
  let s := mk 1 erasedFalse ∅ [1] [] .idle
  let M : Set ℕ := ∅ ∪ {p | p ∈ s.pins ()}
  let u := { s with freed := ∅ ∪ {o | Garbage s 1 M o} }
  have toU : Reach (mk 1 erasedFalse ∅ [0, 1] [] .idle) u :=
    .tail (.tail (.tail (.single (step_to (t' := s) (.repin _ () [1] (by simp [mk]) (by simp [mk]))
      (by simp [s, mk, update_unit]))) (.start _ rfl)) (.scan _ () 1 ∅ ∅ rfl))
      (.finish _ 1 M _ rfl all_unit)
  have freed : false ∈ u.freed := Or.inr ⟨⟨1, rfl, le_rfl⟩, fun m hm seen => by
    simp [M, s, mk] at hm; exact lt_irrefl 1 (hm ▸ seen.2 1 rfl)⟩
  exact ⟨u, _, toU, freed, .tail (.tail (.single (.alloc u false (freed_reusable (inv_init _
    (fun _ p hp => by simp [mk] at hp ⊢; omega) (fun _ => rfl) rfl) (unseen_init _ rfl) toU false
      freed))) (.pin _ ())) (.acquire _ () false (fun h => h.2 rfl) ⟨2, by decide⟩), by decide⟩

end Counterexamples

end Mettapedia.Machines.GracePeriodPins

/-! ## Stores

A store keeps objects in order, each an identity with a payload, together with the protocol's
state, whose lives say at which generations each object is visible. Identities come from a
counter of their own, apart from the generations: an object is born at the generation that
inserts it, whatever its identity. Inserting a payload at either end, under an identity not yet
given out and so visible at no generation, is an `alloc` step (`Store.insert_step`). Erasing an
object by its identity is an `erase` step if the object is alive, and changes nothing otherwise
(`Store.erase_step`, `Store.edit_reach`). Reclaiming is a `finish` step (`Store.reclaim_step`).
From the empty store every reachable state satisfies the invariant (`Store.inv_reach`) and keeps
freed objects out of sight (`Store.unseen_reach`).

* Every sequence of insertions and erasures leaves the objects visible at every generation
  reached so far as they were (`Store.entries_edits`, from `Store.entries_insert_old` and
  `Store.entries_erase_old`). At the new generation an insertion adds its object at its end and
  an erasure removes its object (`Store.entries_insert`, `Store.entries_erase`).
* Reclaiming keeps the objects visible at every marked generation and at every generation from
  the run's start on (`Store.entries_reclaim`), hence at every pin once the run has scanned every
  reader (`Store.entries_finish`). Freeing an object visible at a generation changes the read
  there (`Store.read_reclaim_ne`).
* While a reader keeps a generation pinned, every sequence of insertions, erasures, steps of the
  readers and the collector, and finished runs keeps the objects visible there
  (`Store.entries_moves`); every move is a sequence of protocol steps (`Store.moves_reach`,
  `Store.moves_path_reach`).
-/

namespace Mettapedia.Machines.GracePeriodPins

/-- **A store**: objects in order, each an identity with a payload; the next identity to give
out; and the protocol's state. -/
structure Store (R P : Type) where
  objects : List (ℕ × P)
  next : ℕ
  grace : St R ℕ

namespace Store

variable {R P : Type} {s : Store R P}

/-- The empty store: no object, and no life visible at any generation. -/
def empty : Store R P := ⟨[], 0, ⟨0, fun _ => ⟨0, some 0⟩, ∅, fun _ => [], fun _ => [], .idle⟩⟩

/-- The objects visible at generation `g`, in order. -/
def entries (s : Store R P) (g : ℕ) : List (ℕ × P) :=
  s.objects.filter fun c => decide ((s.grace.life c.1).Visible g)

/-- **The read at generation `g`**: the payloads visible there, in order. -/
def read (s : Store R P) (g : ℕ) : List P := (s.entries g).map Prod.snd

/-- **Inserting** a payload under the next identity, first or last, born at the next generation;
the identity is no longer freed. -/
def insert (s : Store R P) (first : Bool) (x : P) : Store R P :=
  ⟨bif first then (s.next, x) :: s.objects else s.objects ++ [(s.next, x)], s.next + 1,
    { s.grace with gen := s.grace.gen + 1,
                   life := Function.update s.grace.life s.next ⟨s.grace.gen + 1, none⟩,
                   freed := s.grace.freed \ {s.next} }⟩

/-- **Erasing** the object with identity `o`: if it is alive, it dies at the next generation;
otherwise nothing changes. -/
def erase (s : Store R P) (o : ℕ) : Store R P :=
  if (s.grace.life o).died = none then
    ⟨s.objects, s.next,
      { s.grace with
        gen := s.grace.gen + 1
        life := Function.update s.grace.life o ⟨(s.grace.life o).born, some (s.grace.gen + 1)⟩ }⟩
  else s

/-- **Reclaiming**: a collector run that started at `start` and marked `marks` frees its garbage,
and the store drops the freed objects. -/
noncomputable def reclaim (s : Store R P) (start : ℕ) (marks : Set ℕ) : Store R P := by
  classical
  exact ⟨s.objects.filter fun c => !decide (Garbage s.grace start marks c.1), s.next,
    { s.grace with freed := s.grace.freed ∪ {o | Garbage s.grace start marks o}, phase := .idle }⟩

/-- A well-formed store: identities given out and distinct; from the current generation on, an
object is visible exactly while it is not erased; and no identity not yet given out is visible
anywhere. -/
structure WF (s : Store R P) : Prop where
  given : ∀ c ∈ s.objects, c.1 < s.next
  settled : ∀ c ∈ s.objects, ∀ g, s.grace.gen ≤ g →
    ((s.grace.life c.1).Visible g ↔ (s.grace.life c.1).died = none)
  unborn : ∀ o, s.next ≤ o → ∀ g, ¬ (s.grace.life o).Visible g
  nodup : (s.objects.map Prod.fst).Nodup

theorem WF.empty : (empty : Store R P).WF :=
  ⟨(fun _ mem => by cases mem), (fun _ mem => by cases mem),
    fun _ _ _ seen => Nat.not_lt_zero _ (seen.2 0 rfl), List.nodup_nil⟩

theorem WF.insert (wf : s.WF) (first : Bool) (x : P) : (s.insert first x).WF := by
  have old : ∀ c ∈ s.objects, c.1 ≠ s.next := fun c mem => (wf.given c mem).ne
  have mem_iff : ∀ c, c ∈ (s.insert first x).objects ↔ c = (s.next, x) ∨ c ∈ s.objects := by
    intro c
    cases first <;> simp [Store.insert, or_comm]
  have front : (((s.next, x) :: s.objects).map Prod.fst).Nodup :=
    List.nodup_cons.mpr ⟨fun mem => by
      obtain ⟨c, mem, same⟩ := List.mem_map.mp mem
      exact old c mem same, wf.nodup⟩
  refine ⟨fun c mem => ?_, fun c mem g later => ?_, fun o later g seen => ?_, ?_⟩
  · rcases (mem_iff c).mp mem with rfl | mem
    · exact Nat.lt_succ_self _
    · exact (wf.given c mem).trans (Nat.lt_succ_self _)
  · simp only [Store.insert] at later ⊢
    rcases (mem_iff c).mp mem with rfl | mem
    · simpa [Life.Visible] using later
    · rw [Function.update_of_ne (old c mem)]
      exact wf.settled c mem g (Nat.le_of_succ_le later)
  · simp only [Store.insert] at later seen
    rw [Function.update_of_ne (show o ≠ s.next by omega)] at seen
    exact wf.unborn o (by omega) g seen
  · cases first
    · exact ((List.perm_append_singleton _ _).map Prod.fst).nodup_iff.mpr front
    · exact front

theorem WF.erase (wf : s.WF) {o : ℕ} (alive : (s.grace.life o).died = none) :
    (s.erase o).WF := by
  have given : o < s.next := Nat.lt_of_not_le fun far =>
    wf.unborn o far (s.grace.life o).born ⟨le_rfl, fun d h => by simp [alive] at h⟩
  rw [Store.erase, ite_eq_left alive]
  refine ⟨wf.given, fun c mem g later => ?_, fun o' later g seen => ?_, wf.nodup⟩
  · dsimp only at later ⊢
    by_cases same : c.1 = o
    · rw [same, Function.update_self]
      simp only [Life.Visible, Option.some.injEq, forall_eq', reduceCtorEq, iff_false, not_and,
        not_lt]
      omega
    · rw [Function.update_of_ne same]
      exact wf.settled c mem g (Nat.le_of_succ_le later)
  · dsimp only at later seen
    rw [Function.update_of_ne (show o' ≠ o by omega)] at seen
    exact wf.unborn o' later g seen

theorem WF.reclaim (wf : s.WF) (start : ℕ) (marks : Set ℕ) : (s.reclaim start marks).WF := by
  classical
  exact ⟨fun c mem => wf.given c (List.mem_filter.mp mem).1,
    fun c mem => wf.settled c (List.mem_filter.mp mem).1, wf.unborn,
    wf.nodup.sublist (List.filter_sublist.map Prod.fst)⟩

/-- **Reachable stores keep the invariant**: every state the protocol reaches from the empty
store's satisfies `Inv`. -/
theorem inv_reach [DecidableEq R] (reach : Reach (empty : Store R P).grace s.grace) :
    Inv s.grace :=
  inv_of_reach (inv_init _ (fun _ _ mem => by cases mem) (fun _ => rfl) rfl) reach

/-- **Reachable stores keep freed objects out of sight**, as the empty store frees nothing. -/
theorem unseen_reach [DecidableEq R] (reach : Reach (empty : Store R P).grace s.grace) :
    Unseen s.grace :=
  GracePeriodPins.unseen_reach (inv_init _ (fun _ _ mem => by cases mem) (fun _ => rfl) rfl)
    (unseen_init _ rfl) reach

/-- **Inserting is an `alloc` step**: an identity not yet given out is visible at no generation,
pinned or not. -/
theorem insert_step [DecidableEq R] (wf : s.WF) (first : Bool) (x : P) :
    Step s.grace (s.insert first x).grace :=
  .alloc s.grace s.next fun _ p _ seen => wf.unborn s.next le_rfl p seen

/-- **Erasing a live object is an `erase` step.** -/
theorem erase_step [DecidableEq R] {o : ℕ} (alive : (s.grace.life o).died = none) :
    Step s.grace (s.erase o).grace := by
  rw [Store.erase, ite_eq_left alive]
  exact .erase s.grace o alive

/-- **Reclaiming at the end of a run that has scanned every reader is its `finish` step.** -/
theorem reclaim_step [DecidableEq R] {start : ℕ} {marks : Set ℕ} {scanned : Set R}
    (running : s.grace.phase = .running start marks scanned) (all : ∀ r, r ∈ scanned) :
    Step s.grace (s.reclaim start marks).grace :=
  .finish s.grace start marks scanned running all

/-- **An insertion leaves the objects visible at every generation reached so far.** -/
theorem entries_insert_old (wf : s.WF) (first : Bool) (x : P) {g : ℕ} (le : g ≤ s.grace.gen) :
    (s.insert first x).entries g = s.entries g := by
  have old : s.objects.filter (fun c => decide (((s.insert first x).grace.life c.1).Visible g)) =
      s.entries g := List.filter_congr fun c mem => by
    rw [show (s.insert first x).grace.life c.1 = s.grace.life c.1 from
      Function.update_of_ne (wf.given c mem).ne _ _]
  have unseen : ¬ ((s.insert first x).grace.life s.next).Visible g := fun seen => by
    rw [show (s.insert first x).grace.life s.next = ⟨s.grace.gen + 1, none⟩ from
      Function.update_self _ _ _] at seen
    have : s.grace.gen + 1 ≤ g := seen.1
    omega
  cases first
  · show (s.objects ++ [(s.next, x)]).filter _ = _
    rw [List.filter_append, old]
    simp [unseen]
  · show ((s.next, x) :: s.objects).filter _ = _
    rw [List.filter_cons, old]
    simp [unseen]

/-- **At the new generation an insertion adds its object at its end.** -/
theorem entries_insert (wf : s.WF) (first : Bool) (x : P) :
    (s.insert first x).entries (s.grace.gen + 1) =
      bif first then (s.next, x) :: s.entries s.grace.gen
      else s.entries s.grace.gen ++ [(s.next, x)] := by
  have old : s.objects.filter (fun c =>
      decide (((s.insert first x).grace.life c.1).Visible (s.grace.gen + 1))) =
      s.entries s.grace.gen := List.filter_congr fun c mem => by
    rw [show (s.insert first x).grace.life c.1 = s.grace.life c.1 from
      Function.update_of_ne (wf.given c mem).ne _ _, decide_eq_decide,
      wf.settled c mem _ (Nat.le_succ _), wf.settled c mem _ le_rfl]
  have seen : ((s.insert first x).grace.life s.next).Visible (s.grace.gen + 1) := by
    rw [show (s.insert first x).grace.life s.next = ⟨s.grace.gen + 1, none⟩ from
      Function.update_self _ _ _]
    exact ⟨le_rfl, fun _ none => by cases none⟩
  cases first
  · show (s.objects ++ [(s.next, x)]).filter _ = _
    rw [List.filter_append, old]
    simp [seen]
  · show ((s.next, x) :: s.objects).filter _ = _
    rw [List.filter_cons, old]
    simp [seen]

/-- **Erasing a live object leaves the objects visible at every generation reached so far.** -/
theorem entries_erase_old {o : ℕ} (alive : (s.grace.life o).died = none) {g : ℕ}
    (le : g ≤ s.grace.gen) : (s.erase o).entries g = s.entries g := by
  rw [Store.erase, ite_eq_left alive]
  exact List.filter_congr fun c _ => decide_eq_decide.mpr (by
    by_cases same : c.1 = o
    · rw [same]
      simp only [Function.update_self]
      exact Life.visible_erase_iff alive le
    · simp only [Function.update_of_ne same])

/-- **At the new generation an erasure removes its object.** -/
theorem entries_erase (wf : s.WF) {o : ℕ} (alive : (s.grace.life o).died = none) :
    (s.erase o).entries (s.grace.gen + 1) = (s.entries s.grace.gen).filter fun c => c.1 ≠ o := by
  rw [Store.erase, ite_eq_left alive, entries, entries, List.filter_filter]
  refine List.filter_congr fun c mem => ?_
  by_cases same : c.1 = o
  · have gone : ¬ (⟨(s.grace.life o).born, some (s.grace.gen + 1)⟩ : Life).Visible
        (s.grace.gen + 1) := fun seen => lt_irrefl _ (seen.2 _ rfl)
    simp [same, gone]
  · have kept : (s.grace.life c.1).Visible (s.grace.gen + 1) ↔
        (s.grace.life c.1).Visible s.grace.gen := by
      rw [wf.settled c mem _ (Nat.le_succ _), wf.settled c mem _ le_rfl]
    simp [kept, same]

/-- **Edits**: inserting a payload at either end, and erasing an identity. -/
inductive Edit : Store R P → Store R P → Prop
  | insert (s : Store R P) (first : Bool) (x : P) : Edit s (s.insert first x)
  | erase (s : Store R P) (o : ℕ) : Edit s (s.erase o)

/-- **Edits are protocol steps**: an insertion is an `alloc` step, erasing a live object an
`erase` step, and erasing anything else no step at all. -/
theorem edit_reach [DecidableEq R] (wf : s.WF) {t : Store R P} (edit : Edit s t) :
    Reach s.grace t.grace := by
  cases edit with
  | insert first x => exact .single (insert_step wf first x)
  | erase o =>
      by_cases alive : (s.grace.life o).died = none
      · exact .single (erase_step alive)
      · simp only [Store.erase, ite_eq_right alive]; exact .refl

/-- Edits change no pins. -/
theorem Edit.pins {t : Store R P} (edit : Edit s t) : t.grace.pins = s.grace.pins := by
  cases edit with
  | insert => rfl
  | erase o => unfold Store.erase; split <;> rfl

/-- **Every sequence of insertions and erasures keeps the objects visible at every generation
reached so far**, and the store well formed. -/
theorem entries_edits {t : Store R P} (wf : s.WF) (edits : Relation.ReflTransGen Edit s t) :
    t.WF ∧ s.grace.gen ≤ t.grace.gen ∧ ∀ g ≤ s.grace.gen, t.entries g = s.entries g := by
  induction edits with
  | refl => exact ⟨wf, le_rfl, fun _ _ => rfl⟩
  | @tail b _ _ last ih =>
      obtain ⟨wf', le', same⟩ := ih
      cases last with
      | insert first x =>
          exact ⟨wf'.insert first x, le'.trans (Nat.le_succ _), fun g le =>
            (entries_insert_old wf' first x (le.trans le')).trans (same g le)⟩
      | erase o =>
          by_cases alive : (b.grace.life o).died = none
          · refine ⟨wf'.erase alive, le'.trans ?_, fun g le =>
              (entries_erase_old alive (le.trans le')).trans (same g le)⟩
            rw [Store.erase, ite_eq_left alive]
            exact Nat.le_succ _
          · rw [Store.erase, ite_eq_right alive]
            exact ⟨wf', le', same⟩

/-- **Reclaiming keeps every protected read**: freeing the garbage of a run that started at
`start` and marked `marks` keeps the objects visible at every marked generation and at every
generation from the start on. -/
theorem entries_reclaim (s : Store R P) {start g : ℕ} {marks : Set ℕ}
    (protects : g ∈ marks ∨ start ≤ g) : (s.reclaim start marks).entries g = s.entries g := by
  classical
  show (s.objects.filter fun c => !decide (Garbage s.grace start marks c.1)).filter
      (fun c => decide ((s.grace.life c.1).Visible g)) = s.objects.filter _
  rw [List.filter_filter]
  refine List.filter_congr fun c _ => ?_
  by_cases seen : (s.grace.life c.1).Visible g
  · have kept : ¬ Garbage s.grace start marks c.1 := by
      rintro ⟨⟨d, died, early⟩, unmarked⟩
      rcases protects with marked | late
      · exact unmarked g marked seen
      · have := seen.2 d died
        omega
    simp [seen, kept]
  · simp [seen]

/-- **Only an object invisible at `g` can go without changing the read at `g`**: freeing an
object visible at `g` changes it. -/
theorem read_reclaim_ne {start g : ℕ} {marks : Set ℕ} {c : ℕ × P} (mem : c ∈ s.objects)
    (seen : (s.grace.life c.1).Visible g) (garbage : Garbage s.grace start marks c.1) :
    (s.reclaim start marks).read g ≠ s.read g := by
  classical
  intro same
  let visible : ℕ × P → Bool := fun d => decide ((s.grace.life d.1).Visible g)
  let kept : ℕ × P → Bool := fun d => !decide (Garbage s.grace start marks d.1)
  have lengths := congrArg List.length (show ((s.objects.filter kept).filter visible).map
      Prod.snd = (s.objects.filter visible).map Prod.snd from same)
  rw [List.length_map, List.length_map] at lengths
  have swap : (s.objects.filter kept).filter visible = (s.objects.filter visible).filter kept := by
    rw [List.filter_filter, List.filter_filter]
    exact List.filter_congr fun d _ => Bool.and_comm _ _
  have shorter : ((s.objects.filter visible).filter kept).length <
      (s.objects.filter visible).length :=
    List.length_filter_lt_length_iff_exists.mpr
      ⟨c, List.mem_filter.mpr ⟨mem, decide_eq_true seen⟩, by simp [kept, garbage]⟩
  rw [swap] at lengths
  omega

/-- **A finished run keeps the objects visible at every pin**: under the invariant, a run that
has scanned every reader has marked each pin older than its start. -/
theorem entries_finish [DecidableEq R] (inv : Inv s.grace) {start : ℕ} {marks : Set ℕ}
    {scanned : Set R} (running : s.grace.phase = .running start marks scanned)
    (all : ∀ r, r ∈ scanned) (r : R) {g : ℕ} (pin : g ∈ s.grace.pins r) :
    (s.reclaim start marks).entries g = s.entries g :=
  s.entries_reclaim ((inv.running start marks scanned running).2 r (all r) g pin)

/-- **A store's moves while reader `r` keeps generation `g` pinned**: an edit; a step of the
readers or the collector that changes only pins, holdings and the collector's phase, after which
`r` still pins `g`; and reclaiming at the end of a run that has scanned every reader. -/
inductive Moves [DecidableEq R] (r : R) (g : ℕ) : Store R P → Store R P → Prop
  | edit {s t : Store R P} (edit : Edit s t) : Moves r g s t
  | step (s : Store R P) (pins : R → List ℕ) (held : R → List ℕ) (phase : Phase R)
      (step : Step s.grace { s.grace with pins, held, phase }) (kept : g ∈ pins r) :
      Moves r g s { s with grace := { s.grace with pins, held, phase } }
  | reclaim (s : Store R P) (start : ℕ) (marks : Set ℕ) (scanned : Set R)
      (running : s.grace.phase = .running start marks scanned) (all : ∀ r, r ∈ scanned) :
      Moves r g s (s.reclaim start marks)

/-- **Reads at a pinned generation survive every move**: from a well-formed store satisfying
the invariant, in which reader `r` pins `g`, moves that keep `g` pinned keep the invariant and
the objects visible at `g`. -/
theorem entries_moves [DecidableEq R] {r : R} {g : ℕ} {t : Store R P} (inv : Inv s.grace)
    (wf : s.WF) (pin : g ∈ s.grace.pins r) (moves : Relation.ReflTransGen (Moves r g) s t) :
    Inv t.grace ∧ t.WF ∧ g ∈ t.grace.pins r ∧ t.entries g = s.entries g := by
  induction moves with
  | refl => exact ⟨inv, wf, pin, rfl⟩
  | tail _ last ih =>
      obtain ⟨inv', wf', pin', same⟩ := ih
      have le := inv'.pins_le r g pin'
      cases last with
      | edit e =>
          have kept := entries_edits wf' (.single e)
          exact ⟨inv_of_reach inv' (edit_reach wf' e), kept.1, by rw [e.pins]; exact pin',
            (kept.2.2 g le).trans same⟩
      | step pins held phase step kept =>
          exact ⟨inv_step inv' step, ⟨wf'.given, wf'.settled, wf'.unborn, wf'.nodup⟩, kept, same⟩
      | reclaim start marks scanned running all =>
          exact ⟨inv_step inv' (reclaim_step running all), wf'.reclaim start marks, pin',
            (entries_finish inv' running all r pin').trans same⟩

/-- **Every move is a sequence of protocol steps.** -/
theorem moves_reach [DecidableEq R] {r : R} {g : ℕ} {t : Store R P} (wf : s.WF)
    (move : Moves r g s t) : Reach s.grace t.grace := by
  cases move with
  | edit e => exact edit_reach wf e
  | step _ _ _ step _ => exact .single step
  | reclaim _ _ _ running all => exact .single (reclaim_step running all)

theorem moves_path_reach [DecidableEq R] {r : R} {g : ℕ} {t : Store R P} (inv : Inv s.grace)
    (wf : s.WF) (pin : g ∈ s.grace.pins r) (path : Relation.ReflTransGen (Moves r g) s t) :
    Reach s.grace t.grace := by
  induction path with
  | refl => exact .refl
  | tail before last ih => exact ih.trans (moves_reach (entries_moves inv wf pin before).2.1 last)

/-- `7` stored under identity `0` at generation `1`, which the reader then pins. -/
def sevenPinned : Store Unit ℕ :=
  let s := (empty : Store Unit ℕ).insert false 7
  { s with grace := { s.grace with
    pins := Function.update s.grace.pins () (s.grace.pins () ++ [s.grace.gen]) } }

/-- **An object inserted after a finished reclamation is taken and held.** In `sevenPinned`, a
finished run frees identity `1`, never given out; inserting `8` gives it out and takes it out of
the freed identities; the reader pins generation `2` and takes it. Every step is a move that keeps
generation `1` pinned, and freed objects stay out of sight. -/
theorem reclaimed_then_held : ∃ u t : Store Unit ℕ,
    Relation.ReflTransGen (Moves () 1) sevenPinned u ∧ (1 : ℕ) ∈ u.grace.freed ∧
      Relation.ReflTransGen (Moves () 1) u t ∧ (1 : ℕ) ∈ t.grace.held () ∧ Inv t.grace ∧ t.WF ∧
      Unseen t.grace ∧ t.entries 1 = [(0, 7)] ∧ t.read 2 = [7, 8] := by
  have wf₀ := WF.insert (WF.empty (R := Unit) (P := ℕ)) false 7
  have wf : sevenPinned.WF := ⟨wf₀.given, wf₀.settled, wf₀.unborn, wf₀.nodup⟩
  have reach : Reach (empty : Store Unit ℕ).grace sevenPinned.grace :=
    .tail (.single (insert_step WF.empty false 7)) (.pin _ ())
  have pin : (1 : ℕ) ∈ sevenPinned.grace.pins () := by decide
  let M : Set ℕ := ∅ ∪ {p | p ∈ sevenPinned.grace.pins ()}
  let s : Store Unit ℕ := { sevenPinned with
    grace := { sevenPinned.grace with phase := .running 1 M (Insert.insert () ∅) } }
  have toU : Relation.ReflTransGen (Moves () 1) sevenPinned (s.reclaim 1 M) :=
    .tail (.tail (.single (.step _ _ _ (.running 1 ∅ ∅) (.start _ rfl) pin))
      (.step _ _ _ _ (.scan _ () 1 ∅ ∅ rfl) pin)) (.reclaim s 1 M _ rfl all_unit)
  have toT : Relation.ReflTransGen (Moves () 1) (s.reclaim 1 M) _ :=
    .tail (.tail (.single (.edit (.insert _ false 8))) (.step _ _ _ _ (.pin _ ()) (by decide)))
      (.step _ _ _ _ (.acquire _ () 1 (fun h => h.2 rfl) ⟨2, by decide, by decide⟩) (by decide))
  obtain ⟨inv, wfT, -, same⟩ := entries_moves (inv_reach reach) wf pin (toU.trans toT)
  refine ⟨_, _, toU, .inr ⟨⟨0, rfl, Nat.zero_le _⟩, fun m _ seen => Nat.not_lt_zero m
    (seen.2 0 rfl)⟩, toT, by decide, inv, wfT, unseen_reach (reach.trans (moves_path_reach
      (inv_reach reach) wf pin (toU.trans toT))), same.trans (by decide), ?_⟩
  show (((s.reclaim 1 M).insert false 8).entries ((s.reclaim 1 M).grace.gen + 1)).map Prod.snd =
    [7, 8]
  rw [entries_insert (entries_moves (inv_reach reach) wf pin toU).2.1]
  show ((s.reclaim 1 M).entries 1 ++ [(1, 8)]).map Prod.snd = [7, 8]
  rw [entries_reclaim s (.inr le_rfl)]
  decide

end Store

end Mettapedia.Machines.GracePeriodPins
