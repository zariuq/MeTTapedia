module

public import Mettapedia.Machines.TIsa.StoreInstructions.StepRefinement
public import Mettapedia.Machines.TIsa.StoreInstructions.ActivationOpening
public import Mettapedia.Machines.TIsa.Derivation.ContextualSemantics

/-!
# t-ISA execution refines the step on terms with binders, with frames

The compiled firing loop runs over the checked fragment of contextual patterns
(`Derivation.ContextualSemantics`): rules whose premises and templates are patterns over abstract
binding trees with metavariables applied to distinct bound variables, against a store of closed
trees. Its run refines one step of the step theory, for terms with binders.

**Frames in the derived machine.** Each firing is an activation. Its layout (`firingLayout`) has a
private slot for each metavariable of the rule, the binders the firing opens and binds
(`firing_binds`), and a captured slot for each occurrence it reads, which other activations may read
too. The machine keeps a ledger of live activations (`Ledger`) and their frames in t-ISA memory:

* **Opening is frame allocation** (`Ledger.open`, `openFrame`): the firing's activation takes the
  ledger's fresh scope (`Ledger.fresh_not_live`, from `ContextualActivationScopes.at_fresh`), and its
  frame is written at that scope's place.
* **The invariant** (`Ledger.Holds`): every live activation is resident and every two are apart. With
  frames placed by scope and captured cells placed below them (`Placement`), it is kept by opening
  (`Holds.open`), by a firing that leaves memory and regions (`Holds.congr`), and by retirement
  (`Holds.retire`).
* **The placement law** (`CellTable`): the frame of scope `s` at `stride · s` in the frame region, and
  the cell of the occurrence with identity `o` at `base + 8 · o` in a cell table below it. It is a
  placement (`CellTable.placement`), and t-ISA code computes it.

**One invocation fires and opens.** The compiled program with frames (`framedProgram`) closes each
firing at its commit by opening its activation (`closing`, `ActivationOpening.opening`): it forms the
fresh frame's pointer from the frame region's capability and the invocation's argument word, writes
each private slot's own address, and writes into each captured slot the cell of the identity of the
occurrence the match reads there.

**The main theorem** (`program_refines_contextual_step`): one invocation of the compiled program
either FIRES, with the store advanced by one step of the step theory and, in the same invocation,
the firing's activation opened at a scope no live activation has, its memory exactly the frame
`openFrame` writes, every live activation and the new one resident and every two apart; or REFUSES,
with no step possible; or is EXHAUSTED, with a step possible and no unit left; the last two keep
the memory and the invariant. Freshness is a theorem: two live activations never share a private
slot (`Holds.private_separate`), a captured occurrence reads the same word in every activation
reading it (`Holds.capture_shared`), and two successive openings take distinct scopes
(`Ledger.open_fresh_ne`).

The controls fire a rule with a binder through the compiled program, which opens the activation of
`?F` in the same invocation (`Controls.binder_rule_fires`); run a rule with a read premise, whose
captured slot receives the cell of the occurrence's identity, not of its position
(`Controls.captured_cell_written`); read a capture modified through one activation from another only
through the shared cell (`Controls.capture_read_through_cell`); and show that frames placed over
each other break faithfulness (`Controls.overlap_breaks_faithfulness`).
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Machines.TIsa.StoreInstructions.ContextualFrames

open SourceSyntax Derivation ContextualActivations
open Derivation.ContextualSemantics
open Mettapedia.Logic.LP (ScopedVar)
open Mettapedia.GSLT.LanguageDef.SignatureIndexedABT (Term)
open Mettapedia.Languages.ProcessCalculi.MeTTaCalculus.OccurrenceCommits.Sources (Subst Extends)
open Mettapedia.Languages.ProcessCalculi.GuardedMultisetRewriting.Thinnings.ContextualPatterns
  (Pattern Occurrence occurrences mem_occurrences)
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting

/-! ## The ledger of activations -/

section Ledger

variable {Local Shared : Type}

/-- **The ledger of a run's activations**: the live scopes and the layout of each. -/
structure Ledger (Local Shared : Type) where
  live : Finset ℕ
  layouts : ℕ → Layout Local Shared

/-- The scope of the next activation. -/
def Ledger.fresh (ledger : Ledger Local Shared) : ℕ := ContextualActivationScopes.start ledger.live

/-- **The next scope is not live.** -/
theorem Ledger.fresh_not_live (ledger : Ledger Local Shared) : ledger.fresh ∉ ledger.live :=
  ContextualActivationScopes.at_fresh ledger.live (⟨0, Nat.one_pos⟩ : Fin 1)

/-- **Open an activation of a layout**: the next scope becomes live with that layout. -/
def Ledger.open (ledger : Ledger Local Shared) (layout : Layout Local Shared) : Ledger Local Shared :=
  ⟨insert ledger.fresh ledger.live, Function.update ledger.layouts ledger.fresh layout⟩

/-- Retire a live activation. -/
def Ledger.retire (ledger : Ledger Local Shared) (scope : ℕ) : Ledger Local Shared :=
  ⟨ledger.live.erase scope, ledger.layouts⟩

/-- **Two successive openings take distinct scopes.** -/
theorem Ledger.open_fresh_ne (ledger : Ledger Local Shared) (layout : Layout Local Shared) :
    (ledger.open layout).fresh ≠ ledger.fresh := fun same =>
  (ledger.open layout).fresh_not_live (same ▸ Finset.mem_insert_self _ _)

/-- **Opening advances the fresh scope by one**: the fresh scope is one past every live one, and
the opened scope is the new greatest. -/
theorem Ledger.open_fresh (ledger : Ledger Local Shared) (layout : Layout Local Shared) :
    (ledger.open layout).fresh = ledger.fresh + 1 := by
  simp only [Ledger.fresh, Ledger.open, ContextualActivationScopes.start, Finset.sup_insert, id]
  rw [sup_eq_left.mpr (Nat.le_succ _)]

/-- The opened activation has the opened layout. -/
theorem Ledger.open_layouts_fresh (ledger : Ledger Local Shared) (layout : Layout Local Shared) :
    (ledger.open layout).layouts ledger.fresh = layout := by
  simp [Ledger.open]

/-- Opening keeps the layout of every other scope. -/
theorem Ledger.open_layouts_ne (ledger : Ledger Local Shared) (layout : Layout Local Shared) {scope : ℕ}
    (other : scope ≠ ledger.fresh) : (ledger.open layout).layouts scope = ledger.layouts scope := by
  simp [Ledger.open, Function.update_of_ne other]

/-- **The frame invariant**: every live activation is resident, and every two are apart. -/
structure Ledger.Holds (ledger : Ledger Local Shared) (frames : Frames) (shared : Shared → ℕ)
    (state : WordExecution.State) : Prop where
  resident : ∀ scope ∈ ledger.live, Resident (ledger.layouts scope) frames shared scope state
  apart : ∀ scope ∈ ledger.live, ∀ scope' ∈ ledger.live, scope ≠ scope' →
    Apart (ledger.layouts scope) (ledger.layouts scope') frames shared scope scope' state

/-- **A placement of frames**: the frame of each scope at its multiple of an aligned stride in a
usable region, and the cells of the names that have one (`Cell`) below the region at distinct
addresses. -/
structure Placement (frames : Frames) (shared : Shared → ℕ) (Cell : Shared → Prop) (stride : ℕ)
    (state : WordExecution.State) : Prop where
  spaced : ∀ scope, frames.offsets scope = stride * scope
  aligned : stride % 8 = 0
  short : stride < 2 ^ 31
  region : WordExecution.Usable (state.regions frames.region) 0
  below : ∀ name, Cell name → shared name + 8 ≤ (state.regions frames.region).base.toNat
  injective : ∀ name name', Cell name → Cell name' → shared name = shared name' → name = name'

variable {frames : Frames} {shared : Shared → ℕ} {Cell : Shared → Prop} {stride : ℕ}
  {state : WordExecution.State}

theorem Placement.congr {other : WordExecution.State} (placed : Placement frames shared Cell stride state)
    (regions : other.regions = state.regions) : Placement frames shared Cell stride other :=
  ⟨placed.spaced, placed.aligned, placed.short, regions ▸ placed.region, by rw [regions]; exact placed.below,
    placed.injective⟩

/-- **Placed frames of distinct scopes are apart**, when both layouts fit the stride and every name
they capture has a cell. -/
theorem Placement.apart (placed : Placement frames shared Cell stride state)
    {first second : Layout Local Shared} {a b : ℕ} (different : a ≠ b)
    (fitsFirst : frameBytes frames first ≤ stride) (fitsSecond : frameBytes frames second ≤ stride)
    (cells : ∀ name, (Sum.inr name ∈ first ∨ Sum.inr name ∈ second) → Cell name) :
    Apart first second frames shared a b state where
  scopes := different
  disjoint := by
    rw [placed.spaced, placed.spaced]
    rcases Nat.lt_or_gt_of_ne different with lower | higher
    · left
      have step : stride * (a + 1) ≤ stride * b := Nat.mul_le_mul_left stride lower
      rw [Nat.mul_succ] at step
      omega
    · right
      have step : stride * (b + 1) ≤ stride * a := Nat.mul_le_mul_left stride higher
      rw [Nat.mul_succ] at step
      omega
  outside name captured := by
    have low := placed.below name (cells name captured)
    exact ⟨.inl (by unfold frameStart; omega), .inl (by unfold frameStart; omega)⟩
  distinct name name' one two same := placed.injective name name' (cells name one) (cells name' two) same
  representable name captured := by
    have low := placed.below name (cells name captured)
    have small := (state.regions frames.region).base.isLt
    omega

/-- A placed frame with room in the region is usable. -/
theorem Placement.usable (placed : Placement frames shared Cell stride state) {layout : Layout Local Shared}
    {scope : ℕ} (fits : frameBytes frames layout ≤ stride)
    (room : stride * scope + stride ≤ (state.regions frames.region).length.toNat) :
    WordExecution.Usable (state.regions frames.region) (frames.offsets scope + frameBytes frames layout) := by
  have usable := placed.region
  refine ⟨usable.writable, usable.aligned, ?_, usable.fits⟩
  rw [placed.spaced]
  omega

theorem Placement.offset_aligned (placed : Placement frames shared Cell stride state) (scope : ℕ) :
    frames.offsets scope % 8 = 0 := by
  rw [placed.spaced, Nat.mul_mod, placed.aligned, zero_mul, Nat.zero_mod]

/-- The invariant reads only the regions and the memory. -/
theorem Ledger.Holds.congr {ledger : Ledger Local Shared} {other : WordExecution.State}
    (holds : ledger.Holds frames shared state) (regions : other.regions = state.regions)
    (memory : other.memory = state.memory) : ledger.Holds frames shared other :=
  ⟨fun scope live => (holds.resident scope live).congr regions memory,
    fun scope live scope' live' different => (holds.apart scope live scope' live' different).congr regions⟩

/-- **The invariant survives extending the frame region in place**: with the region's base and mode
kept, its length no shorter and still ending below `2^64`, and the words of every live activation's
slots kept. -/
theorem Ledger.Holds.extend {ledger : Ledger Local Shared} {other : WordExecution.State}
    (holds : ledger.Holds frames shared state)
    (base : (other.regions frames.region).base = (state.regions frames.region).base)
    (mode : (other.regions frames.region).mode = (state.regions frames.region).mode)
    (longer : (state.regions frames.region).length.toNat ≤ (other.regions frames.region).length.toNat)
    (fits : (other.regions frames.region).base.toNat + (other.regions frames.region).length.toNat < 2 ^ 64)
    (kept : ∀ scope ∈ ledger.live, ∀ slot : Fin (ledger.layouts scope).length,
      other.word (cellOf frames shared state (.inl (ScopedVar.at scope slot))) =
        state.word (cellOf frames shared state (.inl (ScopedVar.at scope slot)))) :
    ledger.Holds frames shared other :=
  ⟨fun scope live => (holds.resident scope live).extend base mode longer fits (kept scope live),
    fun scope live scope' live' different => (holds.apart scope live scope' live' different).of_base base⟩

/-- **Retirement keeps the invariant.** -/
theorem Ledger.Holds.retire {ledger : Ledger Local Shared} (holds : ledger.Holds frames shared state)
    (scope : ℕ) : (ledger.retire scope).Holds frames shared state :=
  ⟨fun scope' live => holds.resident scope' (Finset.mem_of_mem_erase live),
    fun scope' live scope'' live' different =>
      holds.apart scope' (Finset.mem_of_mem_erase live) scope'' (Finset.mem_of_mem_erase live') different⟩

/-- **Opening keeps the invariant**: the fresh activation is resident and apart from every live one,
and every live one stays resident. -/
theorem Ledger.Holds.open {ledger : Ledger Local Shared} (holds : ledger.Holds frames shared state)
    (placed : Placement frames shared Cell stride state) (layout : Layout Local Shared)
    (fits : frameBytes frames layout ≤ stride) (cells : ∀ name, Sum.inr name ∈ layout → Cell name)
    (ledgerFits : ∀ scope ∈ ledger.live, frameBytes frames (ledger.layouts scope) ≤ stride)
    (ledgerCells : ∀ scope ∈ ledger.live, ∀ name, Sum.inr name ∈ ledger.layouts scope → Cell name)
    (room : stride * ledger.fresh + stride ≤ (state.regions frames.region).length.toNat) :
    (ledger.open layout).Holds frames shared (openFrame frames shared layout ledger.fresh state) := by
  have regions := (writeSlots_regions (frames := frames) (shared := shared) (layout := layout)
    (scope := ledger.fresh) (List.finRange layout.length) state).1
  have placed' := placed.congr regions
  have layoutAt : ∀ scope, (ledger.open layout).layouts scope =
      if scope = ledger.fresh then layout else ledger.layouts scope := by
    intro scope
    simp only [Ledger.open, Function.update_apply]
  have fitsAll : ∀ scope ∈ (ledger.open layout).live,
      frameBytes frames ((ledger.open layout).layouts scope) ≤ stride := by
    intro scope member
    rw [layoutAt]
    split
    · exact fits
    · exact ledgerFits scope ((Finset.mem_insert.mp member).resolve_left ‹_›)
  have cellsAll : ∀ scope ∈ (ledger.open layout).live, ∀ name,
      Sum.inr name ∈ (ledger.open layout).layouts scope → Cell name := by
    intro scope member name captured
    rw [layoutAt] at captured
    split at captured
    · exact cells name captured
    · exact ledgerCells scope ((Finset.mem_insert.mp member).resolve_left ‹_›) name captured
  have short : frameBytes frames layout < 2 ^ 31 := lt_of_le_of_lt fits placed.short
  refine ⟨fun scope member => ?_, fun scope member scope' member' different =>
    placed'.apart different (fitsAll scope member) (fitsAll scope' member')
      (fun name captured => captured.elim (cellsAll scope member name) (cellsAll scope' member' name))⟩
  rw [layoutAt]
  split
  · rename_i atFresh
    subst atFresh
    exact openFrame_resident (placed.usable fits room) (placed.offset_aligned _) short
  · rename_i notFresh
    have live := (Finset.mem_insert.mp member).resolve_left notFresh
    apply openFrame_keeps (holds.resident scope live)
    have apartFrames := (placed.apart (first := layout) (Ne.symm notFresh) fits (ledgerFits scope live)
      (fun name captured => captured.elim (cells name) (ledgerCells scope live name))).disjoint
    exact apartFrames

/-- **Two live activations never share a private slot.** -/
theorem Ledger.Holds.private_separate {ledger : Ledger Local Shared}
    (holds : ledger.Holds frames shared state) {scope scope' : ℕ} (live : scope ∈ ledger.live)
    (live' : scope' ∈ ledger.live) (different : scope ≠ scope')
    (slot : Fin (ledger.layouts scope).length) {name : Local}
    (located : (ledger.layouts scope)[slot] = .inl name) (slot' : Fin (ledger.layouts scope').length) :
    wordOf frames shared state (identityAt (ledger.layouts scope) scope slot) ≠
      wordOf frames shared state (identityAt (ledger.layouts scope') scope' slot') :=
  ContextualActivations.private_separate (holds.resident scope live) (holds.resident scope' live')
    (holds.apart scope live scope' live' different) slot located slot'

/-- **A captured name reads the same word in every live activation capturing it**: the address of
its cell. -/
theorem Ledger.Holds.capture_shared {ledger : Ledger Local Shared} (scope scope' : ℕ)
    (slot : Fin (ledger.layouts scope).length) (slot' : Fin (ledger.layouts scope').length) {name : Shared}
    (located : (ledger.layouts scope)[slot] = .inr name) (located' : (ledger.layouts scope')[slot'] = .inr name) :
    wordOf frames shared state (identityAt (ledger.layouts scope) scope slot) =
        wordOf frames shared state (identityAt (ledger.layouts scope') scope' slot') ∧
      wordOf frames shared state (identityAt (ledger.layouts scope) scope slot) = BitVec.ofNat 64 (shared name) :=
  ContextualActivations.capture_shared _ _ scope scope' slot slot' located located'

/-! ## The placement law -/

open ActivationOpening (cellAt Celled cellAt_injective)

variable {cells : Region}

/-- **The placement law**: the frame of each scope at its multiple of an aligned stride in a usable
frame region, and the cell of the identity `o` at `base + 8 · o` in a cell table, a live region that
ends at or below the frame region's base. -/
structure CellTable (frames : Frames) (cells : Region) (stride : ℕ) (state : WordExecution.State) :
    Prop where
  spaced : ∀ scope, frames.offsets scope = stride * scope
  aligned : stride % 8 = 0
  short : stride < 2 ^ 31
  region : WordExecution.Usable (state.regions frames.region) 0
  live : (state.regions cells).mode ≠ .absent
  below : (state.regions cells).base.toNat + (state.regions cells).length.toNat ≤
    (state.regions frames.region).base.toNat

/-- **The placement law is a placement**: the identities with room in the cell table have their
cells below the frames, at distinct addresses. -/
theorem CellTable.placement (table : CellTable frames cells stride state) :
    Placement frames (cellAt (state.regions cells).base.toNat) (Celled cells state) stride state where
  spaced := table.spaced
  aligned := table.aligned
  short := table.short
  region := table.region
  below name celled := by
    have below := table.below
    unfold Celled at celled
    unfold cellAt
    omega
  injective _ _ _ _ same := cellAt_injective _ same

/-- The cell table ends below `2^64`. -/
theorem CellTable.valid (table : CellTable frames cells stride state) :
    (state.regions cells).base.toNat + (state.regions cells).length.toNat < 2 ^ 64 := by
  have below := table.below
  have small := (state.regions frames.region).base.isLt
  omega

/-- The placement law reads only the regions. -/
theorem CellTable.congr {other : WordExecution.State} (table : CellTable frames cells stride state)
    (regions : other.regions = state.regions) : CellTable frames cells stride other :=
  ⟨table.spaced, table.aligned, table.short, regions ▸ table.region, by rw [regions]; exact table.live,
    by rw [regions]; exact table.below⟩

end Ledger

/-! ## The activation of a firing -/

section Firing

variable {Head Name : Type} [DecidableEq Head] [DecidableEq Name]

/-- The rules of the checked fragment. -/
abbrev CRule (Head Name : Type) [DecidableEq Head] [DecidableEq Name] := Rule (Fragment Head Name)

/-- The matches of the checked fragment. -/
abbrev CMatch (Head Name : Type) := Match (Closed Head) (Subst Name (Term Head))

/-- The metavariables of a term, in order of occurrence. -/
def termNames (t : Fragment Head Name) : List Name :=
  match t.val with
  | none => []
  | some p => (occurrences p.tree).map Occurrence.name

/-- **The metavariables of a rule**, in order of first occurrence. -/
def ruleNames (r : CRule Head Name) : List Name := (r.terms.flatMap termNames).dedup

/-- **The activation of a firing**: a private slot for each metavariable of the rule, and a captured
slot for each occurrence the firing reads. -/
def firingLayout (r : CRule Head Name) (m : CMatch Head Name) : Layout Name ℕ :=
  (ruleNames r).map Sum.inl ++ m.read.map Sum.inr

theorem firingLayout_length (r : CRule Head Name) (m : CMatch Head Name) :
    (firingLayout r m).length = (ruleNames r).length + m.read.length := by
  simp [firingLayout]

/-- A metavariable of a term is a variable of its pattern. -/
theorem mem_termNames {t : Fragment Head Name} {name : Name} (member : name ∈ termNames t) :
    ∃ p, t.val = some p ∧ name ∈ p.vars := by
  obtain ⟨term, checked⟩ := t
  cases term with
  | none => cases member
  | some p =>
      obtain ⟨o, inside, rfl⟩ := List.mem_map.mp member
      exact ⟨p, rfl, Finset.mem_image.mpr ⟨o, (mem_occurrences p.tree o).mp inside, rfl⟩⟩

/-- A solved term's pattern instantiates to the value. -/
theorem solved_inst {σ : Subst Name (Term Head)} {t : Fragment Head Name} {a : Closed Head}
    (solved : action.E (action.apply σ t) (semantics.embed a)) {p : Pattern Head Name}
    (located : t.val = some p) : p.inst σ = some a.val := by
  have values := solved (fun _ => none)
  change instOf (fun _ => none) (applyFragment σ t).val = instOf (fun _ => none) (embed a).val at values
  rw [applyFragment_inst, embed_inst, after_empty, located] at values
  exact values

/-- A solved term binds every variable of its pattern. -/
theorem solved_binds {σ : Subst Name (Term Head)} {t : Fragment Head Name} {a : Closed Head}
    (solved : action.E (action.apply σ t) (semantics.embed a)) {p : Pattern Head Name}
    (located : t.val = some p) : ∀ name ∈ p.vars, (σ name).isSome :=
  Pattern.inst_bound σ p (by rw [solved_inst solved located]; rfl)

/-- Accepted premises bind every variable of their patterns. -/
theorem attemptAll_binds (role : Role) (patterns : List (Fragment Head Name)) (m m' : CMatch Head Name)
    (xs : List (ℕ × Closed Head)) (accepted : attemptAll matcher role patterns m xs = some m') :
    ∀ t ∈ patterns, ∀ p, t.val = some p → ∀ name ∈ p.vars, (m'.bindings name).isSome := by
  have denoted := (semantics.attemptAll_denotes role patterns m m' xs accepted m'.bindings).mp
    (Extends.refl m'.bindings)
  intro t member p located name occurs
  obtain ⟨i, bound, rfl⟩ := List.mem_iff_getElem.mp member
  have solved := denoted.2.get bound (by rw [← denoted.2.length_eq]; exact bound)
  exact solved_binds solved located name occurs

/-- **A firing binds every binder of its activation**: each private slot of the firing's layout is a
metavariable the match assigns. -/
theorem firing_binds (P : List (CRule Head Name)) (s : Store (Closed Head)) {r : CRule Head Name}
    {m : CMatch Head Name} (found : (r, m) ∈ firings matcher P s) (ranged : RangeRestricted matcher r) :
    ∀ name ∈ ruleNames r, (m.bindings name).isSome := by
  obtain ⟨_, solved⟩ := (mem_firings P s r m).mp found
  obtain ⟨xs, ys, m₁, m₂, _, _, takes, reads, dets⟩ := (mem_solve_goals s r m).mp solved
  obtain ⟨_, _, _, _, _, _, rfl⟩ := (applyAll_determinates_iff s r m₂ m).mp dets
  have premisesBound : ∀ t ∈ r.body.take ++ r.body.read, ∀ p, t.val = some p →
      ∀ name ∈ p.vars, (m₂.bindings name).isSome := by
    intro t member p located name occurs
    rcases List.mem_append.mp member with taken | read
    · have bound := attemptAll_binds .take r.body.take _ m₁ xs takes t taken p located name occurs
      obtain ⟨body, assigned⟩ := Option.isSome_iff_exists.mp bound
      have extended := (semantics.attemptAll_denotes .read r.body.read m₁ m₂ ys reads m₂.bindings).mp
        (Extends.refl m₂.bindings)
      rw [extended.1 name body assigned]
      rfl
    · exact attemptAll_binds .read r.body.read m₁ m₂ ys reads t read p located name occurs
  intro name member
  change (m₂.bindings name).isSome
  obtain ⟨t, inTerms, inNames⟩ := List.mem_flatMap.mp (List.mem_dedup.mp member)
  obtain ⟨p, located, occurs⟩ := mem_termNames inNames
  have grounded : t ∈ r.body.take ++ r.body.read ∨ t ∈ groundedTerms r := by
    simp only [RuleSyntax.Rule.terms, groundedTerms, List.mem_append] at inTerms ⊢
    tauto
  rcases grounded with premise | determined
  · exact premisesBound t premise p located name occurs
  · have defined := ranged m₂.bindings ⟨xs, ys, m₁, m₂, takes, reads, rfl⟩ t determined
    obtain ⟨a, instantiated⟩ := Option.isSome_iff_exists.mp defined
    have found := matcher_instantiate instantiated
    rw [located] at found
    exact Pattern.inst_bound _ p (by change p.inst _ = _ at found; rw [found]; rfl) name occurs

/-- A firing reads one occurrence per read premise. -/
theorem firing_read_length (s : Store (Closed Head)) {r : CRule Head Name} {m : CMatch Head Name}
    (solved : m ∈ solve matcher s (goals r) (Match.start matcher)) : m.read.length = r.body.read.length := by
  obtain ⟨xs, ys, m₁, m₂, _, _, takes, reads, dets⟩ := (mem_solve_goals s r m).mp solved
  obtain ⟨_, readEq₁, _, _, _, _⟩ := attemptAll_take r.body.take _ m₁ xs takes
  obtain ⟨readEq₂, _, _, _, _⟩ := attemptAll_read r.body.read m₁ m₂ ys reads
  obtain ⟨_, _, _, _, _, _, rfl⟩ := (applyAll_determinates_iff s r m₂ m).mp dets
  change m₂.read.length = _
  rw [readEq₂, readEq₁, attemptAll_length .read r.body.read m₁ m₂ ys reads]
  simp [Match.start]

/-- A firing reads only present occurrences. -/
theorem firing_reads_present (s : Store (Closed Head)) {r : CRule Head Name} {m : CMatch Head Name}
    (solved : m ∈ solve matcher s (goals r) (Match.start matcher)) : ∀ o ∈ m.read, o ∈ s.ids := by
  obtain ⟨xs, ys, m₁, m₂, _, ysIn, takes, reads, dets⟩ := (mem_solve_goals s r m).mp solved
  obtain ⟨_, readEq₁, _, _, _, _⟩ := attemptAll_take r.body.take _ m₁ xs takes
  obtain ⟨readEq₂, _, _, _, _⟩ := attemptAll_read r.body.read m₁ m₂ ys reads
  obtain ⟨_, _, _, _, _, _, rfl⟩ := (applyAll_determinates_iff s r m₂ m).mp dets
  intro o member
  change o ∈ m₂.read at member
  rw [readEq₂, readEq₁] at member
  simp only [Match.start, List.nil_append, List.mem_map] at member
  obtain ⟨y, inside, rfl⟩ := member
  exact Store.mem_ids.mpr ⟨y.2, ysIn y inside⟩

/-- The names a firing's activation captures are the occurrences it reads. -/
theorem firingLayout_captures {r : CRule Head Name} {m : CMatch Head Name} {name : ℕ}
    (captured : Sum.inr name ∈ firingLayout r m) : name ∈ m.read := by
  simpa [firingLayout] using captured

/-- **A firing's activation fits the stride when its rule's slots do.** -/
theorem firingLayout_fits {frames : Frames} {stride : ℕ} (s : Store (Closed Head)) {r : CRule Head Name}
    {m : CMatch Head Name} (solved : m ∈ solve matcher s (goals r) (Match.start matcher))
    (fits : 8 * (frames.metadata + (ruleNames r).length + r.body.read.length) ≤ stride) :
    frameBytes frames (firingLayout r m) ≤ stride := by
  unfold frameBytes
  rw [firingLayout_length, firing_read_length s solved, ← Nat.add_assoc]
  exact fits

end Firing

/-! ## The main theorem -/

section Main

variable {Head Name : Type} [DecidableEq Head] [DecidableEq Name]

open ActivationOpening (cellAt Celled argumentSlot opening opening_closes)

/-- **The closing of a firing at its commit**: open the firing's activation, a private slot for each
metavariable of the rule and a captured slot for each occurrence it reads, then end the search. -/
def closing (frames : Frames) (cells : Region) (r : CRule Head Name) : Source (Fragment Head Name) :=
  .seq (opening frames cells (r.body.take.length + r.body.read.length) (ruleNames r).length
    r.body.read.length) endSearch

/-- **The compiled firing loop with frames**: each firing opens its activation at its commit. -/
def framedProgram (cap : BitVec 32) (frames : Frames) (cells : Region) (P : List (CRule Head Name)) :
    Source (Fragment Head Name) :=
  programWith cap (closing frames cells) P

/-- **The compiled firing loop with frames realizes one firing of the evaluator and opens the firing's
activation at a scope**: with the placement law, coherent descriptors, the offset of the frame of
`scope` as the argument, room for that frame and a cell for every present identity, the invocation is
the evaluator's firing (`FiringLoop.Fired`) whose closing leaves, for the firing `(r, m)`, the memory
`openFrame` writes for the activation of `(r, m)` at `scope`. -/
theorem framedProgram_fires (cap : BitVec 32) (P : List (CRule Head Name))
    (st : State (Closed Head) (Subst Name (Term Head)))
    (capped : st.store.occurrences.length ≤ cap.toNat)
    (funds : st.machine.spent.toNat ≤ st.machine.budget.toNat)
    (small : ∀ r ∈ P, r.body.take.length + r.body.read.length ≤ 8)
    (frames : Frames) (cells : Region) (stride scope : ℕ)
    (table : CellTable frames cells stride st.machine) (coherent : FrameWords.Coherent st.machine)
    (argument : st.machine.frame argumentSlot = BitVec.ofNat 64 (stride * scope))
    (present : ∀ o ∈ st.store.ids, Celled cells st.machine o)
    (fits : ∀ r ∈ P, 8 * (frames.metadata + (ruleNames r).length + r.body.read.length) ≤ stride)
    (room : stride * scope + stride ≤ (st.machine.regions frames.region).length.toNat) :
    Fired (fun r m => (openFrame frames (cellAt (st.machine.regions cells).base.toNat) (firingLayout r m)
        scope st.machine).memory) st.store st (firings matcher P st.store)
      (execute matcher st (framedProgram cap frames cells P)) :=
  programWith_fires matcher cap (closing frames cells) _ P st capped funds small (by
    intro r inP m solved
    have fitting := firingLayout_fits st.store solved (fits r inP)
    exact opening_closes matcher frames cells _ scope (ruleNames r) m r.body.read.length st.machine
      (firing_read_length st.store solved) coherent (by rw [table.spaced]; exact argument)
      (table.placement.usable fitting room) (table.placement.offset_aligned _) (lt_of_le_of_lt fitting table.short)
      table.live table.valid (fun o member => present o (firing_reads_present st.store solved o member)))

/-- **One invocation of the compiled program on terms with binders is one step of the step theory
together with the opening of the firing's activation in a fresh frame, or a verdict that no step is
possible, or a verdict that none can be paid for.** When it fires, the store advances by one step,
and in the same invocation the firing's activation (its binders private, the occurrences it reads
captured, each in the cell the placement law gives its identity) is written at the ledger's fresh
scope, exactly as `openFrame` writes it; afterwards every live activation and the new one are
resident and every two are apart. When it refuses or is exhausted, the memory and the invariant are
kept. -/
theorem program_refines_contextual_step (cap : BitVec 32) (P : List (CRule Head Name))
    (st : State (Closed Head) (Subst Name (Term Head))) (wf : st.store.WellFormed)
    (capped : st.store.occurrences.length ≤ cap.toNat)
    (funds : st.machine.spent.toNat ≤ st.machine.budget.toNat)
    (small : ∀ r ∈ P, r.body.take.length + r.body.read.length ≤ 8)
    (ranged : ∀ r ∈ P, RangeRestricted matcher r)
    (ledger : Ledger Name ℕ) (frames : Frames) (cells : Region) (stride : ℕ)
    (table : CellTable frames cells stride st.machine)
    (holds : ledger.Holds frames (cellAt (st.machine.regions cells).base.toNat) st.machine)
    (coherent : FrameWords.Coherent st.machine)
    (argument : st.machine.frame argumentSlot = BitVec.ofNat 64 (stride * ledger.fresh))
    (present : ∀ o ∈ st.store.ids, Celled cells st.machine o)
    (fits : ∀ r ∈ P, 8 * (frames.metadata + (ruleNames r).length + r.body.read.length) ≤ stride)
    (ledgerFits : ∀ scope ∈ ledger.live, frameBytes frames (ledger.layouts scope) ≤ stride)
    (ledgerCells : ∀ scope ∈ ledger.live, ∀ name, Sum.inr name ∈ ledger.layouts scope →
      Celled cells st.machine name)
    (room : stride * ledger.fresh + stride ≤ (st.machine.regions frames.region).length.toNat) :
    (∃ payload after r m, execute matcher st (framedProgram cap frames cells P) =
          .returned .completed payload after ∧
        (r, m) ∈ firings matcher P st.store ∧ after.store = publish st.store m ∧
        semantics.GroundStep P st.store after.store ∧
        after.machine.spent = st.machine.spent + 1 ∧ after.machine.budget = st.machine.budget ∧
        (∀ name ∈ ruleNames r, (m.bindings name).isSome) ∧
        ledger.fresh ∉ ledger.live ∧
        after.machine.memory = (openFrame frames (cellAt (st.machine.regions cells).base.toNat)
          (firingLayout r m) ledger.fresh st.machine).memory ∧
        (ledger.open (firingLayout r m)).Holds frames (cellAt (st.machine.regions cells).base.toNat)
          after.machine) ∨
    (∃ payload after, execute matcher st (framedProgram cap frames cells P) =
          .returned .refused payload after ∧
        after.store = st.store ∧ after.machine.spent = st.machine.spent ∧
        after.machine.memory = st.machine.memory ∧
        (∀ next, ¬ semantics.GroundStep P st.store next) ∧
        ledger.Holds frames (cellAt (st.machine.regions cells).base.toNat) after.machine) ∨
    (∃ payload after, execute matcher st (framedProgram cap frames cells P) =
          .returned .exhausted payload after ∧
        after.store = st.store ∧ after.machine.spent = st.machine.spent ∧
        after.machine.memory = st.machine.memory ∧
        st.machine.budget.toNat ≤ st.machine.spent.toNat ∧
        (∃ next, semantics.GroundStep P st.store next) ∧
        ledger.Holds frames (cellAt (st.machine.regions cells).base.toNat) after.machine) := by
  have placed := table.placement
  have fired := framedProgram_fires cap P st capped funds small frames cells stride ledger.fresh table coherent
    argument present fits room
  cases found : firings matcher P st.store with
  | nil =>
      rw [found] at fired
      obtain ⟨payload, after, flowing, unpaid⟩ := fired
      refine .inr (.inl ⟨payload, after, flowing, unpaid.store, unpaid.spent, unpaid.memory, ?_,
        holds.congr unpaid.regions unpaid.memory⟩)
      exact (semantics.firings_eq_nil_iff P st.store wf ranged).mp found
  | cons first rest =>
      rw [found] at fired
      have member : (first.1, first.2) ∈ firings matcher P st.store := by
        rw [found]
        exact List.mem_cons_self
      have step := semantics.groundStep_publish P wf member
      have inP : first.1 ∈ P := ((mem_firings P st.store first.1 first.2).mp member).1
      have solved := ((mem_firings P st.store first.1 first.2).mp member).2
      rcases fired with ⟨_, payload, after, flowing, published⟩ | ⟨broke, payload, after, flowing, unpaid⟩
      · refine .inl ⟨payload, after, first.1, first.2, flowing, List.mem_cons_self, published.store, ?_,
          published.spent, published.budget, firing_binds P st.store member (ranged first.1 inP),
          ledger.fresh_not_live, published.memory, ?_⟩
        · rw [published.store]
          exact step
        · have opened := holds.open placed (firingLayout first.1 first.2) (firingLayout_fits st.store solved (fits _ inP))
            (fun name captured =>
              present name (firing_reads_present st.store solved name (firingLayout_captures captured)))
            ledgerFits ledgerCells room
          refine opened.congr ?_ published.memory
          rw [published.regions]
          exact ((writeSlots_regions _ st.machine).1).symm
      · exact .inr (.inr ⟨payload, after, flowing, unpaid.store, unpaid.spent, unpaid.memory, broke, ⟨_, step⟩,
          holds.congr unpaid.regions unpaid.memory⟩)

end Main

/-! ## Controls -/

namespace Controls

open Derivation.ContextualSemantics.Controls (underBinder weakened identity underBinder_checked
  weakened_checked)
open Mettapedia.GSLT.LanguageDef.SignatureIndexedABT
open Mettapedia.Languages.ProcessCalculi.GuardedMultisetRewriting.Thinnings (TreePat TreePatFields)

/-- `λx. ?F[x] ⟹ λx. λy. ?F[x]`: consume a closed abstraction and make it again beneath a second,
vacuous binder. -/
def weaken : CRule Nat Nat :=
  ⟨PUnit.unit, ⟨[.of underBinder underBinder_checked], [], [], [], [.of weakened weakened_checked]⟩, []⟩

/-- The closed `λx. λy. x`. -/
def constant : Closed Nat := ⟨.node 1 (.cons 1 (.node 1 (.cons 1 (.idx 1) .nil)) .nil), by decide⟩

/-- One occurrence of `λx. x`. -/
def store : Store (Closed Nat) := ⟨[(0, identity)], 1⟩

/-- After `λx. ?F[x]` matches, `λx. λy. ?F[x]` instantiates to a closed tree. -/
theorem weakened_defined {θ : Subst Nat (Term Nat)} {v : Term Nat} (applied : underBinder.inst θ = some v) :
    (matcher.instantiate θ (.of weakened weakened_checked)).isSome := by
  obtain ⟨raw, _⟩ := (Pattern.inst_iff θ underBinder v).mp applied
  cases assigned : θ 0 with
  | none =>
      simp [underBinder, TreePat.inst, TreePatFields.inst, Pattern.atOccurrence, assigned] at raw
  | some body =>
      have bodyScoped : Term.supportedAt 1 body = true := by
        cases scopedBody : Term.supportedAt 1 body with
        | true => rfl
        | false =>
            simp [underBinder, TreePat.inst, TreePatFields.inst, Pattern.atOccurrence, assigned,
              ScopedApplication.graft, scopedBody] at raw
      have inner : Term.supportedAt 2
          (Term.substituteMany (ScopedApplication.argumentAt [.idx 1]) body) = true :=
        Term.substituteMany_supported (fun i inside => by
          have zero : i = 0 := by omega
          subst zero
          rfl) body bodyScoped
      have tree : weakened.tree.inst (Pattern.atOccurrence θ) = some (.node 1 (.cons 1 (.node 1
          (.cons 1 (Term.substituteMany (ScopedApplication.argumentAt [.idx 1]) body) .nil)) .nil)) := by
        simp [weakened, TreePat.inst, TreePatFields.inst, Pattern.atOccurrence, assigned,
          ScopedApplication.graft, bodyScoped]
      have top : Term.supportedAt 0 (.node 1 (.cons 1 (.node 1
          (.cons 1 (Term.substituteMany (ScopedApplication.argumentAt [.idx 1]) body) .nil)) .nil)) = true := by
        simp [Term.supportedAt, Term.Fields.supportedAt, inner]
      have found : instOf θ (Fragment.of weakened weakened_checked).val = some (.node 1 (.cons 1 (.node 1
          (.cons 1 (Term.substituteMany (ScopedApplication.argumentAt [.idx 1]) body) .nil)) .nil)) :=
        (Pattern.inst_iff θ weakened _).mpr ⟨tree, top⟩
      simp [matcher, found, top]

/-- **The rule is range restricted**: after its premise, its template instantiates. -/
theorem weaken_ranged : RangeRestricted matcher weaken := by
  rintro θ ⟨xs, ys, m₁, m₂, takes, reads, rfl⟩ t member
  have isTemplate : t = .of weakened weakened_checked := by
    simpa [groundedTerms, weaken] using member
  subst isTemplate
  have kept : m₂ = m₁ := by
    cases ys with
    | nil =>
        simp only [weaken, attemptAll, Option.some.injEq] at reads
        exact reads.symm
    | cons y ys => simp [weaken, attemptAll] at reads
  subst kept
  have denoted := (semantics.attemptAll_denotes .take weaken.body.take (Match.start matcher) m₂ xs takes
    m₂.bindings).mp (Extends.refl _)
  cases xs with
  | nil => simp [weaken] at denoted
  | cons x rest =>
      have pairs : List.Forall₂ (fun p x => action.E (action.apply m₂.bindings p) (semantics.embed x.2))
          [Fragment.of underBinder underBinder_checked] (x :: rest) := denoted.2
      exact weakened_defined (solved_inst (List.forall₂_cons.mp pairs).1 rfl)

/-- **The evaluator finds one firing**: it takes occurrence `0`, binds `?F` to the parameter, makes
`λx. λy. x`, and its activation has one private slot, for `?F`. -/
theorem one_firing :
    (firings matcher [weaken] store).map (fun f => (publish store f.2, f.2.taken, f.2.read, f.2.bindings 0)) =
        [(⟨[(1, constant)], 2⟩, [0], [], some (.idx 0))] ∧
      (firings matcher [weaken] store).map (fun f => firingLayout f.1 f.2) = [[.inl 0]] :=
  ⟨by decide, by decide⟩

/-- Region 0, `[64, 128)`, holds the frames; region 1, `[0, 64)`, read-only, is the cell table;
the other regions are absent. -/
def frameRegions : Region → WordExecution.Capability := fun region =>
  if region = 0 then ⟨64, 64, .readWrite⟩ else if region = 1 then ⟨0, 64, .readOnly⟩ else ⟨0, 0, .absent⟩

/-- Budget one, no memory; the frame records the regions, and its argument word is `16`, the offset
of scope 1's frame. -/
def machine : WordExecution.State :=
  ⟨fun _ => 0, frameRegions, FrameWords.record frameRegions (fun slot => if slot = 22 then 16 else 0),
    fun _ => none, 1, 0⟩

def initial : State (Closed Nat) (Subst Nat (Term Nat)) := ⟨machine, store, fun _ => Match.start matcher⟩

/-- Frames of sixteen bytes per scope in region 0. -/
def frames : Frames := ⟨0, 0, fun scope => 16 * scope⟩

/-- No live activation. -/
def empty : Ledger Nat ℕ := ⟨∅, fun _ => []⟩

theorem table : CellTable frames 1 16 machine where
  spaced _ := rfl
  aligned := by decide
  short := by decide
  region := ⟨rfl, by decide, by decide, by decide⟩
  live := by decide
  below := by decide

theorem coherent : FrameWords.Coherent machine := FrameWords.record_coherent machine _ rfl

theorem empty_fresh : empty.fresh = 1 := by
  simp [Ledger.fresh, empty, ContextualActivationScopes.start]

/-- The cell table of the controls starts at address 0. -/
theorem table_base : (machine.regions 1).base.toNat = 0 := rfl

/-- **A rule with a binder fires through the compiled program and opens its activation in the same
invocation**: the store advances by one step of the step theory, `λx. x` consumed and `λx. λy. x`
made, and the firing's activation, the private slot of `?F`, is resident at scope 1 in the machine
the invocation returns. -/
theorem binder_rule_fires :
    ∃ payload after, execute matcher initial (framedProgram 4 frames 1 [weaken]) =
        .returned .completed payload after ∧
      after.store = ⟨[(1, constant)], 2⟩ ∧ semantics.GroundStep [weaken] store after.store ∧
      Resident [.inl 0] frames (ActivationOpening.cellAt 0) 1 after.machine := by
  have wf : initial.store.WellFormed := ⟨by decide, by decide⟩
  have refined := program_refines_contextual_step 4 [weaken] initial wf (by decide) (by decide)
    (by
      intro r member
      simp only [List.mem_singleton] at member
      subst member
      decide)
    (by
      intro r member
      simp only [List.mem_singleton] at member
      subst member
      exact weaken_ranged)
    empty frames 1 16 table
    ⟨fun _ member => by simp [empty] at member, fun _ member => by simp [empty] at member⟩ coherent
    (by rw [empty_fresh]; decide)
    (by
      intro o member
      simp [initial, store, Store.ids] at member
      subst member
      decide)
    (by
      intro r member
      simp only [List.mem_singleton] at member
      subst member
      decide)
    (fun _ member => by simp [empty] at member) (fun _ member => by simp [empty] at member)
    (by rw [empty_fresh]; decide)
  obtain ⟨listed, layouts⟩ := one_firing
  rcases refined with ⟨payload, after, r, m, flowing, member, published, step, _, _, _, _, _, holds⟩ |
      ⟨_, _, _, _, _, _, none, _⟩ | ⟨_, _, _, _, _, _, broke, _⟩
  · have entry : (publish store m, m.taken, m.read, m.bindings 0) ∈
        [((⟨[(1, constant)], 2⟩ : Store (Closed Nat)), [0], ([] : List ℕ), some (Term.idx 0 : Term Nat))] := by
      rw [← listed]
      exact List.mem_map.mpr ⟨(r, m), member, rfl⟩
    have layoutEntry : firingLayout r m ∈ [([.inl 0] : Layout Nat ℕ)] := by
      rw [← layouts]
      exact List.mem_map.mpr ⟨(r, m), member, rfl⟩
    simp only [List.mem_singleton, Prod.mk.injEq] at entry layoutEntry
    obtain ⟨publishedEq, _, _, _⟩ := entry
    have layoutEq := layoutEntry
    refine ⟨payload, after, flowing, published.trans publishedEq, step, ?_⟩
    have resident := holds.resident empty.fresh (Finset.mem_insert_self _ _)
    have layoutAt : (empty.open (firingLayout r m)).layouts empty.fresh = firingLayout r m := by
      simp [Ledger.open]
    rw [layoutAt, layoutEq, empty_fresh] at resident
    exact resident
  · exfalso
    cases found : firings matcher [weaken] store with
    | nil => simp [found] at listed
    | cons f rest =>
        exact none _ (semantics.groundStep_publish [weaken] wf (r := f.1) (m := f.2)
          (by rw [show initial.store = store from rfl, found]; exact List.mem_cons_self))
  · exact absurd broke (by decide)

/-- `read λx. ?F[x] ⟹ make λx. λy. ?F[x]`: keep a closed abstraction and make it again beneath a
second, vacuous binder. -/
def keepWeaken : CRule Nat Nat :=
  ⟨PUnit.unit, ⟨[], [.of underBinder underBinder_checked], [], [], [.of weakened weakened_checked]⟩, []⟩

/-- One occurrence of `λx. x`, with identity 5, at position 0. -/
def storeFive : Store (Closed Nat) := ⟨[(5, identity)], 6⟩

def readInitial : State (Closed Nat) (Subst Nat (Term Nat)) :=
  ⟨machine, storeFive, fun _ => Match.start matcher⟩

/-- The two slot words of scope 1's frame, `[80, 96)`, when a run fires. -/
def slotWords : Flow (Closed Nat) (Subst Nat (Term Nat)) → Option (Option Word × Option Word)
  | .returned .completed _ after => some (after.machine.word 80, after.machine.word 88)
  | _ => none

/-- **A captured slot holds the cell of the identity, not of the position**: one invocation reads
`λx. x`, the occurrence with identity 5 at position 0, makes `λx. λy. x`, and opens the firing's
activation at scope 1, whose layout is the private slot of `?F` and the captured slot of
occurrence 5. Its private slot holds its own address, 80; its captured slot holds `0 + 8 · 5 = 40`,
the cell of identity 5 in the cell table. The cell of position 0 would be 0. -/
theorem captured_cell_written :
    slotWords (execute matcher readInitial (framedProgram 4 frames 1 [keepWeaken])) = some (some 80, some 40) := by
  decide +kernel

open ContextualActivations.Controls (twoSlots twoFrames capturedCell start reads)

/-- Scope 5 stores `v4` into the captured cell (`112`); scope 6 then reads its captured slot into `v5`,
the captured cell through its own frame pointer into `v6`, and its private slot into `v7`. -/
def modifyCapture : Stmt :=
  .seq (.instruction (.store .word64 0 2 (.ofNat 32 48) 4))
    (.seq (ContextualRowAccess.load (twoFrames.convention 3) twoSlots ⟨1, by decide⟩ 5)
      (.seq (PreparedFrameAccess.load (twoFrames.convention 3) 6 32)
        (ContextualRowAccess.load (twoFrames.convention 3) twoSlots ⟨0, by decide⟩ 7)))

/-- **A capture modified through one activation is read by the other only through the shared cell.**
After scope 5 writes `7` into the captured cell, scope 6's captured slot still names the cell (`112`),
the cell reads `7`, and scope 6's private slot still holds its own address (`80`). A private store
is never read across activations (`ContextualActivations.Controls.separate_frames`). -/
theorem capture_read_through_cell : reads (WordExecution.execute (start 16) modifyCapture) = some (112, 7, 80) := by
  decide +kernel

/-- Both scopes' frames at offset 0. -/
def overlapping : Frames := ⟨0, 0, fun _ => 0⟩

/-- **Frames placed over each other break faithfulness**: the private identities of scopes 5 and 6
differ, their words are equal, and the activations are not apart. With the same overlap a private
store of one is read by the other (`ContextualActivations.Controls.overlapping_frames_share_a_slot`). -/
theorem overlap_breaks_faithfulness :
    (Sum.inl (ScopedVar.at 5 0) : ScopedVar ℕ ⊕ Unit) ≠ .inl (ScopedVar.at 6 0) ∧
      wordOf overlapping capturedCell (start 0) (.inl (ScopedVar.at 5 0)) =
        wordOf overlapping capturedCell (start 0) (.inl (ScopedVar.at 6 0)) ∧
      ¬ Apart twoSlots.names twoSlots.names overlapping capturedCell 5 6 (start 0) := by
  refine ⟨by decide, rfl, fun apart => ?_⟩
  have disjoint := apart.disjoint
  simp [overlapping, frameBytes, twoSlots] at disjoint

end Controls

end Mettapedia.Machines.TIsa.StoreInstructions.ContextualFrames
