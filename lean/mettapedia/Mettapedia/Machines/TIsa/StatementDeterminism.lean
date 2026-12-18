module

public import Mettapedia.Machines.TIsa.StatementEdges

/-!
# Every chain of firings of a compiled statement follows its run

`StatementEdges.run_is_chain` shows that a run of a statement is a chain of firings of the
statement's compiled control edges. This module proves the converse: the compiled edges are
deterministic, so every chain of firings from the entry configuration is a prefix of the run's
chain, and a chain that can fire no further ends exactly where the run ends.

**Agreement** (`Agree`): two edges agree at a configuration when, whenever both fire from it, they
finish at one configuration. A set of edges is **deterministic** (`Deterministic`) when every two of
its edges agree at every configuration. Its transform system then rewrites each encoded
configuration to at most one multiset (`rewrites_unique`), and a chain from a configuration is a
prefix of every chain from it that can fire no further (`prefix_of_terminal`).

**Why compiled edges are deterministic** (`compile_deterministic`):

* an edge fires only at its own point (`Edge.guard_iff`), so edges at different points never both
  fire (`agree_of_points`);
* the edges of a compiled statement start at its entry or at points numbered from `next` on
  (`compile_starts`), and the sub-statements' starting points are disjoint when the entry is not a
  numbered point and the numbers stay below `2^64` (`Separated`);
* at one point, the control edges test exclusive conditions on one configuration: a condition word
  `1`, `0` or neither; a bound above the cap or not; no turn left, or a turn left and a continuation
  `1`, `0` or neither; enough allowance or not; and each edge's guard determines what it writes
  (`Functional`). The instruction edges are the machine's (`Determinate`).

**The theorem** (`chain_follows_run`): with the instruction edges determinate and realizing the
instruction steps, the entry not a numbered point, and neither the exit nor the halt a point where
an edge starts, the run's end (the exit with the final state's cells, or the halt with the outcome
and the payload) is reachable from the entry, no edge fires there, and every chain of firings from
the entry continues to it. A chain from the entry that can fire no further is therefore the run.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Machines.TIsa.StatementEdges

open SourceSyntax Cells CellEffects Control
open Mettapedia.GSLT.Causality.ResourceInteraction (System)

universe u v w

variable {Key : Type u} [DecidableEq Key]

/-! ## Agreement and determinism -/

/-- **Two edges agree at a configuration**: whenever both fire from it, they finish at one
configuration. -/
def Agree (c : Location (Slot Key) → Word) (first second : Edge (Slot Key)) : Prop :=
  ∀ after after' : Location (Slot Key) → Word,
    first.recipe.guard (first.recipe.inputs.map c) (first.recipe.outputs.map after) = true →
    second.recipe.guard (second.recipe.inputs.map c) (second.recipe.outputs.map after') = true →
    overwrite first.recipe.writes c after = overwrite second.recipe.writes c after'

theorem Agree.symm {c : Location (Slot Key) → Word} {first second : Edge (Slot Key)}
    (agree : Agree c first second) : Agree c second first :=
  fun after after' one two => (agree after' after two one).symm

/-- **A deterministic set of edges**: at every configuration, every two of its edges agree. -/
def Deterministic (edges : Edges Key) : Prop :=
  ∀ c first second, edges first → edges second → Agree c first second

/-- **A recipe whose guard determines what it writes** from what it reads. -/
def Functional {K : Type u} (recipe : Recipe K) : Prop :=
  ∀ before after after' : K → Word, recipe.guard (recipe.inputs.map before) (recipe.outputs.map after) = true →
    recipe.guard (recipe.inputs.map before) (recipe.outputs.map after') = true →
    recipe.outputs.map after = recipe.outputs.map after'

/-- **An edge whose effect determines its writes agrees with itself.** -/
theorem agree_self {e : Edge (Slot Key)} (functional : Functional e.effect) (c : Location (Slot Key) → Word) :
    Agree c e e := by
  intro after after' one two
  obtain ⟨_, next, effect⟩ := (Edge.guard_iff e c after).mp one
  obtain ⟨_, next', effect'⟩ := (Edge.guard_iff e c after').mp two
  have outputs := functional (fun key => c (.inr key)) (fun key => after (.inr key)) (fun key => after' (.inr key))
    effect effect'
  funext location
  unfold overwrite
  split
  · rename_i written
    simp only [Edge.recipe, Recipe.writes, List.toFinset_cons, Finset.mem_insert, List.mem_toFinset,
      List.mem_map] at written
    rcases written with token | ⟨key, member, rfl⟩
    · rw [token, next, next']
    · exact List.map_inj_left.mp outputs key member
  · rfl

/-- **Edges of one activation at different points never both fire.** -/
theorem agree_of_points {first second : Edge (Slot Key)} (activation : first.activation = second.activation)
    (points : first.point ≠ second.point) (c : Location (Slot Key) → Word) : Agree c first second := by
  intro after after' one two
  have left := ((Edge.guard_iff first c after).mp one).1
  have right := ((Edge.guard_iff second c after').mp two).1
  rw [activation] at left
  exact absurd (left.symm.trans right) points

/-- Edges that never both fire agree. -/
theorem agree_of_exclusive {first second : Edge (Slot Key)} {c : Location (Slot Key) → Word}
    (exclusive : ∀ after after' : Location (Slot Key) → Word,
      first.recipe.guard (first.recipe.inputs.map c) (first.recipe.outputs.map after) = true →
      second.recipe.guard (second.recipe.inputs.map c) (second.recipe.outputs.map after') = true → False) :
    Agree c first second :=
  fun after after' one two => (exclusive after after' one two).elim

/-- **Two deterministic sets of edges of activation 0 with no common starting point make a
deterministic set.** -/
theorem Deterministic.union {left right : Edges Key} (deterministicLeft : Deterministic left)
    (deterministicRight : Deterministic right) (zeroLeft : ∀ e, left e → e.activation = 0)
    (zeroRight : ∀ e, right e → e.activation = 0) (apart : ∀ e e', left e → right e' → e.point ≠ e'.point) :
    Deterministic (left.union right) := by
  intro c first second one two
  rcases one with one | one <;> rcases two with two | two
  · exact deterministicLeft c first second one two
  · exact agree_of_points ((zeroLeft first one).trans (zeroRight second two).symm) (apart first second one two) c
  · exact agree_of_points ((zeroRight first one).trans (zeroLeft second two).symm)
      (fun same => apart second first two one same.symm) c
  · exact deterministicRight c first second one two

/-! ## Firings from encoded configurations -/

/-- **A firing from an encoded configuration** is an edge of the set, enabled there, whose guard
holds on the configuration with some outputs, finishing at the configuration overwritten by those
outputs. -/
theorem rewrites_overwrite {edges : Edges Key} {keys : Finset (Location (Slot Key))}
    {c : Location (Slot Key) → Word} {X : Multiset (Cell (Location (Slot Key)))}
    (step : (system edges).theory.rewrites (encode keys c) X) :
    ∃ (e : Edge (Slot Key)) (after : Location (Slot Key) → Word), edges e ∧ e.recipe.support ⊆ keys ∧
      e.recipe.guard (e.recipe.inputs.map c) (e.recipe.outputs.map after) = true ∧
      X = encode keys (overwrite e.recipe.writes c after) := by
  obtain ⟨⟨e, member⟩, invocation, enabled, rfl⟩ := step
  have enabled' : CellEffects.system.Enables (encode keys c) invocation := enabled
  obtain ⟨included, agree⟩ := (enabled_iff e.recipe invocation keys c).mp enabled'
  refine ⟨e, invocation.after, member, included, ?_, fire_refines_overwrite e.recipe invocation keys c enabled'⟩
  have inputs : e.recipe.inputs.map invocation.before = e.recipe.inputs.map c := by
    apply List.map_congr_left
    intro key inside
    exact agree key (Finset.mem_union_right _ (List.mem_toFinset.mpr inside))
  rw [← inputs]
  exact invocation.guarded

/-- **A deterministic set of edges rewrites an encoded configuration to at most one multiset.** -/
theorem rewrites_unique {edges : Edges Key} (deterministic : Deterministic edges)
    {keys : Finset (Location (Slot Key))} {c : Location (Slot Key) → Word}
    {X Y : Multiset (Cell (Location (Slot Key)))}
    (first : (system edges).theory.rewrites (encode keys c) X)
    (second : (system edges).theory.rewrites (encode keys c) Y) : X = Y := by
  obtain ⟨e, after, member, _, guarded, rfl⟩ := rewrites_overwrite first
  obtain ⟨e', after', member', _, guarded', rfl⟩ := rewrites_overwrite second
  rw [deterministic c e e' member member' after after' guarded guarded']

/-- What a chain reaches from an encoded configuration is an encoded configuration. -/
theorem reachable_encoded {edges : Edges Key} {keys : Finset (Location (Slot Key))}
    {c : Location (Slot Key) → Word} {X : Multiset (Cell (Location (Slot Key)))}
    (chain : Relation.ReflTransGen (system edges).theory.rewrites (encode keys c) X) :
    ∃ f : Location (Slot Key) → Word, X = encode keys f := by
  induction chain with
  | refl => exact ⟨c, rfl⟩
  | tail _ step ih =>
      obtain ⟨f, rfl⟩ := ih
      obtain ⟨e, after, _, _, _, rfl⟩ := rewrites_overwrite step
      exact ⟨_, rfl⟩

/-- **A chain of a deterministic set of edges is a prefix of every chain that can fire no
further**: from one encoded configuration, given a chain to a multiset where no edge fires and a
chain to `X`, the first continues from `X`. -/
theorem prefix_of_terminal {edges : Edges Key} (deterministic : Deterministic edges)
    {keys : Finset (Location (Slot Key))} {c : Location (Slot Key) → Word}
    {X Z : Multiset (Cell (Location (Slot Key)))}
    (toX : Relation.ReflTransGen (system edges).theory.rewrites (encode keys c) X)
    (toZ : Relation.ReflTransGen (system edges).theory.rewrites (encode keys c) Z)
    (terminal : ∀ W, ¬ (system edges).theory.rewrites Z W) :
    Relation.ReflTransGen (system edges).theory.rewrites X Z := by
  induction toX with
  | refl => exact toZ
  | @tail Y X' toY step ih =>
      rcases Relation.ReflTransGen.cases_head ih with same | ⟨Y', first, rest⟩
      · exact absurd (same ▸ step) (terminal X')
      · obtain ⟨f, rfl⟩ := reachable_encoded toY
        rw [rewrites_unique deterministic step first]
        exact rest

/-! ## The guards of control edges -/

section Guards

variable {point next : Word} {c after : Location (Slot Key) → Word}

omit [DecidableEq Key] in
/-- A firing edge of activation 0 is at the configuration's point, and its effect's guard holds on
the configuration's slots. -/
theorem edge_fires {effect : Recipe (Slot Key)}
    (fired : (edge point next effect).recipe.guard ((edge point next effect).recipe.inputs.map c)
      ((edge point next effect).recipe.outputs.map after) = true) :
    c (.inl 0) = point ∧ effect.guard (effect.inputs.map (fun key => c (.inr key)))
      (effect.outputs.map (fun key => after (.inr key))) = true :=
  ⟨((Edge.guard_iff _ c after).mp fired).1, ((Edge.guard_iff _ c after).mp fired).2.2⟩

omit [DecidableEq Key] in
theorem jump_functional : Functional (jump : Recipe (Slot Key)) := fun _ _ _ _ _ => rfl

omit [DecidableEq Key] in
theorem test_functional (slot : Slot Key) (accepts : Word → Bool) : Functional (test slot accepts) :=
  fun _ _ _ _ _ => rfl

omit [DecidableEq Key] in
theorem heading_functional (loop : ℕ) (flag : Key) (accepts : Word → Word → Bool) :
    Functional (heading (Key := Key) loop flag accepts) :=
  fun _ _ _ _ _ => rfl

omit [DecidableEq Key] in
theorem halting_functional (reads : List (Slot Key)) (passes : List Word → Bool) (status : ExitStatus)
    (payload : List Word → Word) : Functional (halting reads passes status payload) := by
  intro before after after' one two
  simp only [halting, List.map_cons, List.map_nil, Bool.and_eq_true, beq_iff_eq] at one two ⊢
  rw [one.2, two.2]

omit [DecidableEq Key] in
theorem entering_functional (bound index : Key) (loop : ℕ) (cap : BitVec 32) :
    Functional (entering bound index loop cap) := by
  intro before after after' one two
  simp only [entering, List.map_cons, List.map_nil, Bool.and_eq_true, beq_iff_eq] at one two ⊢
  rw [one.1.2, one.2, two.1.2, two.2]

omit [DecidableEq Key] in
theorem advancing_functional (index : Key) (loop : ℕ) (continuation : Option Key) :
    Functional (advancing index loop continuation) := by
  intro before after after' one two
  simp only [advancing, List.map_cons, List.map_nil, Bool.and_eq_true, beq_iff_eq] at one two ⊢
  rw [one.1.2, one.2, two.1.2, two.2]

omit [DecidableEq Key] in
theorem paid_functional (budget spent : Key) (units : BitVec 32) : Functional (paid budget spent units) := by
  intro before after after' one two
  simp only [paid, List.map_cons, List.map_nil, Bool.and_eq_true, beq_iff_eq] at one two ⊢
  rw [one.2, two.2]

omit [DecidableEq Key] in
/-- A firing test edge: its word passes. -/
theorem test_fires {slot : Slot Key} {accepts : Word → Bool}
    (fired : (edge point next (test slot accepts)).recipe.guard
      ((edge point next (test slot accepts)).recipe.inputs.map c)
      ((edge point next (test slot accepts)).recipe.outputs.map after) = true) :
    c (.inl 0) = point ∧ accepts (c (.inr slot)) = true :=
  edge_fires fired

omit [DecidableEq Key] in
/-- A firing heading edge: the turns left and the continuation pass. -/
theorem heading_fires {loop : ℕ} {flag : Key} {accepts : Word → Word → Bool}
    (fired : (edge point next (heading loop flag accepts)).recipe.guard
      ((edge point next (heading loop flag accepts)).recipe.inputs.map c)
      ((edge point next (heading loop flag accepts)).recipe.outputs.map after) = true) :
    c (.inl 0) = point ∧ accepts (c (.inr (.remaining loop))) (c (.inr (.cell flag))) = true :=
  edge_fires fired

omit [DecidableEq Key] in
/-- A firing halting edge: the words it reads pass. -/
theorem halting_fires {reads : List (Slot Key)} {passes : List Word → Bool} {status : ExitStatus}
    {payload : List Word → Word}
    (fired : (edge point next (halting reads passes status payload)).recipe.guard
      ((edge point next (halting reads passes status payload)).recipe.inputs.map c)
      ((edge point next (halting reads passes status payload)).recipe.outputs.map after) = true) :
    c (.inl 0) = point ∧ passes (reads.map fun key => c (.inr key)) = true := by
  obtain ⟨at_point, guarded⟩ := edge_fires fired
  simp only [halting, Bool.and_eq_true] at guarded
  exact ⟨at_point, guarded.1⟩

omit [DecidableEq Key] in
/-- A firing entry edge of a loop: the bound is not above the cap. -/
theorem entering_fires {bound index : Key} {loop : ℕ} {cap : BitVec 32}
    (fired : (edge point next (entering bound index loop cap)).recipe.guard
      ((edge point next (entering bound index loop cap)).recipe.inputs.map c)
      ((edge point next (entering bound index loop cap)).recipe.outputs.map after) = true) :
    c (.inl 0) = point ∧ ¬ cap.toNat < (c (.inr (.cell bound))).toNat := by
  obtain ⟨at_point, guarded⟩ := edge_fires fired
  simp only [entering, List.map_cons, List.map_nil, Bool.and_eq_true, Bool.not_eq_true',
    decide_eq_false_iff_not] at guarded
  exact ⟨at_point, guarded.1.1⟩

omit [DecidableEq Key] in
/-- A firing latch edge: the continuation, if any, is `1`. -/
theorem advancing_fires {index : Key} {loop : ℕ} {continuation : Option Key}
    (fired : (edge point next (advancing index loop continuation)).recipe.guard
      ((edge point next (advancing index loop continuation)).recipe.inputs.map c)
      ((edge point next (advancing index loop continuation)).recipe.outputs.map after) = true) :
    c (.inl 0) = point ∧ ∀ flag ∈ continuation, c (.inr (.cell flag)) = 1 := by
  obtain ⟨at_point, guarded⟩ := edge_fires fired
  refine ⟨at_point, fun flag member => ?_⟩
  cases continuation with
  | none => cases member
  | some flag' =>
      cases member
      simp only [advancing, Option.toList_some, List.map_cons, List.map_nil, List.all_cons, List.all_nil,
        Bool.and_true, Bool.and_eq_true, beq_iff_eq] at guarded
      exact guarded.1.1

omit [DecidableEq Key] in
/-- A firing FUND edge: the remaining allowance covers the units. -/
theorem paid_fires {budget spent : Key} {units : BitVec 32}
    (fired : (edge point next (paid budget spent units)).recipe.guard
      ((edge point next (paid budget spent units)).recipe.inputs.map c)
      ((edge point next (paid budget spent units)).recipe.outputs.map after) = true) :
    c (.inl 0) = point ∧
      ¬ c (.inr (.cell budget)) - c (.inr (.cell spent)) < units.zeroExtend 64 := by
  obtain ⟨at_point, guarded⟩ := edge_fires fired
  simp only [paid, List.map_cons, List.map_nil, Bool.and_eq_true, Bool.not_eq_true',
    decide_eq_false_iff_not] at guarded
  exact ⟨at_point, guarded.1⟩

theorem notBoolean_iff (word : Word) : notBoolean word = true ↔ word ≠ 0 ∧ word ≠ 1 := by
  simp only [notBoolean, Bool.and_eq_true, bne_iff_ne]

end Guards

/-! ## The sites of control -/

section Sites

variable {E : Type v} {withStore : Bool} (layout : Layout Key E withStore)

/-- **The edges of IF are deterministic**: they test the condition word for `1`, `0` and neither. -/
theorem branch_deterministic (condition : Reg) (entry yes no : Word) :
    Deterministic (branchEdges layout condition entry yes no) := by
  intro c first second one two
  rcases one with rfl | rfl | rfl <;> rcases two with rfl | rfl | rfl
  all_goals first
    | exact agree_self (test_functional _ _) c
    | exact agree_self (halting_functional _ _ _ _) c
    | refine agree_of_exclusive fun after after' fire fire' => ?_
  all_goals
    have one := by first | exact (test_fires fire).2 | exact (halting_fires fire).2
    have two := by first | exact (test_fires fire').2 | exact (halting_fires fire').2
    simp only [beq_iff_eq, List.map_cons, List.map_nil, List.all_cons, List.all_nil, Bool.and_true,
      notBoolean_iff] at one two
    first
      | exact absurd (one.symm.trans two) (by decide)
      | exact two.1 one
      | exact two.2 one
      | exact one.1 two
      | exact one.2 two

/-- **The edges of FUND are deterministic**: the remaining allowance covers the units or not. -/
theorem fund_deterministic (units : BitVec 32) (entry exit : Word) :
    Deterministic (fundEdges layout units entry exit) := by
  intro c first second one two
  rcases one with rfl | rfl <;> rcases two with rfl | rfl
  · exact agree_self (paid_functional _ _ _) c
  · refine agree_of_exclusive fun after after' fire fire' => ?_
    have covered := (paid_fires fire).2
    have short := (halting_fires fire').2
    simp only [List.map_cons, List.map_nil, decide_eq_true_eq] at short
    exact covered short
  · refine agree_of_exclusive fun after after' fire fire' => ?_
    have short := (halting_fires fire).2
    have covered := (paid_fires fire').2
    simp only [List.map_cons, List.map_nil, decide_eq_true_eq] at short
    exact covered short
  · exact agree_self (halting_functional _ _ _ _) c

/-- The edge of RETURN is deterministic. -/
theorem return_deterministic (outcome : ExitStatus) (result : Reg) (entry : Word) :
    Deterministic (returnEdges layout outcome result entry) := by
  intro c first second one two
  rw [one, two]
  exact agree_self (halting_functional _ _ _ _) c

/-- The edge of SKIP is deterministic. -/
theorem jump_deterministic (entry exit : Word) :
    Deterministic (fun e : Edge (Slot Key) => e = edge entry exit jump) := by
  intro c first second one two
  rw [one, two]
  exact agree_self jump_functional c

/-- What the conditions of control edges say about words. -/
theorem condition_words : (1 : Word) ≠ 0 ∧ (0 : Word) ≠ 1 := ⟨by decide, by decide⟩

/-- **The edges of a loop are deterministic when its entry, header and latch are distinct points**:
at the entry the bound is above the cap or not; at the header no turn is left, or a turn is left and
the continuation is `1`, `0` or neither; at the latch the continuation is `1`, `0` or neither. -/
theorem loop_deterministic (index bound : Reg) (continuation : Option Reg) (cap : BitVec 32) (loop : ℕ)
    {entry header start latch exit : Word} (entryHeader : entry ≠ header) (entryLatch : entry ≠ latch)
    (headerLatch : header ≠ latch) :
    Deterministic (loopEdges layout index bound continuation cap loop entry header start latch exit) := by
  intro c first second one two
  have points : ∀ {p q n m : Word} {f g : Recipe (Slot Key)}, p ≠ q → Agree c (edge p n f) (edge q m g) :=
    fun {p q n m f g} different => agree_of_points (first := edge p n f) (second := edge q m g) rfl different c
  have words := condition_words
  cases continuation <;> simp only [loopEdges, Option.map_some, Option.map_none] at one two <;>
    rcases one with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    rcases two with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals first
    | exact points entryHeader
    | exact points entryHeader.symm
    | exact points entryLatch
    | exact points entryLatch.symm
    | exact points headerLatch
    | exact points headerLatch.symm
    | exact agree_self (entering_functional _ _ _ _) c
    | exact agree_self (halting_functional _ _ _ _) c
    | exact agree_self (test_functional _ _) c
    | exact agree_self (heading_functional _ _ _) c
    | exact agree_self (advancing_functional _ _ _) c
    | refine agree_of_exclusive fun after after' fire fire' => ?_
  all_goals
    rw [Edge.guard_iff] at fire fire'
    simp only [edge, test, heading, halting, entering, advancing, Option.toList_some,
      List.map_cons, List.map_nil, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true,
      Bool.not_eq_true', beq_iff_eq, bne_iff_ne, decide_eq_true_eq, decide_eq_false_iff_not,
      notBoolean_iff] at fire fire'
    simp_all

end Sites

/-! ## Compiled statements -/

section Compiled

variable {E : Type v} {withStore : Bool} {layout : Layout Key E withStore}

/-- **The instruction edges are determinate**: each instruction's edges are of activation 0, start
at the instruction's point, and are deterministic. -/
structure Determinate (layout : Layout Key E withStore) : Prop where
  starts : ∀ code point next e, layout.instruction code point next e → e.activation = 0 ∧ e.point = point
  deterministic : ∀ code point next, Deterministic (layout.instruction code point next)

/-- The points where the edges of a statement compiled from `entry`, with its points numbered from
`next` below `last`, may start. -/
def Starts (entry : Word) (next last : ℕ) (point : Word) : Prop :=
  point = entry ∨ ∃ n, next ≤ n ∧ n < last ∧ point = pointAt n

/-- **The entry is not a numbered point, and the numbers stay below `2^64`**, so that distinct
numbers are distinct points. -/
def Separated (entry : Word) (next last : ℕ) : Prop :=
  last ≤ 2 ^ 64 ∧ ∀ n, next ≤ n → n < last → pointAt n ≠ entry

theorem pointAt_ne {n m : ℕ} (small : n < 2 ^ 64) (small' : m < 2 ^ 64) (different : n ≠ m) :
    pointAt n ≠ pointAt m := by
  intro same
  have values := congrArg BitVec.toNat same
  simp only [pointAt, BitVec.toNat_ofNat, Nat.mod_eq_of_lt small, Nat.mod_eq_of_lt small'] at values
  exact different values

/-- **Starting points of two statements compiled at separated points never meet.** -/
theorem starts_apart {entry entry' : Word} {next last next' last' : ℕ} (bound : last ≤ 2 ^ 64)
    (bound' : last' ≤ 2 ^ 64) (entries : entry ≠ entry')
    (entryNumbered : ∀ n, next' ≤ n → n < last' → pointAt n ≠ entry)
    (entryNumbered' : ∀ n, next ≤ n → n < last → pointAt n ≠ entry')
    (ranges : ∀ n m, next ≤ n → n < last → next' ≤ m → m < last' → n ≠ m)
    {point point' : Word} (starts : Starts entry next last point) (starts' : Starts entry' next' last' point') :
    point ≠ point' := by
  rcases starts with rfl | ⟨n, low, high, rfl⟩ <;> rcases starts' with rfl | ⟨m, low', high', rfl⟩
  · exact entries
  · exact (entryNumbered m low' high').symm
  · exact entryNumbered' n low high
  · exact pointAt_ne (by omega) (by omega) (ranges n m low high low' high')

omit [DecidableEq Key] in
/-- The points of a loop: its entry, header and latch. -/
theorem loop_starts {index bound : Reg} {continuation : Option Reg} {cap : BitVec 32} {loop : ℕ}
    {entry header start latch exit : Word} {e : Edge (Slot Key)}
    (member : loopEdges layout index bound continuation cap loop entry header start latch exit e) :
    e.activation = 0 ∧ (e.point = entry ∨ e.point = header ∨ e.point = latch) := by
  cases continuation <;> simp only [loopEdges, Option.map_some, Option.map_none] at member <;>
    rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp [edge]

/-- **The edges of a compiled statement are of activation 0 and start at its entry or at its
numbered points.** -/
theorem compile_starts (determinate : Determinate layout) :
    ∀ (statement : Statement E withStore) (entry exit : Word) (next : ℕ) (e : Edge (Slot Key)),
      (compile layout statement entry exit next).1 e →
      e.activation = 0 ∧ Starts entry next (compile layout statement entry exit next).2 e.point
  | .skip, entry, exit, next, e, member => by
      change e = edge entry exit jump at member
      subst member
      exact ⟨rfl, .inl rfl⟩
  | .instruction code, entry, exit, next, e, member =>
      ⟨(determinate.starts code entry exit e member).1, .inl (determinate.starts code entry exit e member).2⟩
  | .seq first second, entry, exit, next, e, member => by
      have k₁ := compile_next layout first entry (pointAt next) (next + 1)
      have k₂ := compile_next layout second (pointAt next) exit (compile layout first entry (pointAt next) (next + 1)).2
      change (compile layout first entry (pointAt next) (next + 1)).1 e ∨
        (compile layout second (pointAt next) exit (compile layout first entry (pointAt next) (next + 1)).2).1 e
        at member
      change e.activation = 0 ∧ Starts entry next
        (compile layout second (pointAt next) exit (compile layout first entry (pointAt next) (next + 1)).2).2 e.point
      rcases member with member | member
      · obtain ⟨zero, starts⟩ := compile_starts determinate first entry (pointAt next) (next + 1) e member
        refine ⟨zero, ?_⟩
        rcases starts with same | ⟨n, low, high, same⟩
        · exact .inl same
        · exact .inr ⟨n, by omega, by omega, same⟩
      · obtain ⟨zero, starts⟩ := compile_starts determinate second (pointAt next) exit _ e member
        refine ⟨zero, .inr ?_⟩
        rcases starts with same | ⟨n, low, high, same⟩
        · exact ⟨next, le_rfl, by omega, same⟩
        · exact ⟨n, by omega, high, same⟩
  | .branch condition yes no, entry, exit, next, e, member => by
      have k₁ := compile_next layout yes (pointAt next) exit (next + 2)
      have k₂ := compile_next layout no (pointAt (next + 1)) exit (compile layout yes (pointAt next) exit (next + 2)).2
      change branchEdges layout condition entry (pointAt next) (pointAt (next + 1)) e ∨
        ((compile layout yes (pointAt next) exit (next + 2)).1 e ∨
          (compile layout no (pointAt (next + 1)) exit (compile layout yes (pointAt next) exit (next + 2)).2).1 e)
        at member
      change e.activation = 0 ∧ Starts entry next
        (compile layout no (pointAt (next + 1)) exit (compile layout yes (pointAt next) exit (next + 2)).2).2 e.point
      rcases member with member | member | member
      · rcases member with rfl | rfl | rfl <;> exact ⟨rfl, .inl rfl⟩
      · obtain ⟨zero, starts⟩ := compile_starts determinate yes (pointAt next) exit (next + 2) e member
        refine ⟨zero, .inr ?_⟩
        rcases starts with same | ⟨n, low, high, same⟩
        · exact ⟨next, le_rfl, by omega, same⟩
        · exact ⟨n, by omega, by omega, same⟩
      · obtain ⟨zero, starts⟩ := compile_starts determinate no (pointAt (next + 1)) exit _ e member
        refine ⟨zero, .inr ?_⟩
        rcases starts with same | ⟨n, low, high, same⟩
        · exact ⟨next + 1, by omega, by omega, same⟩
        · exact ⟨n, by omega, high, same⟩
  | .counted index bound cap body, entry, exit, next, e, member => by
      have k := compile_next layout body (pointAt (next + 1)) (pointAt (next + 2)) (next + 3)
      change (loopEdges layout index bound none cap next entry (pointAt next) (pointAt (next + 1))
          (pointAt (next + 2)) exit) e ∨
        (compile layout body (pointAt (next + 1)) (pointAt (next + 2)) (next + 3)).1 e at member
      change e.activation = 0 ∧ Starts entry next
        (compile layout body (pointAt (next + 1)) (pointAt (next + 2)) (next + 3)).2 e.point
      rcases member with member | member
      · obtain ⟨zero, points⟩ := loop_starts member
        refine ⟨zero, ?_⟩
        rcases points with same | same | same
        · exact .inl same
        · exact .inr ⟨next, le_rfl, by omega, same⟩
        · exact .inr ⟨next + 2, by omega, by omega, same⟩
      · obtain ⟨zero, starts⟩ := compile_starts determinate body (pointAt (next + 1)) (pointAt (next + 2))
          (next + 3) e member
        refine ⟨zero, .inr ?_⟩
        rcases starts with same | ⟨n, low, high, same⟩
        · exact ⟨next + 1, by omega, by omega, same⟩
        · exact ⟨n, by omega, high, same⟩
  | .early index bound continuation cap body, entry, exit, next, e, member => by
      have k := compile_next layout body (pointAt (next + 1)) (pointAt (next + 2)) (next + 3)
      change (loopEdges layout index bound (some continuation) cap next entry (pointAt next) (pointAt (next + 1))
          (pointAt (next + 2)) exit) e ∨
        (compile layout body (pointAt (next + 1)) (pointAt (next + 2)) (next + 3)).1 e at member
      change e.activation = 0 ∧ Starts entry next
        (compile layout body (pointAt (next + 1)) (pointAt (next + 2)) (next + 3)).2 e.point
      rcases member with member | member
      · obtain ⟨zero, points⟩ := loop_starts member
        refine ⟨zero, ?_⟩
        rcases points with same | same | same
        · exact .inl same
        · exact .inr ⟨next, le_rfl, by omega, same⟩
        · exact .inr ⟨next + 2, by omega, by omega, same⟩
      · obtain ⟨zero, starts⟩ := compile_starts determinate body (pointAt (next + 1)) (pointAt (next + 2))
          (next + 3) e member
        refine ⟨zero, .inr ?_⟩
        rcases starts with same | ⟨n, low, high, same⟩
        · exact ⟨next + 1, by omega, by omega, same⟩
        · exact ⟨n, by omega, high, same⟩
  | .fund units, entry, exit, next, e, member => by
      change fundEdges layout units entry exit e at member
      rcases member with rfl | rfl <;> exact ⟨rfl, .inl rfl⟩
  | .ret outcome result, entry, exit, next, e, member => by
      change returnEdges layout outcome result entry e at member
      subst member
      exact ⟨rfl, .inl rfl⟩

/-- **The edges of a compiled statement are deterministic** when its entry is not a numbered point
and its numbers stay below `2^64`. -/
theorem compile_deterministic (determinate : Determinate layout) :
    ∀ (statement : Statement E withStore) (entry exit : Word) (next : ℕ),
      Separated entry next (compile layout statement entry exit next).2 →
      Deterministic (compile layout statement entry exit next).1
  | .skip, entry, exit, _, _ => jump_deterministic entry exit
  | .instruction code, entry, exit, _, _ => determinate.deterministic code entry exit
  | .seq first second, entry, exit, next, separated => by
      have k₁ := compile_next layout first entry (pointAt next) (next + 1)
      have k₂ := compile_next layout second (pointAt next) exit (compile layout first entry (pointAt next) (next + 1)).2
      change Separated entry next
        (compile layout second (pointAt next) exit (compile layout first entry (pointAt next) (next + 1)).2).2
        at separated
      obtain ⟨bound, apart⟩ := separated
      have one := compile_deterministic determinate first entry (pointAt next) (next + 1)
        ⟨by omega, fun n low high => apart n (by omega) (by omega)⟩
      have two := compile_deterministic determinate second (pointAt next) exit _
        ⟨bound, fun n low high => pointAt_ne (by omega) (by omega) (by omega)⟩
      exact Deterministic.union one two
        (fun e member => (compile_starts determinate first _ _ _ e member).1)
        (fun e member => (compile_starts determinate second _ _ _ e member).1)
        (fun e e' member member' => starts_apart (by omega) bound (apart next le_rfl (by omega)).symm
          (fun n low high => apart n (by omega) high)
          (fun n low high => pointAt_ne (by omega) (by omega) (by omega)) (fun n m _ high low' _ => by omega)
          (compile_starts determinate first _ _ _ e member).2 (compile_starts determinate second _ _ _ e' member').2)
  | .branch condition yes no, entry, exit, next, separated => by
      have k₁ := compile_next layout yes (pointAt next) exit (next + 2)
      have k₂ := compile_next layout no (pointAt (next + 1)) exit (compile layout yes (pointAt next) exit (next + 2)).2
      change Separated entry next
        (compile layout no (pointAt (next + 1)) exit (compile layout yes (pointAt next) exit (next + 2)).2).2
        at separated
      obtain ⟨bound, apart⟩ := separated
      have one := compile_deterministic determinate yes (pointAt next) exit (next + 2)
        ⟨by omega, fun n low high => pointAt_ne (by omega) (by omega) (by omega)⟩
      have two := compile_deterministic determinate no (pointAt (next + 1)) exit _
        ⟨bound, fun n low high => pointAt_ne (by omega) (by omega) (by omega)⟩
      have branches := Deterministic.union one two
        (fun e member => (compile_starts determinate yes _ _ _ e member).1)
        (fun e member => (compile_starts determinate no _ _ _ e member).1)
        (fun e e' member member' => starts_apart (by omega) bound
          (pointAt_ne (by omega) (by omega) (by omega))
          (fun n low high => pointAt_ne (by omega) (by omega) (by omega))
          (fun n low high => pointAt_ne (by omega) (by omega) (by omega)) (fun n m _ high low' _ => by omega)
          (compile_starts determinate yes _ _ _ e member).2 (compile_starts determinate no _ _ _ e' member').2)
      refine Deterministic.union (branch_deterministic layout condition entry _ _) branches
        (fun e member => by rcases member with rfl | rfl | rfl <;> rfl) ?_ ?_
      · intro e member
        rcases member with member | member
        · exact (compile_starts determinate yes _ _ _ e member).1
        · exact (compile_starts determinate no _ _ _ e member).1
      · intro e e' member member'
        have atEntry : e.point = entry := by rcases member with rfl | rfl | rfl <;> rfl
        rw [atEntry]
        rcases member' with member' | member'
        · rcases (compile_starts determinate yes _ _ _ e' member').2 with same | ⟨n, low, high, same⟩
          · rw [same]
            exact (apart next le_rfl (by omega)).symm
          · rw [same]
            exact (apart n (by omega) (by omega)).symm
        · rcases (compile_starts determinate no _ _ _ e' member').2 with same | ⟨n, low, high, same⟩
          · rw [same]
            exact (apart (next + 1) (by omega) (by omega)).symm
          · rw [same]
            exact (apart n (by omega) high).symm
  | .counted index bound cap body, entry, exit, next, separated => by
      have k := compile_next layout body (pointAt (next + 1)) (pointAt (next + 2)) (next + 3)
      change Separated entry next (compile layout body (pointAt (next + 1)) (pointAt (next + 2)) (next + 3)).2
        at separated
      obtain ⟨small, apart⟩ := separated
      have inner := compile_deterministic determinate body (pointAt (next + 1)) (pointAt (next + 2)) (next + 3)
        ⟨small, fun n low high => pointAt_ne (by omega) (by omega) (by omega)⟩
      refine Deterministic.union (loop_deterministic layout index bound none cap next
          (apart next le_rfl (by omega)).symm (apart (next + 2) (by omega) (by omega)).symm
          (pointAt_ne (by omega) (by omega) (by omega))) inner
        (fun e member => (loop_starts member).1)
        (fun e member => (compile_starts determinate body _ _ _ e member).1) ?_
      intro e e' member member'
      have starts' := (compile_starts determinate body _ _ _ e' member').2
      rcases (loop_starts member).2 with same | same | same <;> rw [same] <;>
        rcases starts' with same' | ⟨n, low, high, same'⟩ <;> rw [same']
      · exact (apart (next + 1) (by omega) (by omega)).symm
      · exact (apart n (by omega) high).symm
      · exact pointAt_ne (by omega) (by omega) (by omega)
      · exact pointAt_ne (by omega) (by omega) (by omega)
      · exact pointAt_ne (by omega) (by omega) (by omega)
      · exact pointAt_ne (by omega) (by omega) (by omega)
  | .early index bound continuation cap body, entry, exit, next, separated => by
      have k := compile_next layout body (pointAt (next + 1)) (pointAt (next + 2)) (next + 3)
      change Separated entry next (compile layout body (pointAt (next + 1)) (pointAt (next + 2)) (next + 3)).2
        at separated
      obtain ⟨small, apart⟩ := separated
      have inner := compile_deterministic determinate body (pointAt (next + 1)) (pointAt (next + 2)) (next + 3)
        ⟨small, fun n low high => pointAt_ne (by omega) (by omega) (by omega)⟩
      refine Deterministic.union (loop_deterministic layout index bound (some continuation) cap next
          (apart next le_rfl (by omega)).symm (apart (next + 2) (by omega) (by omega)).symm
          (pointAt_ne (by omega) (by omega) (by omega))) inner
        (fun e member => (loop_starts member).1)
        (fun e member => (compile_starts determinate body _ _ _ e member).1) ?_
      intro e e' member member'
      have starts' := (compile_starts determinate body _ _ _ e' member').2
      rcases (loop_starts member).2 with same | same | same <;> rw [same] <;>
        rcases starts' with same' | ⟨n, low, high, same'⟩ <;> rw [same']
      · exact (apart (next + 1) (by omega) (by omega)).symm
      · exact (apart n (by omega) high).symm
      · exact pointAt_ne (by omega) (by omega) (by omega)
      · exact pointAt_ne (by omega) (by omega) (by omega)
      · exact pointAt_ne (by omega) (by omega) (by omega)
      · exact pointAt_ne (by omega) (by omega) (by omega)
  | .fund units, entry, exit, _, _ => fund_deterministic layout units entry exit
  | .ret outcome result, entry, _, _, _ => return_deterministic layout outcome result entry

/-- **No edge of a compiled statement fires at a point where none starts.** -/
theorem terminal_of_not_starts (determinate : Determinate layout) (statement : Statement E withStore)
    (entry exit : Word) (next : ℕ) (keys : Finset (Location (Slot Key))) {c : Location (Slot Key) → Word}
    (free : ¬ Starts entry next (compile layout statement entry exit next).2 (c (.inl 0))) :
    ∀ W, ¬ (system (compile layout statement entry exit next).1).theory.rewrites (encode keys c) W := by
  intro W step
  obtain ⟨e, after, member, _, guarded, _⟩ := rewrites_overwrite step
  obtain ⟨zero, starts⟩ := compile_starts determinate statement entry exit next e member
  have atPoint := ((Edge.guard_iff e c after).mp guarded).1
  rw [zero] at atPoint
  exact free (atPoint ▸ starts)

end Compiled

/-! ## Every chain follows the run -/

section Follows

variable {E : Type v} {withStore : Bool} {layout : Layout Key E withStore}
  {σ : Type w} {M : Structured.Machine σ} {encoding : Encoding M layout} {keys : Finset (Location (Slot Key))}

/-- **Every chain of firings from the entry follows the run.** With the instruction edges realizing
the instruction steps and determinate, the entry not a numbered point, the numbers below `2^64`, and
neither the exit nor the halt a point where an edge starts: the run's end, the exit with the final
state's cells or the halt with the run's outcome and payload, is reached by a chain from the entry;
no edge fires there; every chain from the entry continues to it; and a chain from the entry that can
fire no further ends exactly there. -/
theorem chain_follows_run (instruction : σ → Instruction E withStore → Except ExitStatus σ)
    (realizes : Realizes M instruction layout encoding keys) (determinate : Determinate layout)
    (statement : Statement E withStore) (entry exit : Word) (next : ℕ) (state : σ) (remaining : ℕ → Word)
    (outcome payload : Word) (inside : Inside (compile layout statement entry exit next).1 keys)
    (separated : Separated entry next (compile layout statement entry exit next).2)
    (exitFree : ¬ Starts entry next (compile layout statement entry exit next).2 exit)
    (haltFree : ¬ Starts entry next (compile layout statement entry exit next).2 layout.halt) :
    ∃ final : Location (Slot Key) → Word,
      Chain (compile layout statement entry exit next).1 keys
        (config entry (encoding.cells state) remaining outcome payload) final ∧
      (∀ W, ¬ (system (compile layout statement entry exit next).1).theory.rewrites (encode keys final) W) ∧
      (∀ X, Relation.ReflTransGen (system (compile layout statement entry exit next).1).theory.rewrites
          (encode keys (config entry (encoding.cells state) remaining outcome payload)) X →
        Relation.ReflTransGen (system (compile layout statement entry exit next).1).theory.rewrites X
          (encode keys final)) ∧
      (∀ X, Relation.ReflTransGen (system (compile layout statement entry exit next).1).theory.rewrites
          (encode keys (config entry (encoding.cells state) remaining outcome payload)) X →
        (∀ W, ¬ (system (compile layout statement entry exit next).1).theory.rewrites X W) →
        X = encode keys final) ∧
      (∀ after, Structured.execute M instruction state statement = .continuing after →
        ∃ remaining' outcome' payload', final = config exit (encoding.cells after) remaining' outcome' payload') ∧
      (∀ status result after, Structured.execute M instruction state statement = .returned status result after →
        ∃ remaining', final = config layout.halt (encoding.cells after) remaining' status.word result) := by
  have deterministic := compile_deterministic determinate statement entry exit next separated
  have ran := run_is_chain instruction realizes statement entry exit next state remaining outcome payload inside
  -- the shared part: a reachable end where nothing fires
  have follows : ∀ final : Location (Slot Key) → Word,
      Chain (compile layout statement entry exit next).1 keys
        (config entry (encoding.cells state) remaining outcome payload) final →
      (∀ W, ¬ (system (compile layout statement entry exit next).1).theory.rewrites (encode keys final) W) →
      (∀ X, Relation.ReflTransGen (system (compile layout statement entry exit next).1).theory.rewrites
          (encode keys (config entry (encoding.cells state) remaining outcome payload)) X →
        Relation.ReflTransGen (system (compile layout statement entry exit next).1).theory.rewrites X
          (encode keys final)) ∧
      (∀ X, Relation.ReflTransGen (system (compile layout statement entry exit next).1).theory.rewrites
          (encode keys (config entry (encoding.cells state) remaining outcome payload)) X →
        (∀ W, ¬ (system (compile layout statement entry exit next).1).theory.rewrites X W) →
        X = encode keys final) := by
    intro final chain terminal
    have prefixes : ∀ X, Relation.ReflTransGen (system (compile layout statement entry exit next).1).theory.rewrites
        (encode keys (config entry (encoding.cells state) remaining outcome payload)) X →
        Relation.ReflTransGen (system (compile layout statement entry exit next).1).theory.rewrites X
          (encode keys final) :=
      fun X toX => prefix_of_terminal deterministic toX chain terminal
    refine ⟨prefixes, fun X toX stuck => ?_⟩
    rcases Relation.ReflTransGen.cases_head (prefixes X toX) with same | ⟨Y, step, _⟩
    · exact same
    · exact absurd step (stuck Y)
  cases flow : Structured.execute M instruction state statement with
  | continuing after =>
      rw [flow] at ran
      obtain ⟨remaining', outcome', payload', _, chain⟩ := ran
      have terminal := terminal_of_not_starts determinate statement entry exit next keys
        (c := config exit (encoding.cells after) remaining' outcome' payload') exitFree
      refine ⟨_, chain, terminal, (follows _ chain terminal).1, (follows _ chain terminal).2,
        fun after' ran => ?_, fun status result after' ran => ?_⟩
      · cases ran
        exact ⟨remaining', outcome', payload', rfl⟩
      · cases ran
  | returned status result after =>
      rw [flow] at ran
      obtain ⟨remaining', _, chain⟩ := ran
      have terminal := terminal_of_not_starts determinate statement entry exit next keys
        (c := config layout.halt (encoding.cells after) remaining' status.word result) haltFree
      refine ⟨_, chain, terminal, (follows _ chain terminal).1, (follows _ chain terminal).2,
        fun after' ran => ?_, fun status' result' after' ran => ?_⟩
      · cases ran
      · cases ran
        exact ⟨remaining', rfl⟩

end Follows

end Mettapedia.Machines.TIsa.StatementEdges
