module

public import Mettapedia.Languages.MeTTa.FrameEscapeOccursCheck
public import Mettapedia.Languages.MeTTa.PeTTa.ReadbackElision
public import Mettapedia.GSLT.LanguageDef.RegionVariableShunting
public import Mettapedia.Machines.MarkedUndoLog
public import Mathlib.Order.WithBot

/-!
# Order-respecting bindings need no occurs check

A rank on variables orders a store's dependencies weakly when the value of every binding
mentions only variables ranked at or below the bound variable (`WeaklyRanked`), the weak
topological numbering of Bender, Fineman, Gilbert and Tarjan (ACM TALG 12(2):14, 2016).  It
orders them strictly when they are ranked below it (`Ranked`), the topological order of
incremental cycle detection (Pearce and Kelly, ACM JEA 11, article 1.7, 2006; Haeupler,
Kavitha, Mathew, Sen and Tarjan, ACM TALG 8(1), article 3, 2012).  The ranks lie in any
preorder: ages, frame epochs, levels or positions in a list.

Both invariants, and out-closure, are notions of any store (`Logic.Relation.StoreDependencies`),
here at the binding store; partial contextual assignments instantiate all three
(`ContextualFamily.PartialAssignment`).

* **No walk for an order-respecting binding.**  Under the weak invariant the variables ranked
  below `x` are out-closed (`StoreDependencies.WeaklyRanked.belowClosed`), so a value whose
  variables are all ranked below `x` does not reach `x` (`WeaklyRanked.not_reaches`): the check
  costs the rank comparisons of the value's own variables.  Without an invariant the same holds
  when every variable the value *reaches* is ranked below `x` (`bind_acyclic_of_reach_below`).
* **Only an order-violating binding needs a walk.**  A value that reaches `x` mentions a
  variable not ranked below `x` (`WeaklyRanked.violates_of_reaches`), and the walk may skip
  every variable ranked below `x` (`WeaklyRanked.reaches_iff_above`), which needs the
  invariant (`Controls.pruning_needs_ranks`).  Under the strict invariant it may also skip
  the variables of `x`'s own rank (`Ranked.above_of_reaches`).
* **Keeping the invariant.**  A binding keeps the weak invariant exactly when its value's
  variables are ranked at or below `x` (`weaklyRanked_bind_iff`), and the strict one exactly
  when they are ranked below (`ranked_bind_iff`).  The weak invariant does not make a store
  acyclic (`Controls.weakly_ranked_cycle`): a binding to a variable of `x`'s own rank needs
  the walk.  The strict one does (`Ranked.acyclic`), and with ranks in a well-founded order
  following bindings terminates (`Ranked.terminating`); ranks in `ℤ` need not
  (`Controls.integer_ranks_do_not_terminate`).  A store is acyclic exactly when some rank
  orders it strictly (`acyclic_iff_ranked`), so after a binding that a walk admits new ranks
  exist, valued in sets of variables (`ranked_descendants`).
* **Repairing the weak order along a walk.**  An order can begin in any store with every variable
  at `⊤`.  A walk that finds a value clear of `x` leaves what it read ranked below `x`, and no
  lower than what it passed by (`lowered_by_walk`, `Controls.lowered_past_passed`).  Then the
  binding needs no further check (`ReadWithin.admits`), and later walks pass by all of it.  A
  large expression can have a rank too, which must bound the ranks of its variables
  (`RanksTerms`, `Controls.term_rank_must_bound`).  Such ranks survive bindings that they order
  and the removal of bindings, and whatever happened before, the walk that passes by everything
  ranked below `x` answers the occurs check exactly (`Maintained.reaches_iff_meets`).  A variable
  may lose its rank again only together with whatever mentions it (`Controls.forgotten_alone`).
  How far a walk has to go is not bounded here.
* **The order of solving.**  For `X0 = (step P0 X1)` and `X1 = (step P1 z)`, ranks that follow
  the equations let both orders of solving bind with no walk
  (`Controls.chain_ranked_both_orders`); creation-order ranks make every binding violate
  (`Controls.age_ranks_violate`).  In this two-equation illustration a walk's work depends on
  the order: in source order a value reaches only its own variables, in reverse order it
  reaches through the binding made before (`Controls.walk_depends_on_order`).  Closing the
  chain into a cycle violates the order (`Controls.closing_violates`).

## Escape flags

`FrameEscapeOccursCheck.EscapeSound` makes each frame's flag a scoped summary of the frame
that holds all of it or none, and `FrameEscapeOccursCheck.unreachable_of_unescaped` is proved
from the scoped-summary law.  Taken over all frames, the flags are a single-hash bit summary
keyed by the frame epoch, with variables of no frame always counted present
(`escapeSound_iff_scopedCovers`), and the check needs the value to avoid only the target
(`unreachable_of_unescaped_summary`).  The flags are also
an exact instance of the weak rank law at the two-level rank, the frame's variables at 1 and
all others at 0: the frame law's premise is the weak invariant there
(`outClosed_iff_weaklyRanked`), and the constant-time check is the weak law
(`unreachable_of_unescaped_weak`).  They are not an instance of the strict law
(`Controls.unescaped_store_weakly_ranked`).  The flag may ignore bindings of the frame's own
variables for the frame-level check (`FreshFrameOccursCheck.frame_law_iff`), but the
target-only check needs the strict rule, so the two relaxations cannot be combined
(`Controls.relaxed_flag_breaks_target_only_check`).

The flags are for stores in which every write is logged.  A value that is stored for good stays
when a rollback clears the flag that a logged write had set for it, and then the check denies a
path that exists (`Controls.stored_for_good_outlives_flag`).

## Rollback

A binding store with a summary and ranks is a keyed store of `MarkedUndoLog`, with a key for
each binding, each summary bit and each rank.  Rolling back to a mark restores all three, so a
summary sound for the bindings and ranks ordering them hold again (`invariants_restored`),
and a bit set after the mark is clear again (`Controls.summary_restored_control`).  Restoring
only the bindings may keep the newer summary when it has only grown since the mark, as bits
that are only ever set have (`ScopedCovers.mono`).  It may keep the newer ranks when the
restored bindings are among the newer ones, as when every write since the mark bound a
variable unbound at the mark (`StoreDependencies.Ranked.of_sub`); after an overwrite that is no longer
guaranteed (`Controls.newer_ranks_unsound_after_overwrite`, `Controls.restored_not_sub`).
Restoring the
ranks while keeping a binding they admitted is unsound too
(`Controls.restored_ranks_admit_cycle`).
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.MeTTa.RankedOccursCheck

open Mettapedia.Languages.MeTTa.OSLFCore (Atom)
open Mettapedia.Languages.MeTTa.SubstitutionAlgebra (Var Subst vars)
open Mettapedia.Languages.MeTTa.FreshFrameOccursCheck
open Mettapedia.GSLT.LanguageDef.RegionVariableShunting (Terminating)

/-! ## Ranks -/

section Ranks

variable {α : Type*} [Preorder α]

/-- **The weak rank invariant**: the value of every binding mentions only variables ranked at
or below the bound variable. -/
abbrev WeaklyRanked (rank : Var → α) (σ : Subst) : Prop :=
  Mettapedia.Logic.Relation.StoreDependencies.WeaklyRanked (Image := fun _ => Atom) vars rank σ

/-- **The strict rank invariant**: the value of every binding mentions only variables ranked
strictly below the bound variable. -/
abbrev Ranked (rank : Var → α) (σ : Subst) : Prop :=
  Mettapedia.Logic.Relation.StoreDependencies.Ranked (Image := fun _ => Atom) vars rank σ

/-- The variables ranked below `x` are out-closed. -/
abbrev BelowClosed (rank : Var → α) (σ : Subst) (x : Var) : Prop :=
  OutClosed σ fun y => rank y < rank x

/-- **The walk-free check.**  When the variables ranked below `x` are out-closed, a value
whose variables are all ranked below `x` does not reach `x`. -/
theorem not_reaches_of_belowClosed {rank : Var → α} {σ : Subst} {x : Var}
    (closed : BelowClosed rank σ x) {t : Atom} (below : ∀ y ∈ vars t, rank y < rank x) :
    ¬ Reaches σ t x :=
  fun reach => lt_irrefl _ (reaches_mem_of_outClosed closed below reach)

/-- Without an invariant: if every variable the value reaches is ranked below `x`, binding
`x` to it keeps an acyclic store acyclic. -/
theorem bind_acyclic_of_reach_below {rank : Var → α} {σ : Subst} (acyclic : Acyclic σ)
    {x : Var} {t : Atom} (below : ∀ y, Reaches σ t y → rank y < rank x) :
    Acyclic (bind σ x t) :=
  bind_acyclic_of_overapprox acyclic below (lt_irrefl _)

namespace WeaklyRanked

variable {rank : Var → α} {σ : Subst}

/-- **An order-respecting binding needs no walk.** -/
theorem not_reaches (weak : WeaklyRanked rank σ) {x : Var} {t : Atom}
    (below : ∀ y ∈ vars t, rank y < rank x) : ¬ Reaches σ t x :=
  not_reaches_of_belowClosed (weak.belowClosed x) below

/-- **Only an order-violating binding can close a cycle.** -/
theorem violates_of_reaches (weak : WeaklyRanked rank σ) {x : Var} {t : Atom}
    (reach : Reaches σ t x) : ∃ y ∈ vars t, ¬ rank y < rank x :=
  Classical.byContradiction fun respects =>
    weak.not_reaches (fun y member => Classical.byContradiction fun violates =>
      respects ⟨y, member, violates⟩) reach

/-- A bound variable whose value reaches `x` is not ranked below `x`. -/
theorem not_below_of_reaches (weak : WeaklyRanked rank σ) {x y : Var} {u : Atom}
    (bound : σ y = some u) (rest : Reaches σ u x) : ¬ rank y < rank x :=
  fun below => lt_irrefl _ (reaches_mem_of_outClosed (weak.belowClosed x)
    (fun w member => lt_of_le_of_lt (weak y u bound w member) below) rest)

end WeaklyRanked

/-- **A binding keeps the weak invariant exactly when its value's variables are ranked at
or below `x`.** -/
theorem weaklyRanked_bind_iff {rank : Var → α} {σ : Subst} (weak : WeaklyRanked rank σ)
    (x : Var) (t : Atom) :
    WeaklyRanked rank (bind σ x t) ↔ ∀ y ∈ vars t, rank y ≤ rank x := by
  refine ⟨fun after => after x t (bind_self σ x t), fun below z u bound => ?_⟩
  by_cases same : z = x
  · subst same
    rw [bind_self] at bound
    cases bound
    exact below
  · rw [bind_other σ t same] at bound
    exact weak z u bound

/-- `t` reaches `x` through bound variables not ranked below `x` only. -/
inductive ReachesAbove (rank : Var → α) (σ : Subst) (x : Var) : Atom → Prop
  | here {t : Atom} : x ∈ vars t → ReachesAbove rank σ x t
  | through {t u : Atom} {y : Var} : y ∈ vars t → ¬ rank y < rank x → σ y = some u →
      ReachesAbove rank σ x u → ReachesAbove rank σ x t

/-- **The walk of an order-violating binding may skip what is ranked below `x`.**  Under the
weak invariant every path to `x` passes only through variables not ranked below `x`, the
search bound of incremental topological ordering. -/
theorem WeaklyRanked.reaches_iff_above {rank : Var → α} {σ : Subst}
    (weak : WeaklyRanked rank σ) {x : Var} {t : Atom} :
    Reaches σ t x ↔ ReachesAbove rank σ x t := by
  constructor
  · intro reach
    induction reach with
    | here member => exact .here member
    | through member bound rest ih =>
        exact .through member (weak.not_below_of_reaches bound rest) bound ih
  · intro above
    induction above with
    | here member => exact .here member
    | through member _ bound _ ih => exact .through member bound ih

namespace Ranked

variable {rank : Var → α} {σ : Subst}

/-- Under the strict invariant a bound variable whose value reaches `x` is ranked above `x`:
a walk may skip `x`'s own rank too. -/
theorem above_of_reaches (ranked : Ranked rank σ) {x y : Var} {u : Atom}
    (bound : σ y = some u) (rest : Reaches σ u x) : rank x < rank y :=
  reaches_mem_of_outClosed (ranked.weaklyRanked.belowClosed y) (ranked y u bound) rest

theorem acyclic (ranked : Ranked rank σ) : Acyclic σ :=
  fun z u bound => WeaklyRanked.not_reaches ranked.weaklyRanked (ranked z u bound)

/-- An order-respecting binding keeps the strict invariant. -/
theorem bind (ranked : Ranked rank σ) {x : Var} {t : Atom}
    (below : ∀ y ∈ vars t, rank y < rank x) :
    Ranked rank (FreshFrameOccursCheck.bind σ x t) := by
  intro z u bound
  by_cases same : z = x
  · subst same
    rw [bind_self] at bound
    cases bound
    exact below
  · rw [bind_other σ t same] at bound
    exact ranked z u bound

/-- Ranks in a well-founded order make following bindings terminate.  This relies on
`ReadbackElision`'s `Acyclic` and `Dep` being `RegionVariableShunting`'s `Terminating` and
`Child` by definition, a consolidation left to the owners of those modules. -/
theorem terminating [WellFoundedLT α] (ranked : Ranked rank σ) : Terminating σ :=
  PeTTa.ReadbackElision.acyclic_of_rank rank fun z u y bound member => ranked z u bound y member

end Ranked

/-- **A binding keeps the strict invariant exactly when its value's variables are ranked
below `x`.** -/
theorem ranked_bind_iff {rank : Var → α} {σ : Subst} (ranked : Ranked rank σ) (x : Var)
    (t : Atom) : Ranked rank (bind σ x t) ↔ ∀ y ∈ vars t, rank y < rank x :=
  ⟨fun after => after x t (bind_self σ x t), ranked.bind⟩

end Ranks

/-- The variables the value of `x` reaches; empty when `x` is unbound. -/
def descendants (σ : Subst) (x : Var) : Set Var :=
  {y | ∃ u, σ x = some u ∧ Reaches σ u y}

/-- **Every acyclic store has ranks**: what each variable's value reaches, ordered by
strict inclusion. -/
theorem ranked_descendants {σ : Subst} (acyclic : Acyclic σ) : Ranked (descendants σ) σ := by
  intro z u bound y member
  have le : descendants σ y ≤ descendants σ z := by
    rintro w ⟨u', bound', reach⟩
    exact ⟨u, bound, .through member bound' reach⟩
  refine lt_of_le_of_ne le fun same => ?_
  have inside : y ∈ descendants σ z := ⟨u, bound, .here member⟩
  rw [← same] at inside
  obtain ⟨u', bound', reach⟩ := inside
  exact acyclic y u' bound' reach

/-- **A store is acyclic exactly when some rank orders it strictly.** -/
theorem acyclic_iff_ranked {σ : Subst} : Acyclic σ ↔ ∃ rank : Var → Set Var, Ranked rank σ :=
  ⟨fun acyclic => ⟨_, ranked_descendants acyclic⟩, fun ⟨_, ranked⟩ => ranked.acyclic⟩

/-! ## A walk that lowers ranks

An order of the variables can begin in any store: a variable without a place ranks at `⊤`
(`Maintained.start`).  A walk over a value then gives the value's variables, and all that they
reach, ranks below the variable about to be bound.  It passes by whatever ranks below that
variable already.  A large expression can have a rank of its own, which bounds the ranks of its
variables as if a variable stood for it (`RanksTerms`), so a later walk passes by it in one
step. -/

section Walk

variable {α : Type*} [Preorder α]

private theorem mem_varsList {v : Var} {es : List Atom} :
    v ∈ vars.varsList es ↔ ∃ e ∈ es, v ∈ vars e := by
  induction es with
  | nil => simp [vars.varsList]
  | cons e es ih => simp [vars.varsList, ih]

/-- The rank of an expression bounds the ranks of its variables. -/
def RanksTerms (termRank : Atom → α) (rank : Var → α) : Prop :=
  ∀ e, ∀ v ∈ vars e, rank v ≤ termRank e

/-- Reading `t` ends within `r`: at variables and expressions ranked at or below `r`, and at
terms without variables. -/
inductive ReadWithin (rank : Var → α) (termRank : Atom → α) (r : α) : Atom → Prop
  | var {v : Var} : rank v ≤ r → ReadWithin rank termRank r (.var v)
  | term {e : Atom} : termRank e ≤ r → ReadWithin rank termRank r e
  | closed {e : Atom} : vars e = [] → ReadWithin rank termRank r e
  | parts {es : List Atom} : (∀ e ∈ es, ReadWithin rank termRank r e) →
      ReadWithin rank termRank r (.expression es)

/-- What is read within `r` mentions only variables ranked at or below `r`, as soon as the ranks
of its subterms bound those of their variables. -/
theorem ReadWithin.vars_le {rank : Var → α} {termRank : Atom → α} {r : α} {t : Atom}
    (read : ReadWithin rank termRank r t)
    (ranks : ∀ e, sizeOf e ≤ sizeOf t → ∀ v ∈ vars e, rank v ≤ termRank e) :
    ∀ v ∈ vars t, rank v ≤ r := by
  induction read with
  | var le =>
      intro v member
      rw [vars, List.mem_singleton] at member
      exact member ▸ le
  | term le => exact fun v member => (ranks _ le_rfl v member).trans le
  | closed none =>
      intro v member
      rw [none] at member
      cases member
  | parts _ ih =>
      intro v member
      obtain ⟨e, inside, within⟩ := mem_varsList.mp member
      refine ih e inside (fun s small => ranks s (small.trans ?_)) v within
      have := List.sizeOf_lt_of_mem inside
      rw [Atom.expression.sizeOf_spec]
      omega

/-- Reading ends within `r` exactly when every variable ranks at or below `r`. -/
theorem readWithin_iff {rank : Var → α} {termRank : Atom → α} (ranks : RanksTerms termRank rank)
    {r : α} {t : Atom} : ReadWithin rank termRank r t ↔ ∀ v ∈ vars t, rank v ≤ r := by
  refine ⟨fun read => read.vars_le fun e _ => ranks e, fun le => ?_⟩
  induction size : sizeOf t using Nat.strong_induction_on generalizing t with
  | _ n ih =>
    cases t with
    | var v => exact .var (le v (List.mem_singleton_self _))
    | symbol s => exact .closed rfl
    | grounded g => exact .closed rfl
    | expression es =>
        refine .parts fun e inside =>
          ih (sizeOf e) ?_ (fun v within => le v (mem_varsList.mpr ⟨e, inside, within⟩)) rfl
        have := List.sizeOf_lt_of_mem inside
        rw [← size, Atom.expression.sizeOf_spec]
        omega

/-- **A walk may lower ranks where it has read.**  Ranks of variables only go down.  The value of
each variable whose rank changed was read within the new rank, and so were the elements of each
expression whose rank changed.  Then the new ranks order the store, and the new ranks of
expressions bound those of their variables.  One walk may use several ranks. -/
theorem lowered_by_walk {rank rank' : Var → α} {termRank termRank' : Atom → α} {σ : Subst}
    (weak : WeaklyRanked rank σ) (ranks : RanksTerms termRank rank)
    (lower : ∀ v, rank' v ≤ rank v)
    (values : ∀ z u, σ z = some u → rank' z ≠ rank z → ReadWithin rank' termRank' (rank' z) u)
    (elements : ∀ e, termRank' e ≠ termRank e →
      ∃ es, e = .expression es ∧ ∀ s ∈ es, ReadWithin rank' termRank' (termRank' e) s) :
    WeaklyRanked rank' σ ∧ RanksTerms termRank' rank' := by
  have terms : RanksTerms termRank' rank' := by
    intro e
    induction size : sizeOf e using Nat.strong_induction_on generalizing e with
    | _ n ih =>
      intro v member
      by_cases same : termRank' e = termRank e
      · rw [same]
        exact (lower v).trans (ranks e v member)
      · obtain ⟨es, rfl, read⟩ := elements e same
        obtain ⟨s, inside, within⟩ := mem_varsList.mp member
        refine (read s inside).vars_le (fun e' small => ih (sizeOf e') ?_ e' rfl) v within
        have := List.sizeOf_lt_of_mem inside
        rw [← size, Atom.expression.sizeOf_spec]
        omega
  exact ⟨(weak.lower_iff lower).mpr fun z u bound changed =>
    (values z u bound changed).vars_le fun e _ => terms e, terms⟩

/-- **A binding that a walk admits** closes no cycle, and the ranks order the new store. -/
theorem ReadWithin.admits {rank : Var → α} {termRank : Atom → α} {σ : Subst} {x : Var} {t : Atom}
    {r : α} (read : ReadWithin rank termRank r t) (weak : WeaklyRanked rank σ)
    (ranks : RanksTerms termRank rank) (below : r < rank x) :
    ¬ Reaches σ t x ∧ WeaklyRanked rank (bind σ x t) := by
  have le := read.vars_le fun e _ => ranks e
  exact ⟨weak.not_reaches fun y member => (le y member).trans_lt below,
    (weaklyRanked_bind_iff weak x t).mpr fun y member => (le y member).trans below.le⟩

/-- A walk down `t` meets `x`, passing by the variables and the expressions ranked below it. -/
inductive Meets (rank : Var → α) (termRank : Atom → α) (σ : Subst) (x : Var) : Atom → Prop
  | here : Meets rank termRank σ x (.var x)
  | value {y : Var} {u : Atom} : ¬ rank y < rank x → σ y = some u →
      Meets rank termRank σ x u → Meets rank termRank σ x (.var y)
  | element {es : List Atom} {e : Atom} : e ∈ es → ¬ termRank (.expression es) < rank x →
      Meets rank termRank σ x e → Meets rank termRank σ x (.expression es)

/-- A walk gets from a term to each of its variables that is not ranked below `x`. -/
theorem Meets.of_mem {rank : Var → α} {termRank : Atom → α} {σ : Subst} {x y : Var}
    (ranks : RanksTerms termRank rank) (notBelow : ¬ rank y < rank x)
    (onward : Meets rank termRank σ x (.var y)) :
    ∀ t, y ∈ vars t → Meets rank termRank σ x t := by
  intro t
  induction size : sizeOf t using Nat.strong_induction_on generalizing t with
  | _ n ih =>
    intro member
    cases t with
    | var v =>
        rw [vars, List.mem_singleton] at member
        exact member ▸ onward
    | expression es =>
        obtain ⟨e, inside, within⟩ := mem_varsList.mp member
        refine .element inside
          (fun below => notBelow ((ranks (.expression es) y member).trans_lt below))
          (ih (sizeOf e) ?_ e rfl within)
        have := List.sizeOf_lt_of_mem inside
        rw [← size, Atom.expression.sizeOf_spec]
        omega
    | symbol s => cases member
    | grounded g => cases member

/-- **The walk answers the occurs check exactly**, although it passes by every variable and every
expression ranked below `x`. -/
theorem WeaklyRanked.reaches_iff_meets {rank : Var → α} {termRank : Atom → α} {σ : Subst}
    (weak : WeaklyRanked rank σ) (ranks : RanksTerms termRank rank) {x : Var} {t : Atom} :
    Reaches σ t x ↔ Meets rank termRank σ x t := by
  constructor
  · intro reach
    induction weak.reaches_iff_above.mp reach with
    | here member => exact .of_mem ranks (lt_irrefl _) .here _ member
    | through member notBelow bound rest ih =>
        exact .of_mem ranks notBelow (.value notBelow bound (ih (weak.reaches_iff_above.mpr rest)))
          _ member
  · intro meets
    induction meets with
    | here => exact .here (List.mem_singleton_self _)
    | value _ bound _ ih => exact .through (List.mem_singleton_self _) bound ih
    | element inside _ _ ih =>
        cases ih with
        | here member => exact .here (mem_varsList.mpr ⟨_, inside, member⟩)
        | through member bound rest =>
            exact .through (mem_varsList.mpr ⟨_, inside, member⟩) bound rest

variable [OrderTop α]

/-- The ranks that a search keeps beside its store.  They begin in any store, and follow a walk,
a binding that they order, and the removal of bindings.  A variable can lose its place again if
whatever mentions it has none or loses it too, and an expression always can.  A search that knows an
expression by its address must take its place away before the address is used for another one. -/
inductive Maintained : Subst → (Var → α) → (Atom → α) → Prop
  | start (σ : Subst) : Maintained σ (fun _ => ⊤) (fun _ => ⊤)
  | walk {σ : Subst} {rank rank' : Var → α} {termRank termRank' : Atom → α} :
      Maintained σ rank termRank → (∀ v, rank' v ≤ rank v) →
      (∀ z u, σ z = some u → rank' z ≠ rank z → ReadWithin rank' termRank' (rank' z) u) →
      (∀ e, termRank' e ≠ termRank e →
        ∃ es, e = .expression es ∧ ∀ s ∈ es, ReadWithin rank' termRank' (termRank' e) s) →
      Maintained σ rank' termRank'
  | bind {σ : Subst} {rank : Var → α} {termRank : Atom → α} {x : Var} {t : Atom} :
      Maintained σ rank termRank → (∀ y ∈ vars t, rank y ≤ rank x) →
      Maintained (FreshFrameOccursCheck.bind σ x t) rank termRank
  | remove {σ τ : Subst} {rank : Var → α} {termRank : Atom → α} :
      Maintained τ rank termRank → (∀ z u, σ z = some u → τ z = some u) →
      Maintained σ rank termRank
  | forget {σ : Subst} {rank rank' : Var → α} {termRank termRank' : Atom → α} :
      Maintained σ rank termRank → (∀ v, rank' v = rank v ∨ rank' v = ⊤) →
      (∀ e, termRank' e = termRank e ∨ termRank' e = ⊤) →
      (∀ z u, σ z = some u → ∀ v ∈ vars u, rank' v ≠ rank v → rank' z = ⊤) →
      (∀ e, ∀ v ∈ vars e, rank' v ≠ rank v → termRank' e = ⊤) →
      Maintained σ rank' termRank'

namespace Maintained

variable {σ : Subst} {rank : Var → α} {termRank : Atom → α}

theorem invariants (kept : Maintained σ rank termRank) :
    WeaklyRanked rank σ ∧ RanksTerms termRank rank := by
  induction kept with
  | start σ => exact ⟨fun _ _ _ _ _ => le_rfl, fun _ _ _ => le_rfl⟩
  | walk _ lower values elements ih => exact lowered_by_walk ih.1 ih.2 lower values elements
  | bind _ below ih => exact ⟨(weaklyRanked_bind_iff ih.1 _ _).mpr below, ih.2⟩
  | remove _ sub ih => exact ⟨ih.1.of_sub sub, ih.2⟩
  | @forget σ rank rank' termRank termRank' _ places terms values elements ih =>
      have up : ∀ v, rank v ≤ rank' v := fun v => by
        rcases places v with same | top
        · rw [same]
        · rw [top]; exact le_top
      refine ⟨(ih.1.raise_iff up).mpr fun z u bound y member changed => ?_,
        fun e v member => ?_⟩
      · rw [values z u bound y member changed]
        exact le_top
      · by_cases same : rank' v = rank v
        · rcases terms e with kept | top
          · rw [same, kept]
            exact ih.2 e v member
          · rw [top]
            exact le_top
        · rw [elements e v member same]
          exact le_top

/-- **The occurs check needs only the walk**, whatever happened to the store before. -/
theorem reaches_iff_meets (kept : Maintained σ rank termRank) {x : Var} {t : Atom} :
    Reaches σ t x ↔ Meets rank termRank σ x t :=
  WeaklyRanked.reaches_iff_meets kept.invariants.1 kept.invariants.2

/-- A binding whose value was read within a rank below the variable's keeps an acyclic store
acyclic, and its ranks. -/
theorem admits (kept : Maintained σ rank termRank) {x : Var} {t : Atom} {r : α}
    (read : ReadWithin rank termRank r t) (below : r < rank x) :
    ¬ Reaches σ t x ∧ Maintained (FreshFrameOccursCheck.bind σ x t) rank termRank :=
  ⟨(read.admits kept.invariants.1 kept.invariants.2 below).1,
    .bind kept fun y member =>
      (read.vars_le (fun e _ => kept.invariants.2 e) y member).trans below.le⟩

/-- A variable without a place can take any value, and the ranks still order the store. -/
theorem bind_unplaced (kept : Maintained σ rank termRank) {x : Var} (unplaced : rank x = ⊤)
    (t : Atom) : Maintained (FreshFrameOccursCheck.bind σ x t) rank termRank :=
  .bind kept fun _ _ => by rw [unplaced]; exact le_top

end Maintained

end Walk

/-! ## Triangular batches

A scan remembers both targets and direct dependencies. It can certify a
batch in reverse even when writes must be published in their original
order. No bound on intermediate term size or unfolding is needed. -/

inductive Triangular : (Var → Prop) → List (Var × Atom) → Prop where
  | nil {seen} : Triangular seen []
  | cons {seen x t rest} (fresh : ¬ seen x) (avoids : x ∉ vars t)
      (next : Triangular (fun y => seen y ∨ y = x ∨ y ∈ vars t) rest) :
      Triangular seen ((x, t) :: rest)

/-- Every earlier target is left alone. Consequently all writes, including
the earliest, occur in the final acyclic store. -/
theorem Triangular.publishes {seen : Var → Prop} {writes : List (Var × Atom)}
    (batch : Triangular seen writes) {σ : Subst} (acyclic : Acyclic σ)
    (cover : Covers seen σ) :
    Acyclic (bindAll σ writes) ∧
    (∀ y, seen y → bindAll σ writes y = σ y) ∧
    ∀ x t, (x, t) ∈ writes → bindAll σ writes x = some t := by
  induction batch generalizing σ with
  | nil => exact ⟨acyclic, fun _ _ => rfl, by simp⟩
  | @cons seen x t rest fresh avoids next ih =>
    have step := bind_acyclic_of_covered acyclic cover fresh avoids
    have grows : Covers (fun y => seen y ∨ y = x ∨ y ∈ vars t) (bind σ x t) :=
      bind_preserves_covers (cover.mono fun _ hy => Or.inl hy) x
        (fun _ hy => Or.inr (Or.inr hy))
    obtain ⟨safe, stable, stored⟩ := ih step grows
    refine ⟨safe, ?_, ?_⟩
    · intro y hy
      exact (stable y (.inl hy)).trans (bind_other σ t fun e => fresh (e ▸ hy))
    · intro y u mem
      rcases List.mem_cons.mp mem with eq | later
      · cases eq
        exact (stable x (.inr (.inl rfl))).trans (bind_self σ x t)
      · exact stored y u later

/-- A batch may start inside an existing search. It suffices that the
old store binds neither the targets nor the variables in their images.
Old images may themselves point into the batch. Within the previously
unbound region every edge of every prefix descends in the batch rank,
so no path starting there can escape to an older edge. -/
theorem Triangular.acyclic_subbatch_in {writes : List (Var × Atom)}
    (batch : Triangular (fun _ => False) writes)
    {σ : Subst} (old : Acyclic σ)
    (free : ∀ w ∈ writes, σ w.1 = none ∧ ∀ y ∈ vars w.2, σ y = none)
    (part : List (Var × Atom)) (subset : ∀ w ∈ part, w ∈ writes) :
    Acyclic (bindAll σ part) ∧ ∀ z, σ z ≠ none → bindAll σ part z = σ z := by
  obtain ⟨safe, _, stored⟩ := batch.publishes (σ := fun _ => none)
    empty_acyclic (fun _ _ h => by contradiction)
  obtain ⟨rank, ordered⟩ := acyclic_iff_ranked.mp safe
  have build : ∀ (rows : List (Var × Atom)) {τ : Subst}, Acyclic τ →
      (∀ z u, τ z = some u → σ z = none → ∀ y ∈ vars u, σ y = none ∧ rank y < rank z) →
      (∀ w ∈ rows, w ∈ writes) →
      Acyclic (bindAll τ rows) ∧ ∀ z, σ z ≠ none → bindAll τ rows z = τ z := by
    intro rows
    induction rows with
    | nil => exact fun valid _ _ => ⟨valid, fun _ _ => rfl⟩
    | cons w tail ih =>
      obtain ⟨x, t⟩ := w
      intro τ valid inside incl
      have mem := incl (x, t) List.mem_cons_self
      have starts : ∀ y ∈ vars t, σ y = none ∧ rank y < rank x :=
        fun y h => ⟨(free _ mem).2 y h, ordered x t (stored x t mem) y h⟩
      have closed : OutClosed τ (fun y => σ y = none ∧ rank y < rank x) := by
        intro z u bound hz y hy
        obtain ⟨unbound, smaller⟩ := inside z u bound hz.1 y hy
        exact ⟨unbound, lt_trans smaller hz.2⟩
      have no : ¬ Reaches τ t x :=
        fun h => lt_irrefl _ (reaches_mem_of_outClosed closed starts h).2
      have step : ∀ z u, bind τ x t z = some u → σ z = none →
          ∀ y ∈ vars u, σ y = none ∧ rank y < rank z := by
        intro z u bound before
        by_cases same : z = x
        · subst z
          rw [bind_self] at bound
          cases bound
          exact starts
        · rw [bind_other _ _ same] at bound
          exact inside z u bound before
      obtain ⟨done, stable⟩ := ih (bind_acyclic_of_not_reaches valid no) step
        (fun w hw => incl w (List.mem_cons_of_mem _ hw))
      refine ⟨done, fun z bound => (stable z bound).trans (bind_other τ t ?_)⟩
      intro eq
      subst z
      exact bound (free _ mem).1
  exact build part old (fun z u bound absent => by rw [absent] at bound; cases bound) subset

/-- A certificate for one order justifies every prefix of any permutation.
In particular, inspecting a row of equations from the right need not
change which bindings the observer sees first. -/
theorem Triangular.acyclic_subbatch {writes : List (Var × Atom)}
    (batch : Triangular (fun _ => False) writes)
    (part : List (Var × Atom)) (subset : ∀ w ∈ part, w ∈ writes) :
    Acyclic (bindAll (fun _ => none) part) :=
  (batch.acyclic_subbatch_in empty_acyclic (fun _ _ => ⟨rfl, fun _ _ => rfl⟩) part subset).1

/-! ## Escape flags -/

section Escape

open Mettapedia.Languages.MeTTa.FrameEscapeOccursCheck (EscapeStore EscapeSound frameAt
  mentions mentions_of_mem)

variable {epochOf : Var → Option ℕ} {S : EscapeStore}

/-- The flags as one bit per epoch; a variable of no frame is always counted present. -/
def flagBits (escaped : ℕ → Bool) : Option ℕ → Bool
  | some e => escaped e
  | none => true

/-- **Escape flags are a single-hash bit summary keyed by the frame epoch.** -/
theorem escapeSound_iff_scopedCovers :
    EscapeSound epochOf S ↔
      ScopedCovers (fun _ => True) (bloomSummary epochOf (flagBits S.escaped)) S.σ := by
  constructor
  · intro sound z u bound v member _
    show flagBits S.escaped (epochOf v) = true
    cases epoch : epochOf v with
    | none => rfl
    | some e => exact sound e z u bound v member epoch
  · intro cover e z u bound v member inFrame
    have set : flagBits S.escaped (epochOf v) = true := cover z u bound v member trivial
    rw [show epochOf v = some e from inFrame] at set
    exact set

/-- **The constant-time check from the summary law**: the value need avoid only the target,
not its whole frame. -/
theorem unreachable_of_unescaped_summary (sound : EscapeSound epochOf S) {e : ℕ}
    (clear : S.escaped e = false) {target : Var} (owned : epochOf target = some e)
    {t : Atom} (absent : target ∉ vars t) : ¬ Reaches S.σ t target :=
  (sound e).not_reaches owned (by simp [clear]) absent

/-- The two-level rank of frame `e`: its variables at 1, all others at 0. -/
def frameLevel (epochOf : Var → Option ℕ) (e : ℕ) (v : Var) : ℕ :=
  if epochOf v = some e then 1 else 0

/-- **The frame law's premise is the weak rank invariant at the two-level rank, exactly.** -/
theorem outClosed_iff_weaklyRanked (epochOf : Var → Option ℕ) (e : ℕ) (σ : Subst) :
    OutClosed σ (fun v => ¬ frameAt epochOf e v) ↔ WeaklyRanked (frameLevel epochOf e) σ := by
  constructor
  · intro closed z u bound y member
    by_cases hz : epochOf z = some e
    · show (if epochOf y = some e then 1 else 0) ≤ (if epochOf z = some e then 1 else 0)
      rw [ite_eq_left hz]
      split <;> omega
    · have hy : frameLevel epochOf e y = 0 := ite_eq_right (closed z u bound hz y member)
      have hz' : frameLevel epochOf e z = 0 := ite_eq_right hz
      omega
  · intro weak z u bound outside y member inFrame
    have h := weak z u bound y member
    have hy : frameLevel epochOf e y = 1 := ite_eq_left inFrame
    have hz : frameLevel epochOf e z = 0 := ite_eq_right outside
    omega

/-- **The constant-time check is the weak rank law** at the two-level rank. -/
theorem unreachable_of_unescaped_weak (sound : EscapeSound epochOf S) {e : ℕ}
    (clear : S.escaped e = false) {target : Var} (owned : epochOf target = some e) {t : Atom}
    (avoids : Avoids (frameAt epochOf e) t) : ¬ Reaches S.σ t target :=
  WeaklyRanked.not_reaches ((outClosed_iff_weaklyRanked epochOf e S.σ).mp
      (FrameFresh.outClosed (sound.frameFresh clear)))
    fun y member => by
      have hy : frameLevel epochOf e y = 0 := ite_eq_right (avoids y member)
      have ht : frameLevel epochOf e target = 1 := ite_eq_left owned
      omega

end Escape

/-! ## Rollback of bindings, summary bits and ranks -/

/-- The components of a binding store with a summary and ranks. -/
inductive Key (ι : Type) where
  | binding (x : Var)
  | bit (i : ι)
  | rank (x : Var)
  deriving DecidableEq

/-- The type of each component. -/
@[reducible] def Value (ι α : Type) : Key ι → Type
  | .binding _ => Option Atom
  | .bit _ => Bool
  | .rank _ => α

section Store

open Mettapedia.Machines.MarkedUndoLog

variable {ι α : Type}

/-- The bindings of a store. -/
def bindings (s : (k : Key ι) → Value ι α k) : Subst := fun x => s (.binding x)

/-- The summary bits of a store. -/
def bits (s : (k : Key ι) → Value ι α k) : ι → Bool := fun i => s (.bit i)

/-- The ranks of a store. -/
def ranks (s : (k : Key ι) → Value ι α k) : Var → α := fun x => s (.rank x)

/-- **Rollback restores the summary and the ranks with the bindings**: after any history since
the mark of logged writes, inner rollbacks and early resets, a summary sound for the bindings at
the mark, and ranks ordering them, hold again after rolling back to the mark. -/
theorem invariants_restored [DecidableEq ι] [Preorder α] {scope : Var → Prop}
    {hash : Var → ι} {L L' : Logged.Keyed (Value ι α)}
    (history : Relation.ReflTransGen (Logged.NestedStep Sigma.fst Logged.restore L.log.length) L L')
    (covered : ScopedCovers scope (bloomSummary hash (bits L.store)) (bindings L.store))
    (ranked : Ranked (ranks L.store) (bindings L.store)) :
    ScopedCovers scope (bloomSummary hash (bits (L'.rollback Logged.restore L.log.length).store))
        (bindings (L'.rollback Logged.restore L.log.length).store) ∧
      Ranked (ranks (L'.rollback Logged.restore L.log.length).store)
        (bindings (L'.rollback Logged.restore L.log.length).store) := by
  rw [Logged.NestedStep.rollback_restores Logged.restore_keyed.toLocalUndo Function.injective_id
    history]
  exact ⟨covered, ranked⟩

end Store

/-! ## Controls -/

namespace Controls

open Mettapedia.Languages.MeTTa.FreshFrameOccursCheck.Controls (pairFrame twoBitHash selfLoop)

/-! ### A chain of equations solved in two orders -/

def link0 : Atom := .expression [.symbol "step", .var "P0", .var "X1"]
def link1 : Atom := .expression [.symbol "step", .var "P1", .symbol "z"]

/-- `X1 = (step P1 X0)` in place of the end `z`: the chain closes into a cycle. -/
def closing : Atom := .expression [.symbol "step", .var "P1", .var "X0"]

/-- The scan accepts the chain from the end. Adding the missing
back edge makes that same scan reject it. -/
theorem triangular_chain :
    Triangular (fun _ => False) [("X1", link1), ("X0", link0)] ∧
    ¬ Triangular (fun _ => False) [("X1", closing), ("X0", link0)] := by
  constructor
  · exact .cons (by decide) (by decide) (.cons (by decide) (by decide) .nil)
  · intro cycle
    cases cycle with
    | cons _ _ tail =>
      cases tail with
      | cons fresh _ _ => exact fresh (.inr (.inr (by decide)))

/-- A previously stored variable may refer into the new chain. -/
theorem triangular_incoming :
    Acyclic (bindAll (bind (fun _ => none) "old" (.var "X0"))
      [("X0", link0), ("X1", link1)]) := by
  refine (triangular_chain.1.acyclic_subbatch_in ?_ ?_ _ ?_).1
  · exact bind_acyclic_of_not_reaches empty_acyclic (not_reaches_empty (by decide))
  · intro w hw
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl <;> simp [link0, link1, vars, vars.varsList, FreshFrameOccursCheck.bind]
  · simp [or_comm]

/-- Testing only the targets misses the old edge from P0 back to X0. -/
theorem triangular_old_dependency :
    let σ := bind (fun _ => none) "P0" (.var "X0")
    Acyclic σ ∧ σ "X0" = none ∧ σ "X1" = none ∧
      ¬ Acyclic (bindAll σ [("X1", link1), ("X0", link0)]) := by
  intro σ
  refine ⟨bind_acyclic_of_not_reaches empty_acyclic (not_reaches_empty (by decide)),
    by decide, by decide, ?_⟩
  intro ok
  exact ok "X0" link0 (by decide)
    (.through (x := "P0") (u := .var "X0") (by decide) (by decide) (.here (by decide)))

/-- Ranks that follow the equations: each `X i` above the variables of its value. -/
def chainRank (v : Var) : ℕ := if v = "X0" then 2 else if v = "X1" then 1 else 0

/-- Ranks by creation: `X0`, then `X1`, then the `P`s. -/
def ageRank (v : Var) : ℕ := if v = "X0" then 0 else if v = "X1" then 1 else 2

theorem ranked_empty {α : Type*} [Preorder α] (rank : Var → α) :
    Ranked rank (fun _ => none) :=
  fun _ _ bound => by cases bound

/-- **Ranks that follow the equations need no walk, in either order of solving.** -/
theorem chain_ranked_both_orders :
    Ranked chainRank (bind (bind (fun _ => none) "X0" link0) "X1" link1) ∧
      Ranked chainRank (bind (bind (fun _ => none) "X1" link1) "X0" link0) :=
  ⟨((ranked_empty chainRank).bind (by decide)).bind (by decide),
    ((ranked_empty chainRank).bind (by decide)).bind (by decide)⟩

/-- The ranked chain terminates. -/
theorem chain_terminates : Terminating (bind (bind (fun _ => none) "X0" link0) "X1" link1) :=
  chain_ranked_both_orders.1.terminating

/-- **Creation-order ranks make every binding of the chain violate**, so each one needs a
walk. -/
theorem age_ranks_violate :
    ¬ (∀ y ∈ vars link0, ageRank y < ageRank "X0") ∧
      ¬ (∀ y ∈ vars link1, ageRank y < ageRank "X1") := by
  decide

/-- **A walk's work depends on the order**, in a two-equation illustration.  In source order
`X1 := link1` comes after `X0 := link0`, and `link1` reaches only its own variables.  In
reverse order `X0 := link0` comes after `X1 := link1`, and `link0` reaches `P1`, which it does
not mention, through the binding of `X1`. -/
theorem walk_depends_on_order :
    (∀ y, Reaches (bind (fun _ => none) "X0" link0) link1 y → y ∈ vars link1) ∧
      Reaches (bind (fun _ => none) "X1" link1) link0 "P1" ∧ ("P1" : Var) ∉ vars link0 := by
  refine ⟨fun y reach => reaches_unbound (fun v member => ?_) reach,
    .through (by decide) (bind_self _ _ _) (.here (by decide)), by decide⟩
  rw [show v = "P1" by simpa [link1, vars, vars.varsList] using member]
  exact bind_other _ _ (by decide)

/-- **Closing the chain violates the order**: the closing value reaches `X1` through `X0`,
and it mentions `X0`, ranked above `X1`. -/
theorem closing_violates :
    Reaches (bind (fun _ => none) "X0" link0) closing "X1" ∧
      ¬ (∀ y ∈ vars closing, chainRank y < chainRank "X1") :=
  ⟨.through (by decide) (bind_self _ _ _) (.here (by decide)), by decide⟩

/-- **The closing path stays out of what is ranked below `X1`**: it passes through `X0`. -/
theorem closing_path_above :
    ReachesAbove chainRank (bind (fun _ => none) "X0" link0) "X1" closing :=
  (WeaklyRanked.reaches_iff_above
    ((ranked_empty chainRank).bind (by decide)).weaklyRanked).mp closing_violates.1

/-- `x` above every other variable. -/
def xOnTop (v : Var) : ℕ := if v = "x" then 1 else 0

/-- `x` above `a` above every other variable. -/
def xOverA (v : Var) : ℕ := if v = "x" then 2 else if v = "a" then 1 else 0

def fa : Atom := .expression [.symbol "f", .var "a"]
def gb : Atom := .expression [.symbol "g", .var "b"]

/-- **Skipping the variables below `x` needs the invariant.**  After `a := (h x)` with `a`
ranked below `x`, the store is not ranked: `a` reaches `x`, but through no variable outside
what is ranked below `x`. -/
theorem pruning_needs_ranks :
    Reaches (bind (fun _ => none) "a" cycleValue) (.var "a") "x" ∧
      ¬ ReachesAbove xOnTop (bind (fun _ => none) "a" cycleValue) "x" (.var "a") := by
  refine ⟨.through (by decide) (bind_self _ _ _) (.here (by decide)), fun above => ?_⟩
  cases above with
  | here member => exact absurd member (by decide)
  | @through _ _ y member notBelow _ _ =>
      rw [show y = "a" by simpa [vars] using member] at notBelow
      exact notBelow (by decide)

/-- **Controls for `bind_acyclic_of_reach_below`.**  After `a := (g b)`, everything `(f a)`
reaches is ranked below `x` by `xOverA`, so `x := (f a)` needs no walk.  After `a := (h x)`
the variables of `(f a)` are ranked below `x` by `xOnTop` but what it reaches is not, and
`x := (f a)` closes a cycle: the law needs what the value reaches, not only its variables. -/
theorem reach_below_controls :
    Acyclic (bind (bind (fun _ => none) "a" gb) "x" fa) ∧
      (∀ y ∈ vars fa, xOnTop y < xOnTop "x") ∧
      ¬ (∀ y, Reaches (bind (fun _ => none) "a" cycleValue) fa y → xOnTop y < xOnTop "x") ∧
      ¬ Acyclic (bind (bind (fun _ => none) "a" cycleValue) "x" fa) := by
  have ranked : Ranked xOverA (bind (fun _ => none) "a" gb) :=
    (ranked_empty xOverA).bind (by decide)
  have path : Reaches (bind (fun _ => none) "a" cycleValue) fa "x" :=
    .through (by decide) (bind_self _ _ _) (.here (by decide))
  exact ⟨bind_acyclic_of_reach_below (rank := xOverA) ranked.acyclic fun _ reach =>
      reaches_mem_of_outClosed (ranked.weaklyRanked.belowClosed "x") (by decide) reach,
    by decide, fun below => absurd (below "x" path) (by decide),
    not_acyclic_bind_of_reaches path⟩

/-- **The weak invariant alone does not make a store acyclic**: a binding to a variable of
the bound variable's own rank needs the walk. -/
theorem weakly_ranked_cycle :
    WeaklyRanked (fun _ : Var => (0 : ℕ)) selfLoop ∧ ¬ Acyclic selfLoop :=
  ⟨fun _ _ _ _ _ => le_refl _,
    FreshFrameOccursCheck.Controls.scopedCovers_iff_needs_acyclic.2.2⟩

/-- The canonical ranks of the chain: what each value reaches. -/
theorem chain_ranked_by_descendants :
    Ranked (descendants (bind (bind (fun _ => none) "X0" link0) "X1" link1))
      (bind (bind (fun _ => none) "X0" link0) "X1" link1) :=
  ranked_descendants chain_ranked_both_orders.1.acyclic

/-- No rank orders `x := (h x)`. -/
theorem self_binding_unranked :
    ¬ ∃ rank : Var → Set Var, Ranked rank (bind (fun _ => none) "x" cycleValue) :=
  fun ranked => acyclic_iff_ranked.mpr ranked "x" cycleValue (bind_self _ _ _)
    (.here (by decide))

open Mettapedia.GSLT.LanguageDef.RegionVariableShunting.Canary
  (primed acyclic_infinite_store_does_not_terminate)

/-- **Termination needs a well-founded order.**  Ranked by minus its length, every variable
of `primed` is bound to a variable ranked below it, yet following bindings never ends. -/
theorem integer_ranks_do_not_terminate :
    Ranked (fun v : Var => -(v.length : ℤ)) primed ∧ ¬ Terminating primed := by
  refine ⟨fun z u bound y member => ?_, acyclic_infinite_store_does_not_terminate.2⟩
  simp only [primed, Option.some.injEq] at bound
  subst bound
  rw [show y = z ++ "'" by simpa [vars] using member]
  show -((z ++ "'").length : ℤ) < -(z.length : ℤ)
  rw [String.length_append]
  have prime : ("'" : String).length = 1 := by decide
  omega

/-! ### Escape flags -/

open Mettapedia.Languages.MeTTa.FrameEscapeOccursCheck (EscapeSound mentions)
open Mettapedia.Languages.MeTTa.FrameEscapeOccursCheck.Controls (epochX start start_sound
  escaped_frame_control)

/-- **Controls for `escapeSound_iff_scopedCovers`.**  The start store, flags clear, is a
scoped summary; after `q := (h x)` with the flags still clear it is not. -/
theorem flag_summary_controls :
    ScopedCovers (fun _ => True) (bloomSummary epochX (flagBits start.escaped)) start.σ ∧
      ¬ ScopedCovers (fun _ => True) (bloomSummary epochX (flagBits fun _ => false))
        (start.bind epochX "q" cycleValue).σ :=
  ⟨escapeSound_iff_scopedCovers.mp start_sound,
    fun cover => escaped_frame_control.2.2.2 (escapeSound_iff_scopedCovers.mpr cover)⟩

/-- **A value that is stored for good outlives the flag.**  The logged write `p := (h x)` sets the flag
of the frame of `x`.  Then `q := (h x)` is stored without a record.  Rolling back clears the flag, and
`q` still mentions the frame: `(k q)` avoids it and reaches `x`. -/
theorem stored_for_good_outlives_flag :
    let L := FrameEscapeOccursCheck.Logged.bind epochX ⟨start, []⟩ "p" cycleValue
    let S := (FrameEscapeOccursCheck.Logged.rollback
      ⟨L.store.bind epochX "q" cycleValue, L.log⟩ 0).store
    S.escaped 0 = false ∧ mentions epochX (.expression [.symbol "k", .var "q"]) 0 = false ∧
      Reaches S.σ (.expression [.symbol "k", .var "q"]) "x" ∧ ¬ EscapeSound epochX S := by
  intro L S
  have clear : S.escaped 0 = false := by decide
  have reach : Reaches S.σ (.expression [.symbol "k", .var "q"]) "x" :=
    .through (x := "q") (u := cycleValue) (by decide) rfl (.here (by decide))
  exact ⟨clear, by decide, reach, fun sound =>
    FrameEscapeOccursCheck.unreachable_of_unescaped epochX sound clear
      FrameEscapeOccursCheck.Controls.epochX_x (by decide) reach⟩

/-- Frame 0 holds `x` and `w`. -/
def epochXW (v : Var) : Option ℕ := if v = "x" ∨ v = "w" then some 0 else none

/-- **The value need avoid only the target.**  With frame 0 holding `x` and `w`, its flag
clear and `q := leaf`, the value `(k w q)` mentions the frame, so
`FrameEscapeOccursCheck.unreachable_of_unescaped` does not apply, yet the summary law shows that it does not reach `x`. -/
theorem summary_check_avoids_only_target :
    mentions epochXW (.expression [.symbol "k", .var "w", .var "q"]) 0 = true ∧
      ¬ Reaches (bind (fun _ => none) "q" (.symbol "leaf"))
        (.expression [.symbol "k", .var "w", .var "q"]) "x" := by
  refine ⟨by decide, unreachable_of_unescaped_summary (epochOf := epochXW) (e := 0)
    (S := ⟨bind (fun _ => none) "q" (.symbol "leaf"), fun _ => false⟩)
    (escapeSound_iff_scopedCovers.mpr ((scopedCovers_bind_iff (fun _ _ none => by cases none)
      "q" _).mpr fun v member _ => by simp [vars] at member)) rfl (by decide) (by decide)⟩

/-- **Weakly, not strictly.**  After the outer binding `q := r` no bound value mentions the
frame of `x`, so its flag stays clear; the two-level rank orders the store weakly, as
`outClosed_iff_weaklyRanked` says it must, but not strictly, since `q` and `r` share rank 0. -/
theorem unescaped_store_weakly_ranked :
    EscapeSound epochX ⟨bind (fun _ => none) "q" (.var "r"), fun _ => false⟩ ∧
      WeaklyRanked (frameLevel epochX 0) (bind (fun _ => none) "q" (.var "r")) ∧
      ¬ Ranked (frameLevel epochX 0) (bind (fun _ => none) "q" (.var "r")) := by
  have sound : EscapeSound epochX ⟨bind (fun _ => none) "q" (.var "r"), fun _ => false⟩ :=
    escapeSound_iff_scopedCovers.mpr ((scopedCovers_bind_iff (fun _ _ none => by cases none)
      "q" _).mpr fun v member _ => by rw [show v = "r" by simpa [vars] using member]; decide)
  exact ⟨sound, (outClosed_iff_weaklyRanked epochX 0 _).mp
      (FrameFresh.outClosed (sound.frameFresh (e := 0) rfl)),
    fun ranked => absurd (ranked "q" (.var "r") (bind_self _ _ _) "r" (by decide)) (by decide)⟩

/-- **The two flag relaxations do not combine.**  After the binding `x1 := (f x2)` inside the
frame `{x1, x2}` no outer binding mentions the frame, as the relaxed flag rule allows; the
value `(k x1)` avoids the target `x2`, yet `x2 := (k x1)` closes a cycle. -/
theorem relaxed_flag_breaks_target_only_check :
    OutClosed (bind (fun _ => none) "x1" (.expression [.symbol "f", .var "x2"]))
        (fun v => ¬ pairFrame v) ∧
      ("x2" : Var) ∉ vars (.expression [.symbol "k", .var "x1"]) ∧
      ¬ Acyclic (bind (bind (fun _ => none) "x1" (.expression [.symbol "f", .var "x2"])) "x2"
        (.expression [.symbol "k", .var "x1"])) :=
  ⟨FreshFrameOccursCheck.Controls.intra_frame_binding_control.2, by decide,
    not_acyclic_bind_of_reaches (.through (by decide) (bind_self _ _ _) (.here (by decide)))⟩

/-! ### Rollback -/

open Mettapedia.Machines.MarkedUndoLog

/-- The empty store: nothing bound, no bit set, every rank 0. -/
def emptyStore : (k : Key Bool) → Value Bool ℕ k
  | .binding _ => (none : Option Atom)
  | .bit _ => false
  | .rank _ => (0 : ℕ)

/-- After a mark at the empty store: `q := (h x)`, and the bit of `x` set. -/
def afterMark : Logged.Keyed (Value Bool ℕ) :=
  ((⟨emptyStore, []⟩ : Logged.Keyed (Value Bool ℕ)).write (.binding "q")
    (some cycleValue)).write (.bit (twoBitHash "x")) true

/-- **Rollback restores the summary.**  The write after the mark set the bit of `x`; rolling
back clears it together with the binding, and the filter certifies `x` again. -/
theorem summary_restored_control :
    bits afterMark.store (twoBitHash "x") = true ∧
      ¬ bloomSummary twoBitHash (bits (afterMark.rollback Logged.restore 0).store) "x" ∧
      bindings (afterMark.rollback Logged.restore 0).store = fun _ => none := by
  have back : afterMark.rollback Logged.restore 0 = ⟨emptyStore, []⟩ :=
    Logged.NestedStep.rollback_restores Logged.restore_keyed.toLocalUndo Function.injective_id
      (.tail (.single (.write _ _ _)) (.write _ _ _))
  rw [back]
  exact ⟨by decide, by decide, rfl⟩

def admitted : Atom := .expression [.symbol "f", .var "y"]
def closingBack : Atom := .expression [.symbol "g", .var "x"]

/-- The ranks after raising `x` to admit `x := (f y)`. -/
def raisedRank (v : Var) : ℕ := if v = "x" then 2 else if v = "y" then 1 else 0

/-- The ranks with `x` back at 0. -/
def restoredRank (v : Var) : ℕ := if v = "y" then 1 else 0

/-- **Ranks restored without the binding they admitted.**  Raised to rank 2, `x` admitted
`x := (f y)`.  Undoing that binding and keeping the raised ranks is sound.  Restoring the old
ranks but keeping the binding breaks the invariant, and the rank check then admits
`y := (g x)`, which closes the cycle `y → x → y`. -/
theorem restored_ranks_admit_cycle :
    Ranked raisedRank (bind (fun _ => none) "x" admitted) ∧
      Ranked raisedRank (fun _ => none) ∧
      ¬ Ranked restoredRank (bind (fun _ => none) "x" admitted) ∧
      (∀ v ∈ vars closingBack, restoredRank v < restoredRank "y") ∧
      ¬ Acyclic (bind (bind (fun _ => none) "x" admitted) "y" closingBack) := by
  have raised : Ranked raisedRank (bind (fun _ => none) "x" admitted) :=
    (ranked_empty raisedRank).bind (by decide)
  exact ⟨raised, raised.of_sub (fun _ _ bound => by cases bound),
    fun ranked => absurd (ranked "x" admitted (bind_self _ _ _) "y" (by decide)) (by decide),
    by decide,
    not_acyclic_bind_of_reaches (.through (by decide) (bind_self _ _ _) (.here (by decide)))⟩

/-- **Keeping the newer ranks after an overwrite is unsound.**  At the mark `x := (f y)`, with
`x` at 2 and `y` at 1.  After it `x := leaf` overwrote that binding and `x` dropped to 0: the
newer ranks order the newer bindings.  Restoring only the bindings brings back `x := (f y)`,
which the newer ranks do not order, and they then admit `y := (g x)`, which closes a cycle. -/
theorem newer_ranks_unsound_after_overwrite :
    Ranked raisedRank (bind (fun _ => none) "x" admitted) ∧
      Ranked restoredRank (bind (bind (fun _ => none) "x" admitted) "x" (.symbol "leaf")) ∧
      ¬ Ranked restoredRank (bind (fun _ => none) "x" admitted) ∧
      (∀ v ∈ vars closingBack, restoredRank v < restoredRank "y") ∧
      ¬ Acyclic (bind (bind (fun _ => none) "x" admitted) "y" closingBack) := by
  obtain ⟨raised, _, unranked, admits, cycle⟩ := restored_ranks_admit_cycle
  refine ⟨raised, fun z u bound y member => ?_, unranked, admits, cycle⟩
  by_cases same : z = "x"
  · subst same
    rw [bind_self] at bound
    cases bound
    simp [vars] at member
  · rw [bind_other _ _ same, bind_other _ _ same] at bound
    cases bound

/-- After the overwrite the restored bindings are not among the newer ones, so
`StoreDependencies.Ranked.of_sub` does not apply. -/
theorem restored_not_sub :
    ¬ ∀ z u, bind (fun _ => none) "x" admitted z = some u →
      bind (bind (fun _ => none) "x" admitted) "x" (.symbol "leaf") z = some u := by
  intro sub
  have overwritten := sub "x" admitted (bind_self _ _ _)
  rw [bind_self] at overwritten
  cases overwritten

/-! ### A walk that lowers ranks -/

/-- The store after `a := (g b)`, and then a walk down `(f a)` for `x`: what it reads gets rank
0, and all else has no place. -/
def walkedRank (v : Var) : WithTop ℕ := if v = "a" ∨ v = "b" then (0 : ℕ) else ⊤

theorem walked : Maintained (bind (fun _ => none) "a" gb) walkedRank fun _ => ⊤ := by
  refine .walk (.start _) (fun _ => le_top) (fun z u bound _ => ?_)
    (fun e changed => absurd rfl changed)
  by_cases same : z = "a"
  · subst same
    rw [bind_self] at bound
    cases bound
    refine .parts fun e member => ?_
    simp only [List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with rfl | rfl
    · exact .closed rfl
    · exact .var (by decide)
  · rw [bind_other _ _ same] at bound
    cases bound

/-- **The walk admits `x := (f a)` and then finds the cycle.**  After it, `b := (h x)` would close
a cycle through `x` and `a`.  The walk down `(h x)` for `b` meets it, since `x` has no place. -/
theorem walk_controls :
    ¬ Reaches (bind (fun _ => none) "a" gb) fa "x" ∧
      Maintained (bind (bind (fun _ => none) "a" gb) "x" fa) walkedRank (fun _ => ⊤) ∧
      Meets walkedRank (fun _ => ⊤) (bind (bind (fun _ => none) "a" gb) "x" fa) "b"
        cycleValue := by
  have read : ReadWithin walkedRank (fun _ => ⊤) (0 : ℕ) fa := by
    refine .parts fun e member => ?_
    simp only [List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with rfl | rfl
    · exact .closed rfl
    · exact .var (by decide)
  obtain ⟨absent, kept⟩ := walked.admits read (x := "x") (by decide)
  exact ⟨absent, kept, kept.reaches_iff_meets.mp
    (.through (x := "x") (by decide) (bind_self _ _ _)
      (.through (x := "a") (by decide) (by rw [bind_other _ _ (by decide), bind_self])
        (.here (by decide))))⟩

def ha : Atom := .expression [.symbol "h", .var "a"]

/-- The ranks after the walk, but `b` has lost its place. -/
def forgotten (v : Var) : WithTop ℕ := if v = "a" then (0 : ℕ) else ⊤

/-- **A variable may not lose its place alone.**  After `a := (g b)` and the walk down `(f a)` both `a`
and `b` have a place.  If `b` loses its place and `a` keeps one, the walk down `(h a)` for `b` passes
by `a`, and misses the cycle that `b := (h a)` closes. -/
theorem forgotten_alone :
    Reaches (bind (fun _ => none) "a" gb) ha "b" ∧
      Meets walkedRank (fun _ => ⊤) (bind (fun _ => none) "a" gb) "b" ha ∧
      ¬ Meets forgotten (fun _ => ⊤) (bind (fun _ => none) "a" gb) "b" ha ∧
      ¬ Maintained (bind (fun _ => none) "a" gb) forgotten (fun _ => ⊤) := by
  have reach : Reaches (bind (fun _ => none) "a" gb) ha "b" :=
    .through (x := "a") (by decide) (bind_self _ _ _) (.here (by decide))
  have missed : ¬ Meets forgotten (fun _ => ⊤) (bind (fun _ => none) "a" gb) "b" ha := fun meets => by
    cases meets with
    | element inside _ inner =>
      simp only [List.mem_cons, List.not_mem_nil, or_false] at inside
      rcases inside with rfl | rfl
      · cases inner
      · generalize same : Atom.var "a" = t at inner
        cases inner with
        | here => exact absurd (Atom.var.inj same) (by decide)
        | value notBelow _ _ =>
          obtain rfl := Atom.var.inj same
          exact notBelow (by decide)
        | element _ _ _ => cases same
  exact ⟨reach, walked.reaches_iff_meets.mp reach, missed,
    fun kept => missed (kept.reaches_iff_meets.mp reach)⟩

/-- `x` above `a` above `b`. -/
def abovePassed (v : Var) : ℕ :=
  if v = "x" then 3 else if v = "a" then 2 else if v = "b" then 1 else 0

/-- The same with `a` lowered below `b`. -/
def tooLow (v : Var) : ℕ := if v = "x" then 3 else if v = "b" then 1 else 0

/-- **A walk may not lower a rank below what it passed by.**  With `a := (g b)`, a walk for `x`
that reads `a` may pass by `b`, which ranks at 1, but `a` must then stay at 1 or above.  Lowered
to 0 it no longer orders the store.  The binding `b := (h a)` then looks harmless, since `a` ranks
below `b`, and closes a cycle. -/
theorem lowered_past_passed :
    WeaklyRanked abovePassed (bind (fun _ => none) "a" gb) ∧
      (∀ v, tooLow v ≤ abovePassed v) ∧
      ¬ WeaklyRanked tooLow (bind (fun _ => none) "a" gb) ∧
      (∀ y ∈ vars (.expression [.symbol "h", .var "a"]), tooLow y < tooLow "b") ∧
      ¬ Acyclic (bind (bind (fun _ => none) "a" gb) "b" (.expression [.symbol "h", .var "a"])) := by
  refine ⟨((ranked_empty abovePassed).bind (by decide)).weaklyRanked, fun v => ?_,
    fun weak => absurd (weak "a" gb (bind_self _ _ _) "b" (by decide)) (by decide), by decide,
    not_acyclic_bind_of_reaches
      (.through (x := "a") (by decide) (bind_self _ _ _) (.here (by decide)))⟩
  unfold tooLow abovePassed
  split_ifs <;> omega

/-- **The rank of an expression must bound its variables.**  With `a := (h x)` and `a` ranked
above `x`, the ranks order the store.  If the expression `(f a)` ranks below `x` all the same, a
walk passes by it and misses the way to `x`. -/
theorem term_rank_must_bound :
    WeaklyRanked (fun v : Var => if v = "a" then 2 else if v = "x" then 1 else 0)
        (bind (fun _ => none) "a" cycleValue) ∧
      ¬ RanksTerms (fun _ => 0) (fun v : Var => if v = "a" then 2 else if v = "x" then 1 else 0) ∧
      Reaches (bind (fun _ => none) "a" cycleValue) fa "x" ∧
      ¬ Meets (fun v : Var => if v = "a" then 2 else if v = "x" then 1 else 0) (fun _ => 0)
        (bind (fun _ => none) "a" cycleValue) "x" fa := by
  refine ⟨((ranked_empty _).bind (by decide)).weaklyRanked,
    fun ranks => absurd (ranks fa "a" (by decide)) (by decide),
    .through (by decide) (bind_self _ _ _) (.here (by decide)), fun meets => ?_⟩
  cases meets with
  | element _ notBelow _ => exact notBelow (by decide)

end Controls

#print axioms WeaklyRanked.not_reaches
#print axioms WeaklyRanked.violates_of_reaches
#print axioms WeaklyRanked.reaches_iff_above
#print axioms weaklyRanked_bind_iff
#print axioms bind_acyclic_of_reach_below
#print axioms Ranked.above_of_reaches
#print axioms Ranked.acyclic
#print axioms Ranked.terminating
#print axioms ranked_bind_iff
#print axioms acyclic_iff_ranked
#print axioms Triangular.publishes
#print axioms Triangular.acyclic_subbatch_in
#print axioms Triangular.acyclic_subbatch
#print axioms Controls.triangular_incoming
#print axioms Controls.triangular_old_dependency
#print axioms escapeSound_iff_scopedCovers
#print axioms unreachable_of_unescaped_summary
#print axioms outClosed_iff_weaklyRanked
#print axioms unreachable_of_unescaped_weak
#print axioms Controls.stored_for_good_outlives_flag
#print axioms invariants_restored
#print axioms readWithin_iff
#print axioms lowered_by_walk
#print axioms ReadWithin.admits
#print axioms WeaklyRanked.reaches_iff_meets
#print axioms Maintained.invariants
#print axioms Maintained.reaches_iff_meets
#print axioms Maintained.admits
#print axioms Controls.walk_controls
#print axioms Controls.forgotten_alone
#print axioms Controls.lowered_past_passed
#print axioms Controls.term_rank_must_bound

end Mettapedia.Languages.MeTTa.RankedOccursCheck
