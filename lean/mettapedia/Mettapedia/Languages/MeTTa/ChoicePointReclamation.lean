module

public import Mettapedia.Languages.MeTTa.FreshFrameOccursCheck
public import Mettapedia.Machines.MarkedUndoLog
public import Mettapedia.Machines.CellHeapPacking
public import Mathlib.Logic.Function.Iterate

/-!
# Reclaiming bindings while alternatives are live

A computation that keeps alternatives alive, as Prolog does at its choice points, runs on a
binding store with an undo log (`Bindings`, a keyed store of `MarkedUndoLog`).  Each live
alternative saved a mark, the length the log had, and its roots: one atom holding what it
resumes from, such as its goals and continuation (`ChoicePoint`).  Retrying it rolls the store
back to the mark and continues from the saved roots.  This file states what a collector may
reclaim while such alternatives are live, and why.

**Observations.**  A continuation holding the roots `ρ` reads the store only by following
bindings from `ρ`, through the variables `ρ` reaches (`FreshFrameOccursCheck.Reaches`).  Two
stores look alike from `ρ` when they bind every variable it reaches alike (`AgreeFrom`); they
then reach the same variables (`AgreeFrom.reaches_iff`) and read `ρ` back alike after any
number of substitution passes (`AgreeFrom.subst_iterate`).

**Retention.**  A region of variables retains a state (`Retains`) when it holds the current
roots and every live alternative's saved roots, and it is out-closed
(`FreshFrameOccursCheck.OutClosed`) under the current bindings and under the binding each
record above a live mark would give back.  Reclaiming everything outside it, keeping the log and
the bindings of the region and anything at all elsewhere (`Reclaims`), leaves the
continuation's view unchanged, and the view of every alternative after rolling back to its mark
(`retention`).  The two stores stay related as the computation continues: through logged writes
of terms in the region (`Retains.write`; `Reclaims.write` when the written variable lies in the
region too), fresh variables that are unbound and that no record above a live mark restores
(`Retains.alloc`, `Reclaims.alloc`), new alternatives whose roots lie in the region
(`Retains.push`), cuts (`Retains.cut`) and retries (`Retains.retry`, `Reclaims.rollback`).

Marking from the current and saved roots, and following from each marked variable its current
binding and the binding that a record above a live mark gives back, yields the least retaining
region (`Marked`, `marked_retains`, `marked_least`).  The old bindings are edges followed from
retained variables, not roots: holding the log as roots retains strictly more
(`Controls.log_as_roots_control`).

**Sound, not least.**  A retaining region, the least one included, can keep more than the
observers read, in three ways: the current binding of a variable that a rollback replaces; an
old binding shadowed by an older record of the same variable above the same mark, whose value
the rollback leaves last; and the old binding of a variable that only the continuation reaches,
since one region serves every observer.  What each observer reads is stated exactly by the
necessity laws below, and early reset removes the first kind of slack.

**Necessity.**  A retry reads exactly the bindings of the variables it reaches that no record
above its mark gives back: every reclamation outside `R` leaves its view unchanged if and only
if `R` holds all of them (`rollback_unchanged_iff`).  The continuation reads exactly the
variables its roots reach (`current_unchanged_iff`).  Reclaiming a variable reached only from a
live alternative's saved roots breaks that retry while the continuation sees no change
(`Controls.saved_roots_needed`); so does reclaiming one reached only through the binding a
record gives back (`Controls.restored_bindings_needed`).  A binding that a record above the
mark restores is not read by the retry (`Controls.logged_binding_not_read_by_retry`).

**Early reset.**  The newest record of a variable may be applied now and dropped from the log
(`MarkedUndoLog.Logged.earlyReset`) when (a) the continuation's roots do not reach the variable
and (b) no live alternative saved after the record reaches it, its roots rolled back to its
mark; no view then changes, the marks above the record being renumbered
(`earlyReset_all_live`).  The continuation's view needs only (a), and the rollback to every
mark the record lies above does not change at all (`earlyReset_unobserved`).  A mark taken
after the record counts one record fewer, and the alternative saved there is guaranteed to see
no change only under (b) (`earlyReset_unobserved_above`).  Resetting a variable that the
continuation or such an alternative reaches changes what it reads
(`Controls.early_reset_reached_control`, `Controls.early_reset_later_mark_control`), and so
does resetting a record that is not the newest of its variable
(`MarkedUndoLog.Logged.Controls.early_reset_needs_newest`).  What the reset binding alone held
may then be reclaimed (`Controls.early_reset_releases`).

**Bounded retention.**  After any history since a mark of logged writes, rollbacks to marks no
older than it, which retry inner alternatives, and early resets of newest records above it, the
retry reads the state at the mark (`MarkedUndoLog.Logged.NestedStep.rollback_restores`; a
logged write is a step: `MarkedUndoLog.Logged.NestedStep.write`), so a region
retaining that state retains the retry (`retry_retains_nested`).  The variables created since
the mark form a frame that was fresh at the mark (`FreshFrameOccursCheck.FrameFresh`, the scoped
summary holding nothing), and the variables outside such a frame retain the state at the mark
(`retains_outside_fresh`).  After the retry, everything created since the mark may therefore be
reclaimed, whatever such a history did in between (`retry_reclaims_transient`,
`Controls.retry_reclaims_transient_control`).  A write since the mark that was not logged
survives the retry and keeps what it mentions (`Controls.unlogged_write_leaks`).

**Segment order.**  A runtime that reclaims what was created since a mark by resetting an
allocation frontier saves a heap mark with each alternative (`FrontierChoicePoint`); the heap
segments lie between consecutive heap marks.  A copying collection puts each surviving variable
at a new place and moves each heap mark.  It keeps segment order (`SegmentOrder`) when every
survivor allocated below a mark lands below the moved mark, every survivor allocated at or above
it lands at or above it, and the moved marks keep the order of the marks.  A reset after the
copy is sound (`SoundReset`) when it frees nothing the retry needs and every survivor allocated
since the mark; segment order makes it so (`SegmentOrder.soundReset`).  For the retry itself, a
reset keeps its view, whatever the freed cells hold (`FrontierReset`), exactly when every
variable it reaches lies below the frontier (`reset_keeps_retry_iff`).  So each reset, applied
alone to the store after the collection, is sound exactly when the copy keeps segment order on
what that retry reaches and on what was allocated since its mark (`soundReset_iff`,
`collection_sound_iff`).  Segment order on every survivor is more: a variable allocated before a
mark that only younger observers reach may move above the moved mark (rejuvenation,
`Controls.rejuvenation_control`).  A moved mark at or below a variable the retry reaches can
change the retry's view; one above a variable allocated since the mark keeps the view and keeps
that variable until the next collection, and when the copy interleaves two segments no moved
mark both keeps the view and frees it (`Controls.interleaving_control`).

**Retries in sequence.**  A runtime retries its alternatives one after another, newest first
(`Retries`).  Before each retry the computation continues from the top of the log with logged
writes, inner retries and early resets, and changes the store without a record only at or above
the moved mark of the alternative it then backtracks into, as allocation, bindings that are not
trailed and inner frontier resets do (`Continues`); rolled back, such a history gives back the
store below that mark (`Continues.rollback`).  The collection keeps the continuation's view, and
every run keeps every alternative's view, when every variable each retry reaches lies below its
alternative's moved mark and the moved marks keep the order of the heap marks of the stack of
alternatives (`run_keeps_views`); what it uses is that an older retry reads below every newer
moved mark (`Retries.keeps`).  With the moved marks out of order, every reset alone keeps its
view and a run still breaks (`Controls.crossing_marks_control`).  A retry reaches only variables
allocated below its heap mark (`retry_reads_below`), so a copy in segment order keeps every view
in every run, and each reset frees every survivor allocated since its mark
(`collection_keeps_views`).  Every run keeps every view after an early reset before the
collection too (`earlyReset_collection_keeps_views`, `Controls.earlyReset_collection_control`).
Sliding the survivors down in order keeps segment order (`rank_segmentOrder`).

**The copy step.**  A retry rolled back to its mark reaches a variable bound since the mark
exactly when following the current bindings from its roots does (`retry_reaches_logged_iff`).
When no live alternative's retry reaches one, substituting the current bindings into the
alternatives' roots, dropping the records above a mark and saving every alternative again at the
top of the log changes no alternative's view (`substitute_keeps_views`); the substitution leaves
the store as it is.  A collection after it, on the same conditions as `run_keeps_views`, keeps
every view in every run (`copy_keeps_views`, `Controls.copy_keeps_views_control`).  A retry that
reaches a variable bound since its mark reads another term after the substitution
(`Controls.substitute_reads_bound_since`).

These are laws of the abstract store, parametric in how a runtime represents bindings, logs,
choice points and heap positions.  The model has one arena: the objects with positions are
variables, and each alternative's frontier is a position among them.  A runtime that also
allocates its terms on the heap applies the segment-order laws, stated for any objects, to its
cells.  A runtime with two arenas, one whose frontier its marks save and its retries reset and
one that only the collector replaces, applies the frontier laws to the first.

## References

* K. Appleby, M. Carlsson, S. Haridi and D. Sahlin, *Garbage collection for Prolog based on
  WAM*, Communications of the ACM 31(6), 719–741, 1988: marking from the states saved at
  choice points, and early reset.
* Y. Bekkers, O. Ridoux and L. Ungaro, *Dynamic memory management for sequential logic
  programming languages*, IWMM 1992, LNCS 637, 82–102: early reset.
* B. Demoen, G. Engels and P. Tarau, *Segment order preserving copying garbage collection for
  WAM based Prolog*, Proceedings of the 1996 ACM Symposium on Applied Computing, 380–386,
  doi:10.1145/331119.331210: a copying collector that keeps the heap segments between choice
  points in order, up to rejuvenation.
* R. Vandeginste, K. Sagonas and B. Demoen, *Segment order preserving and generational garbage
  collection for Prolog*, PADL 2002, LNCS 2257, 299–317, §2.4: the collector of Demoen, Engels
  and Tarau copies the segments from older to younger, so a cell reachable only from a newer
  segment may move to a newer segment than it belonged to (rejuvenation), which makes some data
  available for instant reclaiming sooner; their own collector moves no data between segments.
* R. Vandeginste and B. Demoen, *Incremental copying garbage collection for WAM-based Prolog
  systems*, Theory and Practice of Logic Programming 7(5), 505–536, 2007, §1: a heap segment is
  the heap between the heap pointers of two consecutive choice points; backtracking frees the
  newest one at once (instant reclaiming), and sliding keeps the segments.
* F. L. Morris, *A time- and space-efficient garbage compaction algorithm*, Communications of the
  ACM 21(8), 662–665, 1978: sliding compaction, which keeps the survivors in order.
* R. Jones, A. Hosking and E. Moss, *The Garbage Collection Handbook*, second edition, CRC
  Press, 2023: roots and reachability.
* H. Aït-Kaci, *Warren's Abstract Machine: A Tutorial Reconstruction*, MIT Press, 1991:
  choice points, the trail and conditional trailing.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.MeTTa.ChoicePointReclamation

open Mettapedia.Languages.MeTTa.OSLFCore (Atom)
open Mettapedia.Languages.MeTTa.SubstitutionAlgebra (Var Subst vars subst vars_subst
  subst_congr_on_vars)
open Mettapedia.Languages.MeTTa.FreshFrameOccursCheck
open Mettapedia.Machines.MarkedUndoLog hiding restore rollback
open Mettapedia.Machines.MarkedUndoLog.Logged (restore earlyReset)
open Mettapedia.Machines.CellHeapPacking (rank below_mark_iff rank_mono)

/-- A binding store with its undo log; a record is a variable with the binding it replaced. -/
abbrev Bindings := Logged.Keyed fun _ : Var => Option Atom

/-- A live alternative: the length of the log when it was saved, and its saved roots, one atom
holding what it resumes from. -/
structure ChoicePoint where
  mark : ℕ
  saved : Atom

/-! ## Observations -/

/-- `σ` and `τ` look alike from `ρ`: they bind alike every variable that `ρ` reaches in `σ`. -/
def AgreeFrom (ρ : Atom) (σ τ : Subst) : Prop :=
  ∀ y, Reaches σ ρ y → σ y = τ y

section Observations

variable {σ τ : Subst}

theorem reaches_of_agreeFrom {t : Atom} {y : Var} (reach : Reaches σ t y) :
    AgreeFrom t σ τ → Reaches τ t y := by
  induction reach with
  | here member => exact fun _ => .here member
  | through member bound _ ih =>
      intro agree
      exact .through member ((agree _ (.here member)).symm.trans bound)
        (ih fun z rest => agree z (.through member bound rest))

theorem reaches_of_agreeFrom' {t : Atom} {y : Var} (reach : Reaches τ t y) :
    AgreeFrom t σ τ → Reaches σ t y := by
  induction reach with
  | here member => exact fun _ => .here member
  | through member bound _ ih =>
      intro agree
      have same := (agree _ (.here member)).trans bound
      exact .through member same (ih fun z rest => agree z (.through member same rest))

/-- Stores that look alike from `ρ` reach the same variables from it. -/
theorem AgreeFrom.reaches_iff {ρ : Atom} (agree : AgreeFrom ρ σ τ) {y : Var} :
    Reaches σ ρ y ↔ Reaches τ ρ y :=
  ⟨fun reach => reaches_of_agreeFrom reach agree, fun reach => reaches_of_agreeFrom' reach agree⟩

theorem AgreeFrom.symm {ρ : Atom} (agree : AgreeFrom ρ σ τ) : AgreeFrom ρ τ σ :=
  fun y reach => (agree y (agree.reaches_iff.mpr reach)).symm

/-- A path from a term starts at one of its variables. -/
theorem exists_var_of_reaches {t : Atom} {y : Var} (reach : Reaches σ t y) :
    ∃ z ∈ vars t, Reaches σ (.var z) y := by
  cases reach with
  | here member => exact ⟨y, member, .here (by simp [vars])⟩
  | through member bound rest => exact ⟨_, member, .through (by simp [vars]) bound rest⟩

/-- A path from a variable of a term is a path from the term. -/
theorem reaches_of_var {t : Atom} {z y : Var} (member : z ∈ vars t)
    (reach : Reaches σ (.var z) y) : Reaches σ t y := by
  cases reach with
  | here inZ =>
      simp only [vars, List.mem_singleton] at inZ
      subst inZ
      exact .here member
  | through inZ bound rest =>
      simp only [vars, List.mem_singleton] at inZ
      subst inZ
      exact .through member bound rest

/-- One substitution pass reaches only what the term reaches. -/
theorem reaches_of_reaches_subst {t : Atom} {y : Var} (reach : Reaches σ (subst σ t) y) :
    Reaches σ t y := by
  obtain ⟨z, member, rest⟩ := exists_var_of_reaches reach
  rw [vars_subst, List.mem_flatMap] at member
  obtain ⟨x, inT, inX⟩ := member
  cases bound : σ x with
  | none =>
      simp only [subst, bound, Option.getD_none, vars, List.mem_singleton] at inX
      subst inX
      exact reaches_of_var inT rest
  | some u =>
      simp only [subst, bound, Option.getD_some] at inX
      exact .through inT bound (reaches_of_var inX rest)

/-- **Every readback agrees.**  Stores that look alike from `ρ` give the same atom for any
number of substitution passes over `ρ`. -/
theorem AgreeFrom.subst_iterate {ρ : Atom} (agree : AgreeFrom ρ σ τ) (n : ℕ) :
    (subst σ)^[n] ρ = (subst τ)^[n] ρ := by
  induction n generalizing ρ with
  | zero => rfl
  | succ n ih =>
      have pass : subst σ ρ = subst τ ρ :=
        subst_congr_on_vars σ τ ρ fun v member => agree v (.here member)
      rw [Function.iterate_succ_apply, Function.iterate_succ_apply, ← pass]
      exact ih fun y reach => agree y (reaches_of_reaches_subst reach)

/-- Looking alike from `ρ` is transitive. -/
theorem AgreeFrom.trans {ρ : Atom} {υ : Subst} (first : AgreeFrom ρ σ τ)
    (second : AgreeFrom ρ τ υ) : AgreeFrom ρ σ υ :=
  fun y reach => (first y reach).trans (second y (first.reaches_iff.mp reach))

/-- Any number of substitution passes reaches only what the term reaches. -/
theorem reaches_of_reaches_iterate {t : Atom} {y : Var} (k : ℕ)
    (reach : Reaches σ ((subst σ)^[k] t) y) : Reaches σ t y := by
  induction k generalizing t with
  | zero => exact reach
  | succ k ih =>
      rw [Function.iterate_succ_apply] at reach
      exact reaches_of_reaches_subst (ih reach)

end Observations

/-! ## Retention -/

/-- `R` retains what the continuation from `ρ` and the alternatives `live` can read: it holds
their roots, and it is out-closed under the current bindings and under the binding each record
above a live mark would give back. -/
structure Retains (L : Bindings) (ρ : Atom) (live : List ChoicePoint) (R : Var → Prop) :
    Prop where
  roots : ∀ v ∈ vars ρ, R v
  saved : ∀ c ∈ live, ∀ v ∈ vars c.saved, R v
  current : OutClosed L.store R
  restored : ∀ c ∈ live, ∀ r ∈ L.log.drop c.mark,
    OutClosed (restore r SubstitutionAlgebra.empty) R

/-- `L'` is `L` with everything outside `R` reclaimed: the same log and the same bindings in
`R`, and anything at all elsewhere. -/
structure Reclaims (R : Var → Prop) (L L' : Bindings) : Prop where
  log : L'.log = L.log
  agree : ∀ x, R x → L'.store x = L.store x

/-- Undoing records whose bindings stay in `R` keeps `R` out-closed. -/
theorem outClosed_foldr_restore {R : Var → Prop} (records : List ((_ : Var) × Option Atom))
    {σ : Subst} (closed : OutClosed σ R)
    (each : ∀ r ∈ records, OutClosed (restore r SubstitutionAlgebra.empty) R) :
    OutClosed (records.foldr restore σ) R := by
  induction records with
  | nil => exact closed
  | cons r rs ih =>
      have rest := ih fun s mem => each s (List.mem_cons_of_mem r mem)
      rw [List.foldr_cons]
      intro z u bound inZ y member
      by_cases same : z = r.1
      · rw [same] at bound inZ
        exact each r List.mem_cons_self r.1 u (by simpa [restore] using bound) inZ y member
      · exact rest z u (by simpa [restore, Function.update_of_ne same] using bound) inZ y member

namespace Retains

variable {L : Bindings} {ρ : Atom} {live : List ChoicePoint} {R : Var → Prop}

/-- Every variable the continuation reaches lies in a retaining region.  So a write the
continuation makes, to a variable it reaches, of a term built from variables it reaches, meets
the conditions of `Retains.write` and `Reclaims.write`. -/
theorem reached (hold : Retains L ρ live R) {y : Var} (reach : Reaches L.store ρ y) : R y :=
  reaches_mem_of_outClosed hold.current hold.roots reach

/-- The bindings after rolling back to a live mark stay in a retaining region. -/
theorem rollback_outClosed (hold : Retains L ρ live R) {c : ChoicePoint} (mem : c ∈ live) :
    OutClosed (L.rollback restore c.mark).store R := by
  simp only [Logged.rollback]
  exact outClosed_foldr_restore _ hold.current (hold.restored c mem)

/-- Retrying a live alternative: the region retains the state rolled back to its mark, read from
the alternative's saved roots.  Every alternative stays retained; dropping the ones the retry
abandons is a cut (`Retains.cut`). -/
theorem retry (hold : Retains L ρ live R) {c : ChoicePoint} (mem : c ∈ live) :
    Retains (L.rollback restore c.mark) c.saved live R where
  roots := hold.saved c mem
  saved := hold.saved
  current := hold.rollback_outClosed mem
  restored c' mem' r above :=
    hold.restored c' mem' r (Logged.mem_above_rollback restore L above)

/-- Discarding alternatives keeps the region retaining. -/
theorem cut (hold : Retains L ρ live R) {kept : List ChoicePoint}
    (sub : ∀ c ∈ kept, c ∈ live) : Retains L ρ kept R where
  roots := hold.roots
  saved c mem := hold.saved c (sub c mem)
  current := hold.current
  restored c mem := hold.restored c (sub c mem)

/-- Saving a new alternative whose roots lie in the region keeps the region retaining. -/
theorem push (hold : Retains L ρ live R) {resume : Atom} (inside : ∀ v ∈ vars resume, R v) :
    Retains L ρ (⟨L.log.length, resume⟩ :: live) R where
  roots := hold.roots
  saved c mem := by
    rcases List.mem_cons.mp mem with rfl | old
    · exact inside
    · exact hold.saved c old
  current := hold.current
  restored c mem r above := by
    rcases List.mem_cons.mp mem with rfl | old
    · simp at above
    · exact hold.restored c old r above

/-- A logged write of a term in the region keeps the region retaining, from any new roots in
the region.  The written variable may lie outside the region. -/
theorem write (hold : Retains L ρ live R) {x : Var} {t : Atom}
    (inT : ∀ v ∈ vars t, R v) {ρ' : Atom} (inRoots : ∀ v ∈ vars ρ', R v) :
    Retains (L.write x (some t)) ρ' live R where
  roots := inRoots
  saved := hold.saved
  current := by
    intro z u bound inZ y member
    by_cases same : z = x
    · rw [same] at bound
      obtain rfl : t = u := by simpa [Logged.write] using bound
      exact inT y member
    · exact hold.current z u (by simpa [Logged.write, Function.update_of_ne same] using bound)
        inZ y member
  restored c mem r above := by
    simp only [Logged.write, List.drop_append, List.mem_append] at above
    rcases above with old | new
    · exact hold.restored c mem r old
    · obtain rfl := List.mem_singleton.mp (List.mem_of_mem_drop new)
      intro z u bound inZ y member
      by_cases same : z = x
      · rw [same] at bound inZ
        exact hold.current x u (by simpa [restore] using bound) inZ y member
      · simp [restore, Function.update_of_ne same, SubstitutionAlgebra.empty] at bound

/-- A variable that is unbound, and that no record above a live mark restores, may join the
region. -/
theorem alloc (hold : Retains L ρ live R) {z : Var} (unbound : L.store z = none)
    (unlogged : ∀ c ∈ live, ∀ r ∈ L.log.drop c.mark, r.1 ≠ z) :
    Retains L ρ live fun v => R v ∨ v = z where
  roots v member := .inl (hold.roots v member)
  saved c mem v member := .inl (hold.saved c mem v member)
  current w u bound inW y member := by
    rcases inW with inW | rfl
    · exact .inl (hold.current w u bound inW y member)
    · rw [unbound] at bound
      cases bound
  restored c mem r above w u bound inW y member := by
    rcases inW with inW | rfl
    · exact .inl (hold.restored c mem r above w u bound inW y member)
    · by_cases same : w = r.1
      · exact absurd same.symm (unlogged c mem r above)
      · simp [restore, Function.update_of_ne same, SubstitutionAlgebra.empty] at bound

end Retains

/-- Marking from the current and saved roots, following from each marked variable its current
binding and the binding that a record above a live mark gives back. -/
inductive Marked (L : Bindings) (ρ : Atom) (live : List ChoicePoint) : Var → Prop
  | root {v : Var} : v ∈ vars ρ → Marked L ρ live v
  | saved {c : ChoicePoint} {v : Var} : c ∈ live → v ∈ vars c.saved → Marked L ρ live v
  | current {z v : Var} {u : Atom} : Marked L ρ live z → L.store z = some u → v ∈ vars u →
      Marked L ρ live v
  | restored {c : ChoicePoint} {r : (_ : Var) × Option Atom} {u : Atom} {v : Var} :
      c ∈ live → r ∈ L.log.drop c.mark → Marked L ρ live r.1 →
      r.2 = some u → v ∈ vars u → Marked L ρ live v

/-- The marked variables retain the state. -/
theorem marked_retains (L : Bindings) (ρ : Atom) (live : List ChoicePoint) :
    Retains L ρ live (Marked L ρ live) where
  roots _ member := .root member
  saved _ mem _ member := .saved mem member
  current _ _ bound inZ _ member := .current inZ bound member
  restored c mem r above z u bound inZ v member := by
    by_cases same : z = r.1
    · subst same
      exact .restored mem above inZ (by simpa [restore] using bound) member
    · simp [restore, Function.update_of_ne same, SubstitutionAlgebra.empty] at bound

/-- **The least retaining region.**  Every retaining region holds every marked variable. -/
theorem marked_least {L : Bindings} {ρ : Atom} {live : List ChoicePoint} {R : Var → Prop}
    (hold : Retains L ρ live R) {v : Var} (marked : Marked L ρ live v) : R v := by
  induction marked with
  | root member => exact hold.roots _ member
  | saved mem member => exact hold.saved _ mem _ member
  | current _ bound member ih => exact hold.current _ _ bound ih _ member
  | @restored c r u w mem above _ value member ih =>
      exact hold.restored c mem r above r.1 u (by simp [restore, value]) ih w member

/-- The same logged write, at a variable of the region, keeps a reclamation. -/
theorem Reclaims.write {R : Var → Prop} {L L' : Bindings} (reclaim : Reclaims R L L') {x : Var}
    (inX : R x) (value : Option Atom) : Reclaims R (L.write x value) (L'.write x value) where
  log := by simp only [Logged.write, reclaim.log, reclaim.agree x inX]
  agree y inY := by
    by_cases same : y = x
    · rw [same]
      simp [Logged.write]
    · simp only [Logged.write, Function.update_of_ne same]
      exact reclaim.agree y inY

/-- Rolling back both stores keeps a reclamation. -/
theorem Reclaims.rollback {R : Var → Prop} {L L' : Bindings} (reclaim : Reclaims R L L')
    (mark : ℕ) : Reclaims R (L.rollback restore mark) (L'.rollback restore mark) where
  log := by simp only [Logged.rollback, reclaim.log]
  agree x inX := (Logged.rollback_congr_at Logged.restore_keyed reclaim.log mark
    (.inl (reclaim.agree x inX).symm)).symm

/-- Reissuing a variable: once it is cleared in the reclaimed store, it may join the region. -/
theorem Reclaims.alloc {R : Var → Prop} {L L' : Bindings} (reclaim : Reclaims R L L')
    {z : Var} (unbound : L.store z = none) :
    Reclaims (fun v => R v ∨ v = z) L ⟨Function.update L'.store z none, L'.log⟩ where
  log := reclaim.log
  agree x inX := by
    show Function.update L'.store z none x = L.store x
    by_cases same : x = z
    · rw [same, unbound, Function.update_self]
    · rw [Function.update_of_ne same]
      exact reclaim.agree x (inX.resolve_right same)

/-- **Retention.**  Reclaiming everything outside a retaining region leaves the continuation's
view unchanged, and the view of every live alternative after rolling back to its mark. -/
theorem retention {L L' : Bindings} {ρ : Atom} {live : List ChoicePoint} {R : Var → Prop}
    (hold : Retains L ρ live R) (reclaim : Reclaims R L L') :
    AgreeFrom ρ L.store L'.store ∧
      ∀ c ∈ live, AgreeFrom c.saved (L.rollback restore c.mark).store
        (L'.rollback restore c.mark).store :=
  ⟨fun y reach => (reclaim.agree y (hold.reached reach)).symm,
    fun c mem y reach => Logged.rollback_congr_at Logged.restore_keyed reclaim.log c.mark
      (.inl (reclaim.agree y (reaches_mem_of_outClosed (hold.rollback_outClosed mem)
        (hold.saved c mem) reach)).symm)⟩

/-! ## Necessity -/

/-- **Exactly what a rollback reads.**  Every reclamation outside `R` leaves the view from `ρ`
after rolling back to `mark` unchanged if and only if `R` holds every variable that `ρ` then
reaches and that no record above the mark gives back. -/
theorem rollback_unchanged_iff (L : Bindings) (mark : ℕ) (ρ : Atom) (R : Var → Prop) :
    (∀ L', Reclaims R L L' →
        AgreeFrom ρ (L.rollback restore mark).store (L'.rollback restore mark).store) ↔
      ∀ y, Reaches (L.rollback restore mark).store ρ y →
        (∀ r ∈ L.log.drop mark, r.1 ≠ y) → R y := by
  constructor
  · intro unchanged y reach unlogged
    by_contra outside
    obtain ⟨junk, differs⟩ : ∃ v : Option Atom, v ≠ L.store y := by
      cases L.store y with
      | none => exact ⟨some (.symbol ""), Option.some_ne_none _⟩
      | some _ => exact ⟨none, (Option.some_ne_none _).symm⟩
    have reclaim : Reclaims R L ⟨Function.update L.store y junk, L.log⟩ :=
      ⟨rfl, fun x inX => show Function.update L.store y junk x = L.store x from
        Function.update_of_ne (fun (same : x = y) => outside (same ▸ inX)) _ _⟩
    have seen := unchanged _ reclaim y reach
    rw [Logged.rollback_of_unlogged Logged.restore_keyed.toLocalUndo L mark unlogged,
      Logged.rollback_of_unlogged Logged.restore_keyed.toLocalUndo
        (⟨Function.update L.store y junk, L.log⟩ : Bindings) mark unlogged] at seen
    exact differs (by simpa using seen.symm)
  · intro needed L' reclaim y reach
    by_cases logged : ∃ r ∈ L.log.drop mark, r.1 = y
    · exact Logged.rollback_congr_at Logged.restore_keyed reclaim.log mark (.inr logged)
    · push Not at logged
      exact Logged.rollback_congr_at Logged.restore_keyed reclaim.log mark
        (.inl (reclaim.agree y (needed y reach logged)).symm)

/-- **What the continuation reads.**  Every reclamation outside `R` leaves the continuation's
view unchanged if and only if `R` holds every variable its roots reach. -/
theorem current_unchanged_iff (L : Bindings) (ρ : Atom) (R : Var → Prop) :
    (∀ L', Reclaims R L L' → AgreeFrom ρ L.store L'.store) ↔
      ∀ y, Reaches L.store ρ y → R y := by
  have law := rollback_unchanged_iff L L.log.length ρ R
  rw [Logged.rollback_length] at law
  refine ⟨fun unchanged y reach => law.mp (fun L' reclaim => ?_) y reach (by simp),
    fun needed L' reclaim y reach => (reclaim.agree y (needed y reach)).symm⟩
  rw [← reclaim.log, Logged.rollback_length]
  exact unchanged L' reclaim

/-! ## Early reset -/

/-- Changing the binding of a variable that `ρ` does not reach is invisible from `ρ`. -/
theorem agreeFrom_update {σ : Subst} {ρ : Atom} {x : Var} (unreached : ¬ Reaches σ ρ x)
    (v : Option Atom) : AgreeFrom ρ σ (Function.update σ x v) := fun y reach =>
  (Function.update_of_ne (fun (same : y = x) => unreached (same ▸ reach)) v σ).symm

/-- **Early reset** (Appleby, Carlsson, Haridi and Sahlin 1988).  A record above a live mark
that is the newest record of its variable, a variable the continuation's roots do not reach,
may be applied now and dropped from the log: the continuation's view is unchanged, and so is
the rollback to every mark the record lies above. -/
theorem earlyReset_unobserved {L : Bindings} {older newer : List ((_ : Var) × Option Atom)}
    {r : (_ : Var) × Option Atom} (split : L.log = older ++ r :: newer)
    (newest : ∀ s ∈ newer, s.1 ≠ r.1) {ρ : Atom} (unreached : ¬ Reaches L.store ρ r.1) :
    AgreeFrom ρ L.store (earlyReset restore L.store older r newer).store ∧
      ∀ mark ≤ older.length,
        (earlyReset restore L.store older r newer).rollback restore mark =
          L.rollback restore mark :=
  ⟨agreeFrom_update unreached r.2, fun _ below =>
    Logged.rollback_earlyReset_of_le Logged.restore_keyed.toLocalUndo Function.injective_id split
      newest below⟩

/-- A mark taken after the record counts one record fewer once the record is reset early.  An
alternative saved there sees no change when its roots do not reach the record's variable after
rolling back to its mark. -/
theorem earlyReset_unobserved_above {L : Bindings}
    {older newer : List ((_ : Var) × Option Atom)} {r : (_ : Var) × Option Atom}
    (split : L.log = older ++ r :: newer) (newest : ∀ s ∈ newer, s.1 ≠ r.1) {c : ChoicePoint}
    (above : older.length < c.mark)
    (unreached : ¬ Reaches (L.rollback restore c.mark).store c.saved r.1) :
    AgreeFrom c.saved (L.rollback restore c.mark).store
      ((earlyReset restore L.store older r newer).rollback restore (c.mark - 1)).store := by
  rw [Logged.rollback_earlyReset_of_lt Logged.restore_keyed.toLocalUndo Function.injective_id split
    newest above]
  exact agreeFrom_update unreached r.2

/-- The alternative once the record with `depth` older records is dropped from the log: a mark
above the record counts one record fewer. -/
def ChoicePoint.renumber (depth : ℕ) (c : ChoicePoint) : ChoicePoint :=
  if depth < c.mark then ⟨c.mark - 1, c.saved⟩ else c

/-- **Early reset at every live mark at once.**  When the record is the newest of its variable,
which neither the continuation nor any live alternative saved after the record reaches, rolled
back to its mark, the early reset changes no view; the marks above the record are renumbered. -/
theorem earlyReset_all_live {L : Bindings} {older newer : List ((_ : Var) × Option Atom)}
    {r : (_ : Var) × Option Atom} (split : L.log = older ++ r :: newer)
    (newest : ∀ s ∈ newer, s.1 ≠ r.1) {ρ : Atom} (unreached : ¬ Reaches L.store ρ r.1)
    {live : List ChoicePoint}
    (unreachedAbove : ∀ c ∈ live, older.length < c.mark →
      ¬ Reaches (L.rollback restore c.mark).store c.saved r.1) :
    AgreeFrom ρ L.store (earlyReset restore L.store older r newer).store ∧
      ∀ c ∈ live, AgreeFrom c.saved (L.rollback restore c.mark).store
        ((earlyReset restore L.store older r newer).rollback restore
          (c.renumber older.length).mark).store := by
  refine ⟨(earlyReset_unobserved split newest unreached).1, fun c mem => ?_⟩
  by_cases above : older.length < c.mark
  · have renumbered : (c.renumber older.length).mark = c.mark - 1 := by
      simp [ChoicePoint.renumber, above]
    rw [renumbered]
    exact earlyReset_unobserved_above split newest above (unreachedAbove c mem above)
  · have renumbered : (c.renumber older.length).mark = c.mark := by
      simp [ChoicePoint.renumber, above]
    rw [renumbered, (earlyReset_unobserved (ρ := ρ) split newest unreached).2 c.mark (by omega)]
    exact fun _ _ => rfl

/-! ## Bounded retention -/

/-- **Bounded retention.**  After any history since an alternative's mark of logged writes,
rollbacks to marks no older than it and early resets of newest records above it, a region
retaining the state at the mark retains the retry. -/
theorem retry_retains_nested {L₀ L : Bindings}
    (history : Relation.ReflTransGen (Logged.NestedStep Sigma.fst restore L₀.log.length) L₀ L)
    {c : ChoicePoint} (atMark : c.mark = L₀.log.length) {older : List ChoicePoint}
    {R : Var → Prop} (hold : Retains L₀ c.saved older R) :
    Retains (L.rollback restore c.mark) c.saved older R := by
  rw [atMark, Logged.NestedStep.rollback_restores Logged.restore_keyed.toLocalUndo
    Function.injective_id history]
  exact hold

/-- The variables outside a frame that no binding, no record and no root of the state mentions
retain the state. -/
theorem retains_outside_fresh {L₀ : Bindings} {F : Var → Prop} (fresh : FrameFresh F L₀.store)
    (freshLog : ∀ r ∈ L₀.log, FrameFresh F (restore r SubstitutionAlgebra.empty)) {ρ : Atom}
    (avoids : Avoids F ρ) {older : List ChoicePoint}
    (olderAvoid : ∀ c ∈ older, Avoids F c.saved) : Retains L₀ ρ older fun v => ¬ F v where
  roots := avoids
  saved := olderAvoid
  current := fresh.outClosed
  restored _ _ r above := (freshLog r (List.mem_of_mem_drop above)).outClosed

/-- **Transient work is reclaimable after a retry.**  The variables created since the mark, a
frame fresh at the mark, lie outside a region that retains the retry, whatever the history
since the mark wrote, retried or reset early. -/
theorem retry_reclaims_transient {L₀ L : Bindings}
    (history : Relation.ReflTransGen (Logged.NestedStep Sigma.fst restore L₀.log.length) L₀ L)
    {c : ChoicePoint} (atMark : c.mark = L₀.log.length) {F : Var → Prop}
    (fresh : FrameFresh F L₀.store)
    (freshLog : ∀ r ∈ L₀.log, FrameFresh F (restore r SubstitutionAlgebra.empty))
    (avoids : Avoids F c.saved) {older : List ChoicePoint}
    (olderAvoid : ∀ c' ∈ older, Avoids F c'.saved) :
    Retains (L.rollback restore c.mark) c.saved older fun v => ¬ F v :=
  retry_retains_nested history atMark (retains_outside_fresh fresh freshLog avoids olderAvoid)

/-! ## Segment order -/

section SegmentOrder

variable {α P Q : Type*} [LinearOrder P] [LinearOrder Q]

/-- **Segment order** (Demoen, Engels and Tarau 1996).  A copy keeps the objects `survives`,
puts each at `place`, and moves each heap mark `h`, a frontier saved by an alternative, to
`moveMark h`.  It keeps the segments between the marks `marks` in order when, at each mark,
every survivor allocated below it (`pos`) lands below the moved mark, every survivor allocated
at or above it lands at or above the moved mark, and the moved marks keep the order of the
marks. -/
structure SegmentOrder (survives : α → Prop) (pos : α → P) (place : α → Q) (moveMark : P → Q)
    (marks : P → Prop) : Prop where
  below_iff : ∀ h, marks h → ∀ x, survives x → (pos x < h ↔ place x < moveMark h)
  mono : ∀ h h', marks h → marks h' → h ≤ h' → moveMark h ≤ moveMark h'

/-- Resetting the frontier to the moved mark `moveMark h` is sound, for a retry that needs the
objects `need`, when the copy keeps each of them and puts it below the moved mark, so the reset
frees none of them, and puts every survivor allocated since the mark at or above the moved mark,
so the reset frees it. -/
structure SoundReset (survives : α → Prop) (pos : α → P) (place : α → Q) (moveMark : P → Q)
    (h : P) (need : α → Prop) : Prop where
  keeps : ∀ x, need x → survives x ∧ place x < moveMark h
  frees : ∀ x, survives x → h ≤ pos x → moveMark h ≤ place x

variable {survives : α → Prop} {pos : α → P} {place : α → Q} {moveMark : P → Q}

/-- **Segment order keeps every reset sound**, for a retry that needs only survivors allocated
before its mark. -/
theorem SegmentOrder.soundReset {marks : P → Prop}
    (order : SegmentOrder survives pos place moveMark marks) {h : P} (marked : marks h)
    {need : α → Prop} (before : ∀ x, need x → survives x ∧ pos x < h) :
    SoundReset survives pos place moveMark h need where
  keeps x needed :=
    ⟨(before x needed).1, (order.below_iff h marked x (before x needed).1).mp (before x needed).2⟩
  frees x kept since :=
    not_lt.mp fun below => not_lt.mpr since ((order.below_iff h marked x kept).mpr below)

/-- **Exactly what one reset needs.**  For a retry that needs only survivors allocated before
its mark, the reset is sound exactly when the copy keeps segment order on what the retry needs
and on every survivor allocated since the mark.  A survivor allocated before the mark that the
retry does not need may land above the moved mark (`Controls.rejuvenation_control`). -/
theorem soundReset_iff {h : P} {need : α → Prop}
    (before : ∀ x, need x → survives x ∧ pos x < h) :
    SoundReset survives pos place moveMark h need ↔
      ∀ x, survives x → need x ∨ h ≤ pos x → (pos x < h ↔ place x < moveMark h) := by
  refine ⟨fun sound x kept which => ?_, fun order => ⟨fun x needed => ⟨(before x needed).1,
      (order x (before x needed).1 (.inl needed)).mp (before x needed).2⟩,
    fun x kept since => not_lt.mp fun below =>
      not_lt.mpr since ((order x kept (.inr since)).mpr below)⟩⟩
  rcases which with needed | since
  · exact iff_of_true (before x needed).2 (sound.keeps x needed).2
  · exact iff_of_false (not_lt.mpr since) (not_lt.mpr (sound.frees x kept since))

/-- **Sliding keeps segment order** (Morris 1978; Appleby, Carlsson, Haridi and Sahlin 1988):
moving each survivor, and each heap mark, to the number of survivors below it
(`CellHeapPacking.rank`) keeps segment order at every mark (`CellHeapPacking.below_mark_iff`,
`CellHeapPacking.rank_mono`). -/
theorem rank_segmentOrder (retained : Finset ℕ) (marks : ℕ → Prop) :
    SegmentOrder (· ∈ retained) id (rank retained) (rank retained) marks :=
  ⟨fun _ _ _ kept => (below_mark_iff kept).symm, fun _ _ _ _ order => rank_mono retained order⟩

end SegmentOrder

/-! ## Frontiers -/

/-- A live alternative that also saved the allocation frontier, its heap mark, as a WAM choice
point saves the heap top beside the trail top.  Retrying it rolls the store back to its mark and
resets the frontier to `frontier`, which frees every variable allocated since. -/
structure FrontierChoicePoint (P : Type*) extends ChoicePoint where
  frontier : P

section Frontiers

variable {P Q : Type*} [LinearOrder P] [LinearOrder Q]

/-- `τ` is what resetting the frontier to `top` may leave of the store `σ`, its variables put at
`place`: the same binding at every variable below `top`, and anything at all at the others,
whose cells the reset frees. -/
def FrontierReset (place : Var → Q) (top : Q) (σ τ : Subst) : Prop :=
  ∀ x, place x < top → τ x = σ x

/-- **What a frontier reset needs.**  After every reclamation outside a retaining region, rolling
back to a live alternative's mark and resetting the frontier to `top` leaves the retry's view
unchanged, whatever the freed cells hold, if and only if every variable the retry reaches lies
below `top`. -/
theorem reset_keeps_retry_iff {L : Bindings} {ρ : Atom} {live : List ChoicePoint}
    {R : Var → Prop} (hold : Retains L ρ live R) {c : ChoicePoint} (mem : c ∈ live)
    (place : Var → Q) (top : Q) :
    (∀ L', Reclaims R L L' → ∀ τ, FrontierReset place top (L'.rollback restore c.mark).store τ →
        AgreeFrom c.saved (L.rollback restore c.mark).store τ) ↔
      ∀ y, Reaches (L.rollback restore c.mark).store c.saved y → place y < top := by
  refine ⟨fun kept => (current_unchanged_iff ⟨(L.rollback restore c.mark).store, []⟩ c.saved
      fun y => place y < top).mp fun L'' reset => kept L ⟨rfl, fun _ _ => rfl⟩ L''.store
        reset.agree,
    fun below L' reclaim τ reset y reach => ?_⟩
  exact (Logged.rollback_congr_at Logged.restore_keyed reclaim.log c.mark
    (.inl (reclaim.agree y (reaches_mem_of_outClosed (hold.rollback_outClosed mem)
      (hold.saved c mem) reach)).symm)).trans (reset y (below y reach)).symm

/-- **A retry reads below its heap mark.**  If, when the alternative was saved, no binding, no
record and none of its roots mentioned a variable allocated at or above its heap mark, then after
any history since its mark of logged writes, inner retries and early resets, its retry reaches
only variables allocated below the heap mark (`retry_reclaims_transient`). -/
theorem retry_reads_below {L₀ L : Bindings}
    (history : Relation.ReflTransGen (Logged.NestedStep Sigma.fst restore L₀.log.length) L₀ L)
    {a : FrontierChoicePoint P} (atMark : a.mark = L₀.log.length) {age : Var → P}
    (fresh : FrameFresh (fun v => a.frontier ≤ age v) L₀.store)
    (freshLog : ∀ r ∈ L₀.log,
      FrameFresh (fun v => a.frontier ≤ age v) (restore r SubstitutionAlgebra.empty))
    (avoids : Avoids (fun v => a.frontier ≤ age v) a.saved) {y : Var}
    (reach : Reaches (L.rollback restore a.mark).store a.saved y) : age y < a.frontier :=
  not_le.mp ((retry_reclaims_transient (c := a.toChoicePoint) history atMark fresh freshLog avoids
    (older := []) fun _ none => by cases none).reached reach)

/-- **Each reset alone.**  For a region that retains the state, where every retry reads only
variables allocated below its heap mark, the following are equivalent: after every reclamation
outside the region, each alternative's reset, applied alone to the store after the collection,
keeps its view whatever the freed cells hold and frees every survivor allocated since the
alternative was saved; and the copy keeps segment order on the variables each retry reaches and
on the survivors allocated since its mark.  Segment order on every survivor is more
(`Controls.rejuvenation_control`).  Retries in sequence need more: with the moved marks out of
order, every reset alone keeps its view and a run still breaks
(`Controls.crossing_marks_control`). -/
theorem collection_sound_iff {L : Bindings} {ρ : Atom} {live : List (FrontierChoicePoint P)}
    {R : Var → Prop} (hold : Retains L ρ (live.map (·.toChoicePoint)) R) {age : Var → P}
    {place : Var → Q} {moveMark : P → Q}
    (before : ∀ a ∈ live, ∀ y, Reaches (L.rollback restore a.mark).store a.saved y →
      age y < a.frontier) :
    (∀ a ∈ live, (∀ L', Reclaims R L L' → ∀ τ,
        FrontierReset place (moveMark a.frontier) (L'.rollback restore a.mark).store τ →
          AgreeFrom a.saved (L.rollback restore a.mark).store τ) ∧
        ∀ x, R x → a.frontier ≤ age x → moveMark a.frontier ≤ place x) ↔
      ∀ a ∈ live, ∀ x, R x →
        Reaches (L.rollback restore a.mark).store a.saved x ∨ a.frontier ≤ age x →
          (age x < a.frontier ↔ place x < moveMark a.frontier) := by
  refine forall₂_congr fun a mem => ?_
  have mem' : a.toChoicePoint ∈ live.map (·.toChoicePoint) := List.mem_map_of_mem mem
  have inR : ∀ y, Reaches (L.rollback restore a.mark).store a.saved y → R y := fun _ reach =>
    reaches_mem_of_outClosed (hold.rollback_outClosed mem') (hold.saved _ mem') reach
  have law := reset_keeps_retry_iff hold mem' place (moveMark a.frontier)
  refine Iff.trans ?_ (soundReset_iff fun y reach => ⟨inR y reach, before a mem y reach⟩)
  exact ⟨fun ⟨kept, frees⟩ => ⟨fun y reach => ⟨inR y reach, law.mp kept y reach⟩, frees⟩,
    fun sound => ⟨law.mpr fun y reach => (sound.keeps y reach).2, sound.frees⟩⟩

/-! ## Retries in sequence -/

/-- A step of the computation between two retries, since the log had `base` records: a step of a
nested history (`MarkedUndoLog.Logged.NestedStep`: a logged write, a retry of an inner
alternative, an early reset above `base`), or a change of the store at or above `top` that no
record undoes, as allocation, a binding that is not trailed and an inner frontier reset make. -/
inductive Continues (place : Var → Q) (top : Q) (base : ℕ) : Bindings → Bindings → Prop
  | nested {S S' : Bindings} :
      Logged.NestedStep Sigma.fst restore base S S' → Continues place top base S S'
  | above {S : Bindings} {τ : Subst} :
      FrontierReset place top S.store τ → Continues place top base S ⟨τ, S.log⟩

/-- **A history between retries, rolled back.**  After any history of such steps since the top
of the log, the log has grown, and rolling back to the old top gives back the old log and every
binding below `top`. -/
theorem Continues.rollback {place : Var → Q} {top : Q} {S S' : Bindings}
    (history : Relation.ReflTransGen (Continues place top S.log.length) S S') :
    S.log.length ≤ S'.log.length ∧ (S'.rollback restore S.log.length).log = S.log ∧
      FrontierReset place top S.store (S'.rollback restore S.log.length).store := by
  obtain ⟨S₁, log, below, undoes⟩ : ∃ S₁ : Bindings, S₁.log = S.log ∧
      FrontierReset place top S.store S₁.store ∧ Logged.Undoes restore S₁ S' := by
    induction history with
    | refl => exact ⟨S, rfl, fun _ _ => rfl, Logged.Undoes.refl restore S⟩
    | tail _ step ih =>
        obtain ⟨S₁, log, below, undoes⟩ := ih
        cases step with
        | nested step =>
            refine ⟨S₁, log, below, ?_⟩
            cases step with
            | push next => exact Logged.Undoes.trans restore undoes next
            | rollback inner le =>
                exact Logged.undoes_rollback restore undoes (by rw [log]; exact le)
            | reset split newest above =>
                exact Logged.undoes_earlyReset Logged.restore_keyed.toLocalUndo
                  Function.injective_id undoes split newest (by rw [log]; exact above)
        | @above τ reset =>
            obtain ⟨records, grown, undone⟩ := undoes
            refine ⟨⟨records.foldr restore τ, S₁.log⟩, log, fun y low => ?_, records, grown, rfl⟩
            rw [← below y low, ← undone]
            exact Logged.restore_keyed.foldr_congr_at records (.inl (reset y low))
  have back := Logged.rollback_restores restore undoes
  obtain ⟨records, grown, -⟩ := undoes
  rw [log] at back
  exact ⟨by rw [grown, List.length_append, log]; exact Nat.le_add_right _ _, by rw [back, log],
    by rw [back]; exact below⟩

/-- **Retries in sequence.**  From the store `S`, the alternatives `live`, newest first, are
retried one after another.  Before each retry the computation continues (`Continues`) from the
top of the log, changing the store without a record only at or above the moved mark of the
alternative it then backtracks into; the retry rolls the store back to that alternative's mark
and resets the frontier to its moved mark, which leaves the store `τ` it reads.  The older
alternatives follow from there.  A run has no collection in it; collections in sequence compose
(`CollectionsBetweenRetries.retry_keeps_view`). -/
inductive Retries (place : Var → Q) (moveMark : P → Q) :
    Bindings → List (FrontierChoicePoint P) → List Subst → Prop
  | nil (S : Bindings) : Retries place moveMark S [] []
  | cons {S S' : Bindings} {a : FrontierChoicePoint P} {older : List (FrontierChoicePoint P)}
      {τ : Subst} {views : List Subst} :
      Relation.ReflTransGen (Continues place (moveMark a.frontier) S.log.length) S S' →
      FrontierReset place (moveMark a.frontier) (S'.rollback restore a.mark).store τ →
      Retries place moveMark ⟨τ, (S'.rollback restore a.mark).log⟩ older views →
      Retries place moveMark S (a :: older) (τ :: views)

omit [LinearOrder P] in
/-- **What a run keeps.**  A run keeps the view of every alternative it retries, compared with
`L` rolled back to its mark, when the log marks are stacked, every variable each retry reaches
lies below the alternative's own moved mark and below the moved mark of every newer alternative,
and the store the run starts from reads like `L` at what each retry reaches. -/
theorem Retries.keeps {L S : Bindings} {place : Var → Q} {moveMark : P → Q}
    {rest : List (FrontierChoicePoint P)} {views : List Subst}
    (run : Retries place moveMark S rest views) :
    (∀ a ∈ rest, ∀ y, Reaches (L.rollback restore a.mark).store a.saved y →
      place y < moveMark a.frontier) →
    rest.Pairwise (fun a b => b.mark ≤ a.mark ∧ ∀ y,
      Reaches (L.rollback restore b.mark).store b.saved y → place y < moveMark a.frontier) →
    (∀ b ∈ rest, b.mark ≤ S.log.length ∧ ∀ y, Reaches (L.rollback restore b.mark).store b.saved y →
      (S.rollback restore b.mark).store y = (L.rollback restore b.mark).store y) →
    List.Forall₂ (fun a τ => AgreeFrom a.saved (L.rollback restore a.mark).store τ) rest views := by
  induction run with
  | nil => exact fun _ _ _ => .nil
  | @cons S S' a older τ views history reset _ ih =>
      intro placed stack inv
      obtain ⟨newer, stack⟩ := List.pairwise_cons.mp stack
      obtain ⟨grows, log, agree⟩ := Continues.rollback history
      have back : ∀ b ∈ a :: older, ∀ y, Reaches (L.rollback restore b.mark).store b.saved y →
          place y < moveMark a.frontier →
            (S'.rollback restore b.mark).store y = (L.rollback restore b.mark).store y := by
        intro b mem y reach below
        rw [← Logged.rollback_rollback restore S' (inv b mem).1, ← (inv b mem).2 y reach]
        exact Logged.rollback_congr_at Logged.restore_keyed log.symm b.mark (.inl (agree y below))
      have own := placed a List.mem_cons_self
      refine .cons (fun y reach => (back a List.mem_cons_self y reach (own y reach)).symm.trans
          (reset y (own y reach)).symm)
        (ih (fun b mem => placed b (List.mem_cons_of_mem a mem)) stack fun b mem =>
          ⟨?_, fun y reach => ?_⟩)
      · show b.mark ≤ (S'.log.take a.mark).length
        have := (newer b mem).1
        have := (inv b (List.mem_cons_of_mem a mem)).1
        rw [List.length_take]
        omega
      · rw [← back b (List.mem_cons_of_mem a mem) y reach ((newer b mem).2 y reach),
          ← Logged.rollback_rollback restore S' (newer b mem).1]
        exact Logged.rollback_congr_at Logged.restore_keyed (L' := S'.rollback restore a.mark)
          (L := ⟨τ, (S'.rollback restore a.mark).log⟩) rfl b.mark
          (.inl (reset y ((newer b mem).2 y reach)))

/-- The alternatives form a stack, newest first: each was saved, in the log and on the heap, no
earlier than every alternative after it. -/
def Stacked (live : List (FrontierChoicePoint P)) : Prop :=
  live.Pairwise fun a b => b.mark ≤ a.mark ∧ b.frontier ≤ a.frontier

/-- **Collecting under any number of live alternatives, retried in sequence.**  A collection
reclaims everything outside a region that retains the state, and puts each variable at `place`
and each heap mark `h` at `moveMark h`.  When every variable each retry reaches lies below its
alternative's moved mark, and the moved marks keep the order of the heap marks of a stack of
alternatives, the continuation's view is unchanged, and every run of retries keeps every
alternative's view, whatever the computation does between them short of collecting again, and
whatever the freed cells hold. -/
theorem run_keeps_views {L L' : Bindings} {ρ : Atom} {live : List (FrontierChoicePoint P)}
    {R : Var → Prop} (hold : Retains L ρ (live.map (·.toChoicePoint)) R)
    (reclaim : Reclaims R L L') (marks : ∀ a ∈ live, a.mark ≤ L.log.length)
    (stack : Stacked live) {place : Var → Q} {moveMark : P → Q}
    (placed : ∀ a ∈ live, ∀ y, Reaches (L.rollback restore a.mark).store a.saved y →
      place y < moveMark a.frontier)
    (mono : ∀ a ∈ live, ∀ b ∈ live, b.frontier ≤ a.frontier →
      moveMark b.frontier ≤ moveMark a.frontier)
    {views : List Subst} (run : Retries place moveMark L' live views) :
    AgreeFrom ρ L.store L'.store ∧
      List.Forall₂ (fun a τ => AgreeFrom a.saved (L.rollback restore a.mark).store τ) live views :=
  ⟨(retention hold reclaim).1, run.keeps placed
    (List.Pairwise.imp_of_mem (fun memA memB order => ⟨order.1, fun y reach =>
      (placed _ memB y reach).trans_le (mono _ memA _ memB order.2)⟩) stack)
    fun b mem => ⟨by rw [reclaim.log]; exact marks b mem, fun y reach =>
      ((retention hold reclaim).2 _ (List.mem_map_of_mem mem) y reach).symm⟩⟩

/-- **Collecting in segment order.**  With `age` the allocation positions: when the copy keeps
segment order at the live heap marks and every retry reads only variables allocated below its
heap mark (`retry_reads_below`), every run of retries keeps every view (`run_keeps_views`), and
each alternative's reset frees every survivor allocated since the alternative was saved. -/
theorem collection_keeps_views {L L' : Bindings} {ρ : Atom} {live : List (FrontierChoicePoint P)}
    {R : Var → Prop} (hold : Retains L ρ (live.map (·.toChoicePoint)) R)
    (reclaim : Reclaims R L L') (marks : ∀ a ∈ live, a.mark ≤ L.log.length)
    (stack : Stacked live) {age : Var → P} {place : Var → Q} {moveMark : P → Q}
    (order : SegmentOrder R age place moveMark fun h => ∃ a ∈ live, a.frontier = h)
    (before : ∀ a ∈ live, ∀ y, Reaches (L.rollback restore a.mark).store a.saved y →
      age y < a.frontier)
    {views : List Subst} (run : Retries place moveMark L' live views) :
    (AgreeFrom ρ L.store L'.store ∧
      List.Forall₂ (fun a τ => AgreeFrom a.saved (L.rollback restore a.mark).store τ) live views) ∧
      ∀ a ∈ live, ∀ x, R x → a.frontier ≤ age x → moveMark a.frontier ≤ place x := by
  have sound : ∀ a ∈ live, SoundReset R age place moveMark a.frontier
      (Reaches (L.rollback restore a.mark).store a.saved) := fun a mem => by
    have mem' : a.toChoicePoint ∈ live.map (·.toChoicePoint) := List.mem_map_of_mem mem
    exact order.soundReset ⟨a, mem, rfl⟩ fun y reach =>
      ⟨reaches_mem_of_outClosed (hold.rollback_outClosed mem') (hold.saved _ mem') reach,
        before a mem y reach⟩
  exact ⟨run_keeps_views hold reclaim marks stack (fun a mem y reach =>
      ((sound a mem).keeps y reach).2)
    (fun a memA b memB below => order.mono _ _ ⟨b, memB, rfl⟩ ⟨a, memA, rfl⟩ below) run,
    fun a mem => (sound a mem).frees⟩

/-- **Early reset, then a collection, then any run of retries.**  Resetting early the newest
record of a variable that neither the continuation nor any live alternative saved after the
record reaches (`earlyReset_all_live`), then collecting as in `run_keeps_views` with the marks
above the record renumbered, keeps the continuation's view and every alternative's view in every
run. -/
theorem earlyReset_collection_keeps_views {L L' : Bindings}
    {older newer : List ((_ : Var) × Option Atom)} {r : (_ : Var) × Option Atom}
    (split : L.log = older ++ r :: newer) (newest : ∀ s ∈ newer, s.1 ≠ r.1) {ρ : Atom}
    (unreached : ¬ Reaches L.store ρ r.1) {live : List (FrontierChoicePoint P)}
    (unreachedAbove : ∀ a ∈ live, older.length < a.mark →
      ¬ Reaches (L.rollback restore a.mark).store a.saved r.1) {R : Var → Prop}
    (hold : Retains (earlyReset restore L.store older r newer) ρ
      (live.map fun a => ⟨(a.toChoicePoint.renumber older.length).mark, a.saved⟩) R)
    (reclaim : Reclaims R (earlyReset restore L.store older r newer) L')
    (marks : ∀ a ∈ live, (a.toChoicePoint.renumber older.length).mark ≤ (older ++ newer).length)
    (stack : Stacked (live.map fun a =>
      ⟨⟨(a.toChoicePoint.renumber older.length).mark, a.saved⟩, a.frontier⟩))
    {place : Var → Q} {moveMark : P → Q}
    (placed : ∀ a ∈ live, ∀ y, Reaches (L.rollback restore a.mark).store a.saved y →
      place y < moveMark a.frontier)
    (mono : ∀ a ∈ live, ∀ b ∈ live, b.frontier ≤ a.frontier →
      moveMark b.frontier ≤ moveMark a.frontier) {views : List Subst}
    (run : Retries place moveMark L' (live.map fun a =>
      ⟨⟨(a.toChoicePoint.renumber older.length).mark, a.saved⟩, a.frontier⟩) views) :
    AgreeFrom ρ L.store L'.store ∧ List.Forall₂
      (fun a τ => AgreeFrom a.saved (L.rollback restore a.mark).store τ) live views := by
  obtain ⟨view, agree⟩ := earlyReset_all_live split newest unreached
    (live := live.map (·.toChoicePoint)) fun c mem => by
      obtain ⟨a, inLive, rfl⟩ := List.mem_map.mp mem
      exact unreachedAbove a inLive
  have agree : ∀ a ∈ live, AgreeFrom a.saved (L.rollback restore a.mark).store
      ((earlyReset restore L.store older r newer).rollback restore
        (a.toChoicePoint.renumber older.length).mark).store :=
    fun a mem => agree _ (List.mem_map_of_mem mem)
  obtain ⟨current, retries⟩ := run_keeps_views (by rw [List.map_map]; exact hold) reclaim
    (fun _ mem => by obtain ⟨a, inLive, rfl⟩ := List.mem_map.mp mem; exact marks a inLive) stack
    (fun _ mem y reach => by
      obtain ⟨a, inLive, rfl⟩ := List.mem_map.mp mem
      exact placed a inLive y ((agree a inLive).reaches_iff.mpr reach))
    (fun _ memA _ memB below => by
      obtain ⟨a, inA, rfl⟩ := List.mem_map.mp memA
      obtain ⟨b, inB, rfl⟩ := List.mem_map.mp memB
      exact mono a inA b inB below) run
  exact ⟨view.trans current, ((List.forall₂_and_left _ _).mpr ⟨agree,
    List.forall₂_map_left_iff.mp retries⟩).imp fun _ _ both => both.1.trans both.2⟩

/-! ## The copy step -/

/-- **The first variable of a set on a path.**  Stores that agree outside `D` both reach a
variable of `D` from an atom when one of them does: the first variable of `D` on the path is
reached in both. -/
theorem exists_reaches_of_agree_outside {D : Var → Prop} {σ τ : Subst}
    (agree : ∀ x, ¬ D x → σ x = τ x) {t : Atom} {y : Var} (reach : Reaches σ t y) :
    D y → ∃ z, D z ∧ Reaches τ t z := by
  induction reach with
  | here member => exact fun inD => ⟨_, inD, .here member⟩
  | @through _ _ x _ member bound _ ih =>
      intro inD
      by_cases first : D x
      · exact ⟨x, first, .here member⟩
      · obtain ⟨z, inDz, rest⟩ := ih inD
        exact ⟨z, inDz, .through member ((agree x first).symm.trans bound) rest⟩

/-- **The decline test may follow the current bindings.**  A retry, rolled back to its mark,
reaches a variable that a record above the mark gives back if and only if following the current
bindings from its roots does. -/
theorem retry_reaches_logged_iff (L : Bindings) (mark : ℕ) (ρ : Atom) :
    (∃ y, Reaches (L.rollback restore mark).store ρ y ∧ ∃ r ∈ L.log.drop mark, r.1 = y) ↔
      ∃ y, Reaches L.store ρ y ∧ ∃ r ∈ L.log.drop mark, r.1 = y := by
  have agree : ∀ x, ¬ (∃ r ∈ L.log.drop mark, r.1 = x) →
      (L.rollback restore mark).store x = L.store x := fun x unlogged =>
    Logged.rollback_of_unlogged Logged.restore_keyed.toLocalUndo L mark fun r mem same =>
      unlogged ⟨r, mem, same⟩
  constructor <;> rintro ⟨y, reach, logged⟩
  · obtain ⟨z, inD, reach'⟩ := exists_reaches_of_agree_outside agree reach logged
    exact ⟨z, reach', inD⟩
  · obtain ⟨z, inD, reach'⟩ :=
      exists_reaches_of_agree_outside (fun x out => (agree x out).symm) reach logged
    exact ⟨z, reach', inD⟩

/-- A retry that reaches no variable bound since its mark reads the current bindings. -/
theorem agreeFrom_of_notSince {L : Bindings} {c : ChoicePoint}
    (notSince : ∀ y, Reaches (L.rollback restore c.mark).store c.saved y →
      ∀ r ∈ L.log.drop c.mark, r.1 ≠ y) :
    AgreeFrom c.saved (L.rollback restore c.mark).store L.store := fun y reach =>
  Logged.rollback_of_unlogged Logged.restore_keyed.toLocalUndo L c.mark (notSince y reach)

/-- **The copy step's substitution lemma.**  When no live alternative's retry, rolled back to
its mark, reaches a variable bound since its mark, the copy may substitute the current bindings
`k` times into the alternatives' roots, drop the records above any mark `M`, and save every
alternative again at the top of the log.  Every alternative, rolled back to its new mark, reads
its new roots back as it read its old roots back, `k` passes further.  The substitution leaves
the store as it is; the collection after it is `copy_keeps_views`. -/
theorem substitute_keeps_views {L : Bindings} {live : List ChoicePoint}
    (notSince : ∀ c ∈ live, ∀ y, Reaches (L.rollback restore c.mark).store c.saved y →
      ∀ r ∈ L.log.drop c.mark, r.1 ≠ y) (k M : ℕ) : ∀ c ∈ live, ∀ n,
      (subst ((⟨L.store, L.log.take M⟩ : Bindings).rollback restore
          (L.log.take M).length).store)^[n] ((subst L.store)^[k] c.saved) =
        (subst (L.rollback restore c.mark).store)^[n + k] c.saved := by
  intro c mem n
  rw [show (⟨L.store, L.log.take M⟩ : Bindings).rollback restore (L.log.take M).length =
    ⟨L.store, L.log.take M⟩ from Logged.rollback_length restore _]
  calc (subst L.store)^[n] ((subst L.store)^[k] c.saved)
      = (subst L.store)^[n + k] c.saved := (Function.iterate_add_apply _ n k _).symm
    _ = (subst (L.rollback restore c.mark).store)^[n + k] c.saved :=
        ((agreeFrom_of_notSince (notSince c mem)).subst_iterate (n + k)).symm

/-- **The copy step under any number of alternatives, retried in sequence.**  When no live
alternative's retry reaches a variable bound since its mark, the copy substitutes the current
bindings `k` times into the continuation's roots and into every alternative's roots, drops the
records above `M`, saves every alternative again at the top of the log, reclaims everything
outside a region that retains that state, and puts each variable at `place` and each heap mark
`h` at `moveMark h`.  When every variable each retry reaches lies below its alternative's moved
mark, and the moved marks keep the order of the heap marks of a stack of alternatives, the
continuation reads its new roots back as it read its old ones, `k` passes further, and so does
every alternative in every run of retries. -/
theorem copy_keeps_views {L L' : Bindings} {ρ : Atom} {live : List (FrontierChoicePoint P)}
    (notSince : ∀ a ∈ live, ∀ y, Reaches (L.rollback restore a.mark).store a.saved y →
      ∀ r ∈ L.log.drop a.mark, r.1 ≠ y)
    (stack : Stacked live) {place : Var → Q} {moveMark : P → Q}
    (placed : ∀ a ∈ live, ∀ y, Reaches (L.rollback restore a.mark).store a.saved y →
      place y < moveMark a.frontier)
    (mono : ∀ a ∈ live, ∀ b ∈ live, b.frontier ≤ a.frontier →
      moveMark b.frontier ≤ moveMark a.frontier)
    (k M : ℕ) {R : Var → Prop}
    (hold : Retains ⟨L.store, L.log.take M⟩ ((subst L.store)^[k] ρ)
      (live.map fun a => ⟨(L.log.take M).length, (subst L.store)^[k] a.saved⟩) R)
    (reclaim : Reclaims R ⟨L.store, L.log.take M⟩ L') {views : List Subst}
    (run : Retries place moveMark L' (live.map fun a =>
      ⟨⟨(L.log.take M).length, (subst L.store)^[k] a.saved⟩, a.frontier⟩) views) :
    (∀ n, (subst L'.store)^[n] ((subst L.store)^[k] ρ) = (subst L.store)^[n + k] ρ) ∧
      List.Forall₂ (fun a τ => ∀ n, (subst τ)^[n] ((subst L.store)^[k] a.saved) =
        (subst (L.rollback restore a.mark).store)^[n + k] a.saved) live views := by
  have noop : (⟨L.store, L.log.take M⟩ : Bindings).rollback restore (L.log.take M).length =
      ⟨L.store, L.log.take M⟩ := Logged.rollback_length restore _
  obtain ⟨current, retries⟩ := run_keeps_views (by rw [List.map_map]; exact hold) reclaim
    (fun _ mem => by obtain ⟨a, -, rfl⟩ := List.mem_map.mp mem; exact le_rfl)
    (List.pairwise_map.mpr (List.Pairwise.imp (fun order => ⟨le_rfl, order.2⟩) stack))
    (fun _ mem y reach => by
      obtain ⟨a, inLive, rfl⟩ := List.mem_map.mp mem
      have reach : Reaches ((⟨L.store, L.log.take M⟩ : Bindings).rollback restore
          (L.log.take M).length).store ((subst L.store)^[k] a.saved) y := reach
      rw [noop] at reach
      exact placed a inLive y ((agreeFrom_of_notSince (notSince a inLive)).reaches_iff.mpr
        (reaches_of_reaches_iterate k reach)))
    (fun _ memA _ memB below => by
      obtain ⟨a, inA, rfl⟩ := List.mem_map.mp memA
      obtain ⟨b, inB, rfl⟩ := List.mem_map.mp memB
      exact mono a inA b inB below) run
  refine ⟨fun n => ?_, ((List.forall₂_and_left _ _).mpr
    ⟨notSince, List.forall₂_map_left_iff.mp retries⟩).imp fun a τ both n => ?_⟩
  · calc (subst L'.store)^[n] ((subst L.store)^[k] ρ)
        = (subst L.store)^[n] ((subst L.store)^[k] ρ) := (current.subst_iterate n).symm
      _ = (subst L.store)^[n + k] ρ := (Function.iterate_add_apply _ n k _).symm
  · have agree : AgreeFrom ((subst L.store)^[k] a.saved)
        ((⟨L.store, L.log.take M⟩ : Bindings).rollback restore (L.log.take M).length).store τ :=
      both.2
    rw [noop] at agree
    calc (subst τ)^[n] ((subst L.store)^[k] a.saved)
        = (subst L.store)^[n] ((subst L.store)^[k] a.saved) := (agree.subst_iterate n).symm
      _ = (subst L.store)^[n + k] a.saved := (Function.iterate_add_apply _ n k _).symm
      _ = (subst (L.rollback restore a.mark).store)^[n + k] a.saved :=
          ((agreeFrom_of_notSince both.1).subst_iterate (n + k)).symm

end Frontiers

namespace Controls

/-- The empty store with an empty log. -/
def start : Bindings := ⟨SubstitutionAlgebra.empty, []⟩

/-- The symbol `a`. -/
def a : Atom := .symbol "a"

/-- The symbol `b`. -/
def b : Atom := .symbol "b"

/-- The symbol `done`. -/
def done : Atom := .symbol "done"

/-- `(f z)`. -/
def fz : Atom := .expression [.symbol "f", .var "z"]

/-- `(g w)`. -/
def gw : Atom := .expression [.symbol "g", .var "w"]

/-- `y := a`; an alternative saved after the write holds `y`, the continuation holds `done`. -/
def savedOnly : Bindings := start.write "y" (some a)

/-- `savedOnly` with `y` reclaimed. -/
def savedOnlyReclaimed : Bindings := ⟨Function.update savedOnly.store "y" none, savedOnly.log⟩

/-- **Saved roots are needed.**  The empty region retains the continuation, which reaches
nothing, but not the alternative saved with roots `y`.  Reclaiming `y` leaves the
continuation's view unchanged and breaks the retry.  The region `{y}` retains both, so every
reclamation that keeps `y` keeps the retry. -/
theorem saved_roots_needed :
    Retains savedOnly done [] (fun _ => False) ∧
      Reclaims (fun _ => False) savedOnly savedOnlyReclaimed ∧
      AgreeFrom done savedOnly.store savedOnlyReclaimed.store ∧
      ¬ AgreeFrom (.var "y") (savedOnly.rollback restore 1).store
        (savedOnlyReclaimed.rollback restore 1).store ∧
      ∀ L', Reclaims (· = "y") savedOnly L' →
        AgreeFrom (.var "y") (savedOnly.rollback restore 1).store
          (L'.rollback restore 1).store := by
  have keep : Retains savedOnly done [⟨1, .var "y"⟩] (· = "y") := by
    refine ⟨by simp [done, vars], by simp [vars], ?_, by simp [savedOnly, start, Logged.write]⟩
    intro z u bound inZ v member
    obtain rfl : z = "y" := inZ
    rw [show savedOnly.store "y" = some a by decide] at bound
    cases bound
    simp [a, vars] at member
  refine ⟨⟨by simp [done, vars], by simp, fun _ _ _ inZ => inZ.elim, by simp⟩,
    ⟨rfl, fun _ outside => outside.elim⟩,
    fun _ reach => absurd reach (not_reaches_of_vars_nil rfl),
    fun agree => absurd (agree "y" (.here (by decide))) (by decide),
    fun L' reclaim => (retention keep reclaim).2 _ List.mem_cons_self⟩

/-- `z := a` and `y := (f z)`, a mark, then `y := b`; the continuation holds `y`, and so does the
alternative saved at the mark. -/
def restoredOnly : Bindings :=
  ((start.write "z" (some a)).write "y" (some fz)).write "y" (some b)

/-- `restoredOnly` with `z` reclaimed. -/
def restoredOnlyReclaimed : Bindings :=
  ⟨Function.update restoredOnly.store "z" none, restoredOnly.log⟩

/-- **Restored bindings are needed.**  The region `{y}` holds both roots and is out-closed under
the current bindings, but not under the binding `y := (f z)` that the record above the mark
gives back.  Reclaiming `z` leaves the continuation's view unchanged and breaks the retry.  The
region `{y, z}` retains both, so every reclamation that keeps `y` and `z` keeps the retry. -/
theorem restored_bindings_needed :
    Retains restoredOnly (.var "y") [] (· = "y") ∧
      Reclaims (· = "y") restoredOnly restoredOnlyReclaimed ∧
      AgreeFrom (.var "y") restoredOnly.store restoredOnlyReclaimed.store ∧
      ¬ AgreeFrom (.var "y") (restoredOnly.rollback restore 2).store
        (restoredOnlyReclaimed.rollback restore 2).store ∧
      ∀ L', Reclaims (fun v => v = "y" ∨ v = "z") restoredOnly L' →
        AgreeFrom (.var "y") (restoredOnly.rollback restore 2).store
          (L'.rollback restore 2).store := by
  have current : Retains restoredOnly (.var "y") [] (· = "y") := by
    refine ⟨by simp [vars], by simp, ?_, by simp⟩
    intro z u bound inZ v member
    obtain rfl : z = "y" := inZ
    rw [show restoredOnly.store "y" = some b by decide] at bound
    cases bound
    simp [b, vars] at member
  have reclaim : Reclaims (· = "y") restoredOnly restoredOnlyReclaimed :=
    ⟨rfl, fun x (inX : x = "y") => by
      subst inX
      show Function.update restoredOnly.store "z" none "y" = restoredOnly.store "y"
      exact Function.update_of_ne (by decide) _ _⟩
  have keep : Retains restoredOnly (.var "y") [⟨2, .var "y"⟩] fun v => v = "y" ∨ v = "z" := by
    refine ⟨by simp [vars], by simp [vars], ?_, ?_⟩
    · intro w u bound inW v member
      rcases inW with rfl | rfl
      · rw [show restoredOnly.store "y" = some b by decide] at bound
        cases bound
        simp [b, vars] at member
      · rw [show restoredOnly.store "z" = some a by decide] at bound
        cases bound
        simp [a, vars] at member
    · intro c mem r above w u bound inW v member
      simp only [List.mem_singleton] at mem
      subst mem
      simp [restoredOnly, start, Logged.write] at above
      subst above
      rcases inW with rfl | rfl
      · simp only [restore, Function.update_self, Option.some.injEq] at bound
        subst bound
        simp [fz, vars, vars.varsList] at member
        exact .inr member
      · rw [show restore (⟨"y", some fz⟩ : (_ : Var) × Option Atom) SubstitutionAlgebra.empty
          "z" = none from Function.update_of_ne (by decide) _ _] at bound
        cases bound
  refine ⟨current, reclaim, (retention current reclaim).1, fun agree => ?_,
    fun L' reclaim' => (retention keep reclaim').2 _ List.mem_cons_self⟩
  have path : Reaches (restoredOnly.rollback restore 2).store (.var "y") "z" :=
    .through (by decide) (show (restoredOnly.rollback restore 2).store "y" = some fz by decide)
      (.here (by decide))
  exact absurd (agree "z" path) (by decide)

/-- `restoredOnly` with the current binding of `y` cleared. -/
def restoredOnlyCleared : Bindings :=
  ⟨Function.update restoredOnly.store "y" none, restoredOnly.log⟩

/-- **A retry does not read what a record above its mark gives back.**  Clearing the current
binding of `y`, which the record above the mark restores, changes the continuation's view but
not the retry's. -/
theorem logged_binding_not_read_by_retry :
    ¬ AgreeFrom (.var "y") restoredOnly.store restoredOnlyCleared.store ∧
      AgreeFrom (.var "y") (restoredOnly.rollback restore 2).store
        (restoredOnlyCleared.rollback restore 2).store := by
  refine ⟨fun agree => absurd (agree "y" (.here (by decide))) (by decide), fun y _ => ?_⟩
  refine Logged.rollback_congr_at Logged.restore_keyed (L := restoredOnly)
    (L' := restoredOnlyCleared) rfl 2 ?_
  by_cases same : y = "y"
  · subst same
    exact .inr ⟨⟨"y", some fz⟩, by simp [restoredOnly, start, Logged.write], rfl⟩
  · refine .inl ?_
    show restoredOnly.store y = Function.update restoredOnly.store "y" none y
    exact (Function.update_of_ne same _ _).symm

/-- The coarser certificate that holds the log as roots: a retaining region that also holds
every variable logged above a live mark and every variable of the binding its record gives
back. -/
def RetainsWithLogRoots (L : Bindings) (ρ : Atom) (live : List ChoicePoint) (R : Var → Prop) :
    Prop :=
  Retains L ρ live R ∧ ∀ c ∈ live, ∀ r ∈ L.log.drop c.mark,
    R r.1 ∧ ∀ u, r.2 = some u → ∀ v ∈ vars u, R v

/-- `x := (f z)`, a mark, then `x := b`; the continuation and the alternative hold `done`. -/
def reboundX : Bindings := (start.write "x" (some fz)).write "x" (some b)

/-- **Old bindings are edges, not roots.**  No observer reaches `x`: the empty region retains,
and reclaiming everything leaves both views unchanged.  Holding the log as roots keeps `x` and
`z`, which no observer reads. -/
theorem log_as_roots_control :
    Retains reboundX done [⟨1, done⟩] (fun _ => False) ∧
      (∀ L', Reclaims (fun _ => False) reboundX L' →
        AgreeFrom done reboundX.store L'.store ∧
          AgreeFrom done (reboundX.rollback restore 1).store (L'.rollback restore 1).store) ∧
      ∀ R, RetainsWithLogRoots reboundX done [⟨1, done⟩] R → R "x" ∧ R "z" := by
  have hold : Retains reboundX done [⟨1, done⟩] (fun _ => False) :=
    ⟨by simp [done, vars], by simp [done, vars], fun _ _ _ inZ => inZ.elim,
      fun _ _ _ _ _ _ _ inZ => inZ.elim⟩
  have above : (⟨"x", some fz⟩ : (_ : Var) × Option Atom) ∈ reboundX.log.drop 1 := by
    simp [reboundX, start, Logged.write]
  refine ⟨hold, fun L' reclaim => ⟨(retention hold reclaim).1,
      (retention hold reclaim).2 _ List.mem_cons_self⟩, fun R ⟨_, roots⟩ =>
    ⟨(roots _ List.mem_cons_self _ above).1,
      (roots _ List.mem_cons_self _ above).2 fz rfl "z" (by simp [fz, vars, vars.varsList])⟩⟩

/-- `x := a` after the start; the continuation holds `x`. -/
def boundX : Bindings := start.write "x" (some a)

/-- **Early reset needs a variable the continuation does not reach.**  Resetting the record of
`x := a` keeps the rollback to the start, yet the continuation, which reaches `x`, reads a
different binding. -/
theorem early_reset_reached_control :
    (earlyReset restore boundX.store [] ⟨"x", none⟩ []).rollback restore 0 =
        boundX.rollback restore 0 ∧
      ¬ AgreeFrom (.var "x") boundX.store
        (earlyReset restore boundX.store [] ⟨"x", none⟩ []).store :=
  ⟨Logged.rollback_earlyReset_of_le Logged.restore_keyed.toLocalUndo Function.injective_id rfl
    (by simp) (Nat.zero_le _), fun agree => absurd (agree "x" (.here (by decide))) (by decide)⟩

/-- `x := a`, a mark, then `w := a`. -/
def xThenW : Bindings := boundX.write "w" (some a)

/-- **Early reset and a later mark.**  Once the record of `x := a` is reset early, the mark taken
after it counts one record fewer.  An alternative saved there with roots `w` sees no change;
one with roots `x` does. -/
theorem early_reset_later_mark_control :
    AgreeFrom (.var "w") (xThenW.rollback restore 1).store
        ((earlyReset restore xThenW.store [] ⟨"x", none⟩ [⟨"w", none⟩]).rollback restore
          0).store ∧
      ¬ AgreeFrom (.var "x") (xThenW.rollback restore 1).store
        ((earlyReset restore xThenW.store [] ⟨"x", none⟩ [⟨"w", none⟩]).rollback restore
          0).store := by
  refine ⟨earlyReset_unobserved_above (c := ⟨1, .var "w"⟩) rfl (by decide) (by decide) ?_,
    fun agree => absurd (agree "x" (.here (by decide))) (by decide)⟩
  intro reach
  have unbound : ∀ v ∈ vars (.var "w"), (xThenW.rollback restore 1).store v = none := by
    intro v member
    simp only [vars, List.mem_singleton] at member
    subst member
    decide
  exact absurd (reaches_unbound unbound reach) (by decide)

/-- From the start, an alternative saved with roots `x`; then `x := (g w)` and `w := a`, both
logged, while the continuation holds `done`. -/
def transientX : Bindings := (start.write "x" (some gw)).write "w" (some a)

/-- `transientX` after the early reset of the record of `x`. -/
def transientXReset : Bindings :=
  earlyReset restore transientX.store [] ⟨"x", none⟩ [⟨"w", none⟩]

/-- **Early reset releases what the reset binding held.**  Every region retaining `transientX`
with its alternative holds `w`, which only the current binding of `x` mentions, although the
retry resets `x`.  Resetting the record of `x` early changes neither the continuation's view nor
the rollback to the mark, and afterwards `{x}` is a retaining region: `w` may be reclaimed. -/
theorem early_reset_releases :
    (∀ R, Retains transientX done [⟨0, .var "x"⟩] R → R "w") ∧
      AgreeFrom done transientX.store transientXReset.store ∧
      transientXReset.rollback restore 0 = transientX.rollback restore 0 ∧
      Retains transientXReset done [⟨0, .var "x"⟩] (· = "x") := by
  obtain ⟨view, back⟩ := earlyReset_unobserved (L := transientX) (newer := [⟨"w", none⟩])
    (r := ⟨"x", none⟩) (older := []) rfl (by decide) (ρ := done)
    (not_reaches_of_vars_nil rfl)
  refine ⟨fun R hold => hold.current "x" gw (by decide)
      (hold.saved _ List.mem_cons_self "x" (by decide)) "w" (by decide),
    view, back 0 (Nat.zero_le _), ⟨by simp [done, vars], by simp [vars], ?_, ?_⟩⟩
  · intro z u bound inZ v member
    obtain rfl : z = "x" := inZ
    simp [transientXReset, earlyReset, restore] at bound
  · intro c mem r above z u bound inZ v member
    simp only [List.mem_singleton] at mem
    subst mem
    simp [transientXReset, earlyReset] at above
    subst above
    obtain rfl : z = "x" := inZ
    rw [show restore (⟨"w", none⟩ : (_ : Var) × Option Atom) SubstitutionAlgebra.empty "x"
      = none from Function.update_of_ne (by decide) _ _] at bound
    cases bound

/-- From the start, an alternative saved with roots `y`; then `y := (g w)`, `w := a`, an inner
alternative, `v := b` and a retry of the inner alternative, every write logged. -/
def transientY : Bindings :=
  (((start.write "y" (some gw)).write "w" (some a)).write "v" (some b)).rollback restore 2

/-- **Transient work is reclaimable after a retry**, here after inner backtracking.  Before the
retry `y` reaches the transient `w`; after it, the variables other than `w` and `v` retain the
retry, which no longer reaches `w`. -/
theorem retry_reclaims_transient_control :
    Reaches transientY.store (.var "y") "w" ∧
      Retains (transientY.rollback restore 0) (.var "y") [] (fun v => ¬ (v = "w" ∨ v = "v")) ∧
      ¬ Reaches (transientY.rollback restore 0).store (.var "y") "w" := by
  have history :
      Relation.ReflTransGen (Logged.NestedStep Sigma.fst restore start.log.length) start
        transientY :=
    .tail (.tail (.tail (.single (.write _ _ _)) (.write _ _ _)) (.write _ _ _))
      (.rollback _ 2 (by decide))
  have retained :
      Retains (transientY.rollback restore 0) (.var "y") [] fun v => ¬ (v = "w" ∨ v = "v") :=
    retry_reclaims_transient (c := ⟨0, .var "y"⟩) (F := fun v => v = "w" ∨ v = "v") history rfl
      (fun _ _ bound => by cases bound) (by simp [start])
      (fun v member => by
        simp only [vars, List.mem_singleton] at member
        subst member
        decide)
      (by simp)
  refine ⟨.through (by decide) (show transientY.store "y" = some gw by decide)
      (.here (by decide)), retained, fun reach => ?_⟩
  have unbound : ∀ v ∈ vars (.var "y"), (transientY.rollback restore 0).store v = none := by
    intro v member
    simp only [vars, List.mem_singleton] at member
    subst member
    decide
  exact absurd (reaches_unbound unbound reach) (by decide)

/-- From the start, `y := (g w)` written without a record. -/
def unloggedY : Bindings := ⟨Function.update start.store "y" (some gw), start.log⟩

/-- **An unlogged write survives the retry.**  Rolling back to the start keeps `y := (g w)`, so
`y` still reaches `w`, and every region retaining the retry holds `w`. -/
theorem unlogged_write_leaks :
    Reaches (unloggedY.rollback restore 0).store (.var "y") "w" ∧
      ∀ R, Retains (unloggedY.rollback restore 0) (.var "y") [] R → R "w" := by
  have bound : (unloggedY.rollback restore 0).store "y" = some gw := by decide
  exact ⟨.through (by decide) bound (.here (by decide)),
    fun R hold => hold.current "y" gw bound (hold.roots "y" (by decide)) "w" (by decide)⟩

/-- Allocation positions for the frontier controls: `x`, then `y`, then the rest. -/
def age (v : Var) : ℕ := if v = "x" then 0 else if v = "y" then 1 else 2

/-- The survivors `x` and `y`. -/
abbrev keptXY (v : Var) : Prop := v = "x" ∨ v = "y"

/-- A copy that puts `x` at `3` and everything else at `0`. -/
def xAbove (v : Var) : ℕ := if v = "x" then 3 else 0

/-- **Rejuvenation** (Vandeginste, Sagonas and Demoen 2002, §2.4).  From the start, the
continuation holds `x` and an alternative with heap mark `2` holds `y`; both were allocated
before the mark, and only the continuation reaches `x`.  A copy that moves `x` above the moved
mark `1` keeps segment order on what the retry reaches and on what was allocated since the mark,
so its reset is sound (`collection_sound_iff`, `SoundReset`): the retry's view is unchanged
after every reclamation outside `{x, y}`, whatever the freed cells hold.  Yet the copy breaks
segment order. -/
theorem rejuvenation_control :
    Reaches start.store (.var "x") "x" ∧
      ¬ Reaches (start.rollback restore 0).store (.var "y") "x" ∧
      (∀ a ∈ [(⟨⟨0, .var "y"⟩, 2⟩ : FrontierChoicePoint ℕ)],
        (∀ L', Reclaims keptXY start L' → ∀ τ,
          FrontierReset xAbove 1 (L'.rollback restore a.mark).store τ →
            AgreeFrom a.saved (start.rollback restore a.mark).store τ) ∧
        ∀ v, keptXY v → a.frontier ≤ age v → 1 ≤ xAbove v) ∧
      SoundReset keptXY age xAbove (fun _ => 1) 2
        (Reaches (start.rollback restore 0).store (.var "y")) ∧
      ¬ SegmentOrder keptXY age xAbove (fun _ => 1) (· = 2) := by
  have hold : Retains start (.var "x") [⟨0, .var "y"⟩] keptXY := by
    refine ⟨fun v member => .inl (by simpa [vars] using member), fun c mem v member => ?_,
      (fun _ _ bound => by cases bound), by simp [start]⟩
    obtain rfl := List.mem_singleton.mp mem
    exact .inr (by simpa [vars] using member)
  have reached : ∀ v, Reaches (start.rollback restore 0).store (.var "y") v → v = "y" :=
    fun v reach => by simpa [vars] using reaches_unbound (fun _ _ => rfl) reach
  refine ⟨.here (by decide), fun reach => absurd (reached "x" reach) (by decide),
    (collection_sound_iff (live := [⟨⟨0, .var "y"⟩, 2⟩]) (age := age) (place := xAbove)
      (moveMark := fun _ => 1) hold fun a mem v reach => ?_).mpr fun a mem v kept which => ?_,
    ⟨fun v reach => ?_, fun v kept => ?_⟩, fun order => ?_⟩
  · obtain rfl := List.mem_singleton.mp mem
    obtain rfl := reached v reach
    decide
  · obtain rfl := List.mem_singleton.mp mem
    rcases kept with rfl | rfl
    · rcases which with reach | late
      · exact absurd (reached "x" reach) (by decide)
      · exact absurd late (by decide)
    · decide
  · obtain rfl := reached v reach
    exact ⟨.inr rfl, by decide⟩
  · rcases kept with rfl | rfl <;> decide
  · exact absurd ((order.below_iff 2 rfl "x" (.inl rfl)).mp (by decide)) (by decide)

/-- A copy that puts `y` at `0` and everything else at `1`. -/
def yBelow (v : Var) : ℕ := if v = "y" then 0 else 1

/-- **Interleaving two segments.**  From the start, an alternative with heap mark `1` holds `x`,
allocated before the mark, and the continuation holds `y`, allocated since.  A copy puts `y` at
`0`, below `x` at `1`.  A moved mark at or below a variable the retry reaches changes its view:
at `1`, where a count of the survivors allocated below the mark puts it, the reset frees `x`,
and the retry's view changes for some reclamation and some content of the freed cells.  A moved
mark above a variable allocated since the mark keeps the view and keeps that variable until the
next collection: at `2` the view is kept, and `y` stays although the retry does not reach it.
No moved mark both keeps the view and frees `y`.  A frontier reset keeps every binding below the
frontier: changing `x`, at `1`, is a reset to `1`; changing `y`, at `0`, is not. -/
theorem interleaving_control :
    ¬ (∀ L', Reclaims keptXY start L' → ∀ τ,
        FrontierReset yBelow 1 (L'.rollback restore 0).store τ →
          AgreeFrom (.var "x") (start.rollback restore 0).store τ) ∧
      (∀ L', Reclaims keptXY start L' → ∀ τ,
        FrontierReset yBelow 2 (L'.rollback restore 0).store τ →
          AgreeFrom (.var "x") (start.rollback restore 0).store τ) ∧
      (yBelow "y" < 2 ∧ 1 ≤ age "y" ∧
        ¬ Reaches (start.rollback restore 0).store (.var "x") "y") ∧
      (∀ t, ¬ SoundReset keptXY age yBelow (fun _ => t) 1
        (Reaches (start.rollback restore 0).store (.var "x"))) ∧
      FrontierReset yBelow 1 start.store (Function.update start.store "x" (some a)) ∧
      ¬ FrontierReset yBelow 1 start.store (Function.update start.store "y" (some a)) := by
  have hold : Retains start (.var "y") [⟨0, .var "x"⟩] keptXY := by
    refine ⟨fun v member => .inr (by simpa [vars] using member), fun c mem v member => ?_,
      (fun _ _ bound => by cases bound), by simp [start]⟩
    obtain rfl := List.mem_singleton.mp mem
    exact .inl (by simpa [vars] using member)
  refine ⟨fun kept => absurd ((reset_keeps_retry_iff hold List.mem_cons_self yBelow 1).mp kept
      "x" (.here (by decide))) (by decide),
    (reset_keeps_retry_iff hold List.mem_cons_self yBelow 2).mpr fun v reach => ?_,
    ⟨by decide, by decide, fun reach => absurd (reaches_unbound (fun _ _ => rfl) reach)
      (by decide)⟩, fun t sound => ?_, fun v below => ?_, fun reset => ?_⟩
  · obtain rfl : v = "x" := by simpa [vars] using reaches_unbound (fun _ _ => rfl) reach
    decide
  · have keeps : yBelow "x" < t := (sound.keeps "x" (.here (by decide))).2
    have frees : t ≤ yBelow "y" := sound.frees "y" (.inr rfl) (by decide)
    rw [show yBelow "x" = 1 by decide] at keeps
    rw [show yBelow "y" = 0 by decide] at frees
    omega
  · have other : v ≠ "x" := by
      rintro rfl
      exact absurd below (by decide)
    exact Function.update_of_ne other _ _
  · exact absurd (reset "y" (by decide)) (by decide)

/-- The survivors `x` and `z`. -/
abbrev keptXZ (v : Var) : Prop := v = "x" ∨ v = "z"

/-- A copy that puts `x` at `5`, `z` at `0` and everything else at `9`. -/
def placeXZ (v : Var) : ℕ := if v = "x" then 5 else if v = "z" then 0 else 9

/-- Moved marks out of order: the heap mark `2` moves to `10`, the heap mark `3` to `3`. -/
def crossMarks (h : ℕ) : ℕ := if h = 2 then 10 else if h = 3 then 3 else 0

/-- Two alternatives saved at the start, newest first: heap mark `3` with roots `z`, and heap
mark `2` with roots `x`. -/
def crossLive : List (FrontierChoicePoint ℕ) := [⟨⟨0, .var "z"⟩, 3⟩, ⟨⟨0, .var "x"⟩, 2⟩]

/-- `x := a`: a reset to `3` freed the cell of `x`, and the computation reused it. -/
def xReused : Subst := Function.update start.store "x" (some a)

/-- **Moved marks out of order break a run.**  The alternatives of `crossLive` form a stack, and
each retry reaches only its roots, placed below its moved mark, so each reset alone keeps its
view after every reclamation outside `{x, z}`, whatever the freed cells hold.  But the newer
heap mark moves below the older one, and `x`, which the older retry reaches, lies between the
moved marks.  Retrying the newer alternative resets the frontier to `3`, which frees the cell of
`x`, here reused for `x := a`; the older retry after it reads `x` bound. -/
theorem crossing_marks_control :
    Stacked crossLive ∧
      (∀ c ∈ crossLive, ∀ y, Reaches (start.rollback restore c.mark).store c.saved y →
        placeXZ y < crossMarks c.frontier) ∧
      (∀ c ∈ crossLive, ∀ L', Reclaims keptXZ start L' → ∀ τ,
        FrontierReset placeXZ (crossMarks c.frontier) (L'.rollback restore c.mark).store τ →
          AgreeFrom c.saved (start.rollback restore c.mark).store τ) ∧
      crossMarks 3 < crossMarks 2 ∧ Retries placeXZ crossMarks start crossLive [xReused, xReused] ∧
      ¬ List.Forall₂ (fun c τ => AgreeFrom c.saved (start.rollback restore c.mark).store τ)
        crossLive [xReused, xReused] := by
  have placed : ∀ c ∈ crossLive, ∀ y, Reaches (start.rollback restore c.mark).store c.saved y →
      placeXZ y < crossMarks c.frontier := by
    intro c mem y reach
    simp only [crossLive, List.mem_cons, List.not_mem_nil, or_false] at mem
    rcases mem with rfl | rfl
    · obtain rfl : y = "z" := by simpa [vars] using reaches_unbound (fun _ _ => rfl) reach
      decide
    · obtain rfl : y = "x" := by simpa [vars] using reaches_unbound (fun _ _ => rfl) reach
      decide
  have hold : Retains start done (crossLive.map (·.toChoicePoint)) keptXZ := by
    refine ⟨by simp [done, vars], fun c mem v member => ?_, (fun _ _ bound => by cases bound),
      by simp [start]⟩
    simp only [crossLive, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil,
      or_false] at mem
    rcases mem with rfl | rfl
    · exact .inr (by simpa [vars] using member)
    · exact .inl (by simpa [vars] using member)
  refine ⟨by simp [Stacked, crossLive], placed, fun c mem => (reset_keeps_retry_iff hold
      (List.mem_map_of_mem mem) placeXZ _).mpr (placed c mem), by decide,
    .cons .refl (fun v below => ?_) (.cons .refl (fun _ _ => rfl) (.nil _)),
    fun kept => absurd ((List.forall₂_cons.mp (List.forall₂_cons.mp kept).2).1 "x"
      (.here (by decide))) (by decide)⟩
  have other : v ≠ "x" := by
    rintro rfl
    exact absurd below (by decide)
  exact Function.update_of_ne other _ _

/-- Allocation positions for the early-reset control: garbage `q`, then `x`, then the rest. -/
def age3 (v : Var) : ℕ := if v = "q" then 0 else if v = "x" then 1 else 2

/-- **Early reset, then a collection, then any run.**  In `transientX`, whose alternative gets
heap mark `2` here, every region retaining the state holds `w`; resetting the record of `x` early
releases it (`early_reset_releases`).  The region `{x}` then retains the state, the collection
reclaims the binding of `w`, and sliding moves `x` down from `1` to `0` and the heap mark from
`2` to `1`.  Runs of retries exist, and every one keeps every view. -/
theorem earlyReset_collection_control :
    start.store "w" ≠ transientXReset.store "w" ∧ rank {1} (age3 "x") < age3 "x" ∧
      (∃ views, Retries (fun v => rank {1} (age3 v)) (rank {1})
        ⟨start.store, transientXReset.log⟩ [⟨⟨0, .var "x"⟩, 2⟩] views) ∧
      ∀ views, Retries (fun v => rank {1} (age3 v)) (rank {1}) ⟨start.store, transientXReset.log⟩
          [⟨⟨0, .var "x"⟩, 2⟩] views →
        AgreeFrom done transientX.store start.store ∧ List.Forall₂
          (fun (c : FrontierChoicePoint ℕ) τ =>
            AgreeFrom c.saved (transientX.rollback restore c.mark).store τ)
          [⟨⟨0, .var "x"⟩, 2⟩] views :=
  ⟨by decide, by decide, ⟨_, .cons .refl (fun _ _ => rfl) (.nil _)⟩,
    fun _ run => earlyReset_collection_keeps_views (L := transientX)
    (older := []) (newer := [⟨"w", none⟩]) (r := ⟨"x", none⟩) (ρ := done)
    (live := [⟨⟨0, .var "x"⟩, 2⟩]) (R := (· = "x")) (L' := ⟨start.store, transientXReset.log⟩)
    (place := fun v => rank {1} (age3 v)) (moveMark := rank {1}) rfl (by decide)
    (not_reaches_of_vars_nil rfl)
    (fun _ mem above => by obtain rfl := List.mem_singleton.mp mem; exact absurd above (by decide))
    early_reset_releases.2.2.2 ⟨rfl, fun _ inX => by obtain rfl := inX; decide⟩
    (fun _ mem => by obtain rfl := List.mem_singleton.mp mem; decide) (by simp [Stacked])
    (fun _ mem y reach => by
      obtain rfl := List.mem_singleton.mp mem
      obtain rfl : y = "x" := by
        simpa [vars] using reaches_unbound (fun v member => by
          obtain rfl : v = "x" := by simpa [vars] using member
          decide) reach
      decide)
    (fun _ _ _ _ below => rank_mono {1} below) run⟩

/-- **A retry that reaches a variable bound since its mark.**  From the start, an alternative
saved with roots `x`, then `x := a`, logged (`boundX`).  The retry reaches `x`, which the record
above the mark gives back.  Substituting the current bindings into the roots and dropping the
record reads `a` where the retry read `x` unbound. -/
theorem substitute_reads_bound_since :
    Reaches (boundX.rollback restore 0).store (.var "x") "x" ∧
      (∃ r ∈ boundX.log.drop 0, r.1 = "x") ∧
      (subst ((⟨boundX.store, boundX.log.take 0⟩ : Bindings).rollback restore
          (boundX.log.take 0).length).store)^[0] ((subst boundX.store)^[1] (.var "x")) ≠
        (subst (boundX.rollback restore 0).store)^[0 + 1] (.var "x") :=
  ⟨.here (by decide), ⟨⟨"x", none⟩, by simp [boundX, start, Logged.write,
    SubstitutionAlgebra.empty], rfl⟩, by decide⟩

/-- The term `(f u)`. -/
def fu : Atom := .expression [.symbol "f", .var "u"]

/-- The term `(k y x)`. -/
def kyx : Atom := .expression [.symbol "k", .var "y", .var "x"]

/-- `x := (f u)`; then an alternative holding `x` is saved. -/
def firstSaved : Bindings := start.write "x" (some fu)

/-- Then `g := a`; then a second alternative, holding `(k y x)`, is saved. -/
def secondSaved : Bindings := firstSaved.write "g" (some a)

/-- Then `v := b`; the continuation holds `v`. -/
def twoSaved : Bindings := secondSaved.write "v" (some b)

/-- Allocation positions: `x`, `u`, `y`, `g`, then the rest. -/
def order5 (w : Var) : ℕ :=
  if w = "x" then 0 else if w = "u" then 1 else if w = "y" then 2 else if w = "g" then 3 else 4

/-- The two alternatives of `twoSaved`, newest first: the second, saved after `y` and `g` were
allocated, and the first, saved after `x` and `u`. -/
def twoLive : List (FrontierChoicePoint ℕ) := [⟨⟨2, kyx⟩, 4⟩, ⟨⟨1, .var "x"⟩, 2⟩]

/-- The variables `u` and `y`. -/
abbrev keptUY (w : Var) : Prop := w = "u" ∨ w = "y"

/-- **The copy step under two alternatives, retried in sequence.**  In `twoSaved` neither retry
reaches a variable bound since its mark: the first reaches `x` and `u`, the second `y`, `x` and
`u`, while `g` and `v` were bound since.  Substituting the current bindings twice and dropping
every record leaves the continuation `b`, the first alternative `(f u)` and the second
`(k y (f u))`.  The region `{u, y}` retains that state and the empty store reclaims it; sliding
`u` and `y` down puts what each retry reaches below its moved mark and keeps the moved marks in
order.  Runs of retries exist, such as one that writes `g` with a record and `n` without one
before the first retry, and every run keeps every view, two passes further. -/
theorem copy_keeps_views_control :
    (∃ views, Retries (fun w => rank {1, 2} (order5 w)) (rank {1, 2}) start (twoLive.map fun a =>
      ⟨⟨(twoSaved.log.take 0).length, (subst twoSaved.store)^[2] a.saved⟩, a.frontier⟩) views) ∧
      ∀ views, Retries (fun w => rank {1, 2} (order5 w)) (rank {1, 2}) start (twoLive.map fun a =>
          ⟨⟨(twoSaved.log.take 0).length, (subst twoSaved.store)^[2] a.saved⟩, a.frontier⟩) views →
        (∀ n, (subst start.store)^[n] ((subst twoSaved.store)^[2] (.var "v")) =
          (subst twoSaved.store)^[n + 2] (.var "v")) ∧
        List.Forall₂ (fun a τ => ∀ n, (subst τ)^[n] ((subst twoSaved.store)^[2] a.saved) =
          (subst (twoSaved.rollback restore a.mark).store)^[n + 2] a.saved) twoLive views := by
  have first : ∀ w, Reaches (twoSaved.rollback restore 1).store (.var "x") w →
      w = "x" ∨ w = "u" := by
    refine fun w reach => reaches_mem_of_outClosed (L := fun w => w = "x" ∨ w = "u") ?_
      (by simp [vars]) reach
    intro z t bound inZ w member
    rcases inZ with rfl | rfl
    · rw [show (twoSaved.rollback restore 1).store "x" = some fu by decide] at bound
      cases bound
      simp [fu, vars, vars.varsList] at member
      exact .inr member
    · rw [show (twoSaved.rollback restore 1).store "u" = none by decide] at bound
      cases bound
  have second : ∀ w, Reaches (twoSaved.rollback restore 2).store kyx w →
      w = "x" ∨ w = "u" ∨ w = "y" := by
    refine fun w reach => reaches_mem_of_outClosed (L := fun w => w = "x" ∨ w = "u" ∨ w = "y")
      ?_ (by simp [kyx, vars, vars.varsList]) reach
    intro z t bound inZ w member
    rcases inZ with rfl | rfl | rfl
    · rw [show (twoSaved.rollback restore 2).store "x" = some fu by decide] at bound
      cases bound
      simp [fu, vars, vars.varsList] at member
      exact .inr (.inl member)
    · rw [show (twoSaved.rollback restore 2).store "u" = none by decide] at bound
      cases bound
    · rw [show (twoSaved.rollback restore 2).store "y" = none by decide] at bound
      cases bound
  have notSince : ∀ a ∈ twoLive, ∀ w, Reaches (twoSaved.rollback restore a.mark).store a.saved w →
      ∀ r ∈ twoSaved.log.drop a.mark, r.1 ≠ w := by
    intro a mem w reach r above same
    subst same
    simp only [twoLive, List.mem_cons, List.not_mem_nil, or_false] at mem
    rcases mem with rfl | rfl
    · have keys : ∀ s ∈ twoSaved.log.drop 2, ¬ (s.1 = "x" ∨ s.1 = "u" ∨ s.1 = "y") := by decide
      exact keys r above (second r.1 reach)
    · have keys : ∀ s ∈ twoSaved.log.drop 1, ¬ (s.1 = "x" ∨ s.1 = "u") := by decide
      exact keys r above (first r.1 reach)
  have placed : ∀ a ∈ twoLive, ∀ w, Reaches (twoSaved.rollback restore a.mark).store a.saved w →
      rank {1, 2} (order5 w) < rank {1, 2} a.frontier := by
    intro a mem w reach
    simp only [twoLive, List.mem_cons, List.not_mem_nil, or_false] at mem
    rcases mem with rfl | rfl
    · rcases second w reach with rfl | rfl | rfl <;> decide
    · rcases first w reach with rfl | rfl <;> decide
  have hold : Retains ⟨twoSaved.store, twoSaved.log.take 0⟩ ((subst twoSaved.store)^[2] (.var "v"))
      (twoLive.map fun a => ⟨(twoSaved.log.take 0).length, (subst twoSaved.store)^[2] a.saved⟩)
      keptUY := by
    refine ⟨by decide, by decide, ?_, by simp⟩
    intro z t bound inZ w member
    change twoSaved.store z = some t at bound
    rcases inZ with rfl | rfl
    · rw [show twoSaved.store "u" = none by decide] at bound
      cases bound
    · rw [show twoSaved.store "y" = none by decide] at bound
      cases bound
  have reclaim : Reclaims keptUY ⟨twoSaved.store, twoSaved.log.take 0⟩ start :=
    ⟨by simp [start], fun w inW => by rcases inW with rfl | rfl <;> decide⟩
  exact ⟨⟨_, .cons (.tail (.single (.nested (.write _ "g" (some b))))
      (.above (τ := Function.update (start.write "g" (some b)).store "n" (some a)) fun w below =>
        Function.update_of_ne (by rintro rfl; exact absurd below (by decide)) _ _))
    (fun _ _ => rfl) (.cons .refl (fun _ _ => rfl) (.nil _))⟩,
    fun _ run => copy_keeps_views notSince (by simp [Stacked, twoLive]) placed
      (fun _ _ _ _ below => rank_mono {1, 2} below) 2 0 hold reclaim run⟩

end Controls

#print axioms AgreeFrom.reaches_iff
#print axioms AgreeFrom.subst_iterate
#print axioms retention
#print axioms Retains.reached
#print axioms marked_retains
#print axioms marked_least
#print axioms Retains.retry
#print axioms Retains.write
#print axioms Retains.alloc
#print axioms Retains.push
#print axioms Retains.cut
#print axioms Reclaims.write
#print axioms Reclaims.rollback
#print axioms Reclaims.alloc
#print axioms rollback_unchanged_iff
#print axioms current_unchanged_iff
#print axioms earlyReset_unobserved
#print axioms earlyReset_unobserved_above
#print axioms earlyReset_all_live
#print axioms retry_retains_nested
#print axioms retains_outside_fresh
#print axioms retry_reclaims_transient
#print axioms Controls.saved_roots_needed
#print axioms Controls.restored_bindings_needed
#print axioms Controls.logged_binding_not_read_by_retry
#print axioms Controls.log_as_roots_control
#print axioms Controls.early_reset_reached_control
#print axioms Controls.early_reset_later_mark_control
#print axioms Controls.early_reset_releases
#print axioms Controls.retry_reclaims_transient_control
#print axioms Controls.unlogged_write_leaks
#print axioms AgreeFrom.trans
#print axioms reaches_of_reaches_iterate
#print axioms SegmentOrder.soundReset
#print axioms soundReset_iff
#print axioms rank_segmentOrder
#print axioms reset_keeps_retry_iff
#print axioms retry_reads_below
#print axioms collection_sound_iff
#print axioms Continues.rollback
#print axioms Retries.keeps
#print axioms run_keeps_views
#print axioms collection_keeps_views
#print axioms earlyReset_collection_keeps_views
#print axioms exists_reaches_of_agree_outside
#print axioms retry_reaches_logged_iff
#print axioms agreeFrom_of_notSince
#print axioms substitute_keeps_views
#print axioms copy_keeps_views
#print axioms Controls.rejuvenation_control
#print axioms Controls.interleaving_control
#print axioms Controls.crossing_marks_control
#print axioms Controls.earlyReset_collection_control
#print axioms Controls.substitute_reads_bound_since
#print axioms Controls.copy_keeps_views_control

end Mettapedia.Languages.MeTTa.ChoicePointReclamation
