module

public import Mettapedia.Languages.MeTTa.TypedSpacePlanPolling
public import Mettapedia.Languages.MeTTa.TypedSpacePlanMap
public import Mettapedia.Languages.MeTTa.SpaceTheory.Atoms
public import Mettapedia.GSLT.Contracts.LiveTheoryProjections

/-!
# Typed snapshots and live theory reads

A static type can prove that a catalogue never sees a particular class
of writes. In general it licenses an index for each current snapshot
but does not preserve old answers. Reuse across edits also needs the
read footprint of the live theory, including negative lookups.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.MeTTa.TypedSpacePlan

open SpaceKindEngine SpaceKindRefinement SpaceKindTheories SpacePlanBasis

universe u v w i j
variable {α : Type u} {T U : α → Prop} {xs ys : List α} {x : α}
  {P R : Plan α} {cmd : Command α} {E : Engine.{u,v} α}

namespace Live

open Mettapedia.GSLT.Contracts.LiveTheoryProjections
open Mettapedia.Machines
open Mettapedia.Machines.VersionedValidation
open Mettapedia.GSLT.Contracts.ReadWindowCuts (Cut)
open Cursor.Polling

variable {N S R : Type*} {m : Nat}

/-- All snapshots of a fixed type give identical catalogues exactly
when no inhabitant can contribute to the role. The empty snapshot and
each singleton already decide the necessity. -/
theorem catalogue_stable_iff (T : R → Prop) (c : Classifier N R) (k : Role) :
    (∀ xs ys, Valid T xs → Valid T ys → catalog c k xs = catalog c k ys) ↔
      ∀ r, T r → c k r = none := by
  have empty (xs : List R) : catalog c k xs = catalog c k [] ↔ ∀ r ∈ xs, c k r = none :=
    by simpa only [List.nil_append] using append_catalog_iff c k [] xs
  constructor
  · intro all x hx
    exact (empty [x]).mp (all [x] [] ((valid_single ..).mpr hx) (by simp [Valid]))
      x List.mem_cons_self
  · intro excluded xs ys left right
    exact ((empty xs).mpr (fun x mem => excluded _ (left x mem))).trans
      ((empty ys).mpr (fun x mem => excluded _ (right x mem))).symm

theorem excluded_role [DecidableEq S] [DecidableEq N] [DecidableEq R]
    (T : R → Prop) (c : Classifier N R) (k : Role)
    (excluded : ∀ r, T r → c k r = none) (history : Cut m → World S R) (s : S)
    (typed : ∀ i, Valid T ((history i).occurrences s)) (i : Fin m) :
    revision c history i.succ (.catalog s k) = revision c history i.castSucc (.catalog s k) := by
  have same := (catalogue_stable_iff ..).mpr excluded _ _ (typed i.succ) (typed i.castSucc)
  rw [revision_step, ite_eq_right (fun ne => ne (congrArg (Reply.rows (Space := S)) same)), Nat.add_zero]

theorem named [DecidableEq N] (c : Classifier N R) (world : World S R)
    (s : S) (k : Role) (name : N) :
    (ReadOnlyQuery.run (read c world) (atName s k name)).answer =
      (world.occurrences s).filter (selects c k name) := by
  change (catalog c k (world.occurrences s)).filter (selects c k name) = _
  rw [catalog, List.filter_filter]
  apply List.filter_congr
  intro r _
  cases tag : c k r <;> simp [selects, tag]

/-- Even if the rows do not change, a different reading must preserve
the role-and-name test on every admissible occurrence. Checking every
singleton is necessary as well as sufficient. -/
theorem reading_iff [DecidableEq N] (T : R → Prop) (source target : Classifier N R)
    (s : S) (k : Role) (name : N) :
    (∀ world : World S R, Valid T (world.occurrences s) →
      (ReadOnlyQuery.run (read source world) (atName s k name)).answer =
      (ReadOnlyQuery.run (read target world) (atName s k name)).answer) ↔
      ∀ a, T a → selects source k name a = selects target k name a := by
  constructor
  · intro reuse a typed
    let singleton : World S R := ⟨fun t => [t], fun _ => [a]⟩
    have same := reuse singleton ((valid_single ..).mpr typed)
    rw [named, named] at same
    change [a].filter _ = [a].filter _ at same
    cases x : selects source k name a <;> cases y : selects target k name a <;>
      simp [x,y] at same ⊢
  · intro agree world typed
    rw [named, named]
    exact List.filter_congr (fun a mem => agree a (typed a mem))

/-- A validated cache can provide the old reply to the current indexed
cursor. The row type ensures coverage at the current cut. Revision
evidence identifies the old answer independently of this coverage. -/
theorem replay_cursor {A : Type} [DecidableEq S] [DecidableEq N] [DecidableEq A]
    {T : A → Prop} (c : Classifier N A) (history : Cut m → World S A)
    (s : S) (k : Role) (name : N) {old now : Cut m} (later : old ≤ now)
    (typed : Valid T ((history now).occurrences s)) {candidate : A → Bool}
    (covers : Covers T (selects c k name) candidate)
    (valid : StampAgrees (revision c history) now
      (takeStamp protects (revision c history) old
        (ReadOnlyQuery.run (read c (history old)) (atName s k name)).reads)) :
    let ys := ((history now).occurrences s).filter candidate
    Reads (Snapshot.scan (selects c k name)) .all ys (ys.length+1)
      (ReadOnlyQuery.run (read c (history old)) (atName s k name)).answer .exhausted [] := by
  rw [← replay c history later (atName s k name) valid, named]
  exact ((poll_iff ..).mpr covers _ typed).1

/-! ## The existing MeTTa occurrence classifier -/

open OSLFCore (Atom)
open SpaceTheory

def family : Role → Option Atoms.Family
  | .rewrite => some .rule
  | .typing => some .typing
  | .equation => none

def classifier : Classifier String Atom := fun k row =>
  let t := Atoms.classify row
  if t.kind.family = family k then some t.head else none

/-- Name selection includes wildcard-headed definitions and keeps all
occurrences, exactly as in the MeTTa occurrence reader. -/
theorem rule_rows (xs : List Atom) (name : String) :
    (Atoms.candidates .rule name (Atoms.annotate Atoms.classify xs)).map Atoms.Occurrence.atom =
      xs.filter (selects classifier .rewrite name) := by
  simp only [Atoms.candidates, Atoms.annotate, List.filter_map, List.map_map, Function.comp_def]
  refine (List.map_id _).trans ?_
  apply List.filter_congr
  intro a _
  cases head : (Atoms.classify a).head with
  | none =>
    by_cases role : (Atoms.classify a).kind.family = some .rule <;>
      simp [selects, classifier, family, head, role]
  | some h =>
    by_cases role : (Atoms.classify a).kind.family = some .rule <;>
      simp [selects, classifier, family, head, role]

/-- A rigid-head-only index is usable on rule candidates exactly when
the type rules out wildcard-headed definitions. -/
theorem rigid_index_iff (T : Atom → Prop) (name : String) :
    Covers T (selects classifier .rewrite name) (fun a => decide ((Atoms.classify a).head = some name)) ↔
      ∀ a, T a → (Atoms.classify a).kind.family = some .rule → (Atoms.classify a).head ≠ none := by
  constructor
  · intro cover a allowed role wildcard
    have hit := cover a allowed (by simp [selects, classifier, family, role, wildcard])
    simp [wildcard] at hit
  · intro rigid a allowed hit
    by_cases role : (Atoms.classify a).kind.family = some .rule
    · cases h : (Atoms.classify a).head with
      | none => exact (rigid a allowed role h).elim
      | some found =>
        simpa [selects, classifier, family, role, h] using hit
    · simp [selects, classifier, family, role] at hit

namespace Replacement

/-- Every allowed row is a nullary definition for the same head and a
natural-number literal. Both the kind and head are fixed. -/
def row (n : Nat) : Atom :=
  .expression [.symbol "=", .expression [.symbol "answer"], .grounded (.int n)]

def allowed (a : Atom) := ∃ n : Nat, a = row n

def key (a : Atom) := (Atoms.classify a).head

theorem rigid :
    Covers allowed (selects classifier .rewrite "answer")
      (fun a => decide ((Atoms.classify a).head = some "answer")) := by
  apply (rigid_index_iff ..).mpr
  rintro _ ⟨n, rfl⟩ _
  nofun

def oldRows : List Atom := [row 0]

def newRows : List Atom := edit (mapPlan key (.replace key)) oldRows (.add (row 1))

theorem replaced : newRows = [row 1] :=
  ordered_singleton (.replace key) _ _ rfl

theorem both_typed :
    Valid allowed oldRows ∧ Valid allowed newRows ∧ oldRows.map key = newRows.map key ∧
      oldRows.length = newRows.length := by
  have old : Valid allowed oldRows := (valid_single ..).mpr ⟨0, rfl⟩
  have new : Valid allowed newRows :=
    (replace_closed allowed key).ordered.closed _ old _ (.add ⟨1, rfl⟩)
  exact ⟨old, new, by rw [replaced]; rfl, by rw [replaced]; rfl⟩

def history (i : Cut 1) : World Bool Atom :=
  ⟨fun s => [s], fun s => if s then if i.val = 0 then oldRows else newRows else []⟩

theorem typed (i : Cut 1) (s : Bool) : Valid allowed ((history i).occurrences s) := by
  cases s with
  | false => simp [history, Valid]
  | true =>
    by_cases atStart : i.val = 0
    · simpa [history, atStart] using both_typed.1
    · simpa [history, atStart] using both_typed.2.1

def query : ReadOnlyQuery.Program (Port Bool String) (Reply Bool Atom) (List Atom) :=
  atName true .rewrite "answer"

theorem replies :
    (ReadOnlyQuery.run (read classifier (history 0)) query).answer = [row 0] ∧
    (ReadOnlyQuery.run (read classifier (history 1)) query).answer = [row 1] := by
  constructor
  · rfl
  · rw [query, named]
    change newRows.filter _ = _
    rw [replaced]
    rfl

theorem different :
    (ReadOnlyQuery.run (read classifier (history 1)) query).answer ≠
      (ReadOnlyQuery.run (read classifier (history 0)) query).answer := by
  rw [replies.2, replies.1]
  intro eq
  cases eq

theorem revision_changed :
    revision classifier history 1 (.catalog true .rewrite) =
      revision classifier history 0 (.catalog true .rewrite) + 1 := by
  have result := revision_step classifier history (0 : Fin 1) (.catalog true .rewrite)
  have changed : fieldRead classifier (history (0 : Fin 1).succ) (.catalog true .rewrite) ≠
      fieldRead classifier (history (0 : Fin 1).castSucc) (.catalog true .rewrite) := by
    intro same
    apply different
    change (match project classifier (.named true .rewrite "answer")
        (fieldRead classifier (history (0 : Fin 1).succ) (.catalog true .rewrite)) with
      | .rows xs => xs
      | .path _ => []) = _
    rw [same]
    rfl
  rw [ite_eq_left changed] at result
  exact result

/-- The old stamp fails even though both snapshots have the same type,
have identical key lists and permit exactly the same head index. -/
theorem stale :
    ¬ StampAgrees (revision classifier history) 1
      (takeStamp protects (revision classifier history) 0
        (ReadOnlyQuery.run (read classifier (history 0)) query).reads) := by
  intro valid
  apply different
  rw [replay classifier history (show (0 : Cut 1) ≤ 1 by decide) query valid]

/-- One profile treats ordinary definitions as callable, another
requires an explicitly directed declaration. Both see the same atoms. -/
def directedOnly : Classifier String Atom := fun k a =>
  if k = .rewrite ∧ (Atoms.classify a).kind = .definition then none else classifier k a

theorem same_rows_new_reading :
    Valid allowed ((history 0).occurrences true) ∧
      (ReadOnlyQuery.run (read classifier (history 0)) query).answer = [row 0] ∧
      (ReadOnlyQuery.run (read directedOnly (history 0)) query).answer = [] ∧
      read classifier (history 0) (.whole (.raw true)) =
        read directedOnly (history 0) (.whole (.raw true)) := by
  exact ⟨typed 0 true, replies.1, rfl, rfl⟩

end Replacement

end Live

end Mettapedia.Languages.MeTTa.TypedSpacePlan
