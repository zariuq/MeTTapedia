module

public import Mettapedia.Machines.BucketProbe

/-!
# Indexing rows by a key held only in the owning store

A bucket retains a handle and a filter tag. The row supplies the actual
key, so moving a store or changing a handle need not copy keys into the
index. A partial renumbering can both drop rows and change the numbers
of survivors. The only stability requirement is on surviving entries.
Order within a bucket may change, including swap-with-last deletion.

An old answer may have been replaced by a newer owner before collection.
Erasing the old handle preserves the new owner's answer even when their
keys coincide.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Machines.BucketProbe.RowIndex

variable {B K I J T : Type}

/-- Retain a bucket itinerary and filter when the backing rows move. -/
def moved (p : Layout B K I T) (key : J → K) : Layout B K J T :=
  ⟨key, p.path, p.candidate⟩

/-- The order may change. Every retained row remains in its bucket and
the marks leading to it are preserved. -/
structure Transfers (t : Table B I T) (f : I → Option J) (u : Table B J T) : Prop where
  marks : ∀ b, t.overflow b = true → u.overflow b = true
  rows : ∀ b x, x ∈ u.row b ↔
    ∃ e ∈ t.row b, f e.id = some x.id ∧ e.tag = x.tag

def Stable (p : Layout B K I T) (t : Table B I T) (f : I → Option J) (key : J → K) :=
  ∀ i, Stored t i → ∀ j, f i = some j → p.key i = key j

variable {t : Table B I T} {u : Table B J T} {f : I → Option J}
    {p : Layout B K I T} {key : J → K}

theorem Transfers.stored (tr : Transfers t f u) (j : J) :
    Stored u j ↔ ∃ i, Stored t i ∧ f i = some j := by
  constructor
  · rintro ⟨b,x,h,rfl⟩
    obtain ⟨e,he,eq,_⟩ := (tr.rows b x).mp h
    exact ⟨e.id, ⟨b,e,he,rfl⟩,eq⟩
  · rintro ⟨i,⟨b,e,he,rfl⟩,eq⟩
    exact ⟨b,⟨j,e.tag⟩,(tr.rows b _).mpr ⟨e,he,eq,rfl⟩,rfl⟩

theorem Transfers.visible (tr : Transfers t f u) (stable : Stable p t f key)
    (ok : Visible p t) : Visible (moved p key) u := by
  intro b x hx
  obtain ⟨e,he,matchId,tag⟩ := (tr.rows b x).mp hx
  obtain ⟨test,prior,later,eq,marks⟩ := ok b e he
  have same := stable e.id ⟨b,e,he,rfl⟩ _ matchId
  change p.candidate x.tag (key x.id) = true ∧ Reach u (p.path (key x.id)) b
  rw [← same, ← tag]
  exact ⟨test,prior,later,eq,fun a ha => tr.marks _ (marks a ha)⟩

theorem Transfers.canonical (tr : Transfers t f u) (stable : Stable p t f key)
    (unique : Canonical p t) : Canonical (moved p key) u := by
  intro i j hi hj eq
  obtain ⟨x,hx,left⟩ := (tr.stored i).mp hi
  obtain ⟨y,hy,right⟩ := (tr.stored j).mp hj
  have same := unique x y hx hy
    ((stable _ hx _ left).trans (eq.trans (stable _ hy _ right).symm))
  exact Option.some.inj (left.symm.trans ((congrArg f same).trans right))

/-- Keys can be read from either store. The old lookup's actual handle,
including the case of a miss, determines exactly the new result. -/
theorem Transfers.lookup_eq [DecidableEq K] (tr : Transfers t f u)
    (stable : Stable p t f key) (ok : Visible p t) (unique : Canonical p t) (k : K) :
    lookup (moved p key) u k = (lookup p t k).bind f := by
  apply Option.ext
  intro j
  rw [lookup_iff (tr.visible stable ok) (tr.canonical stable unique),tr.stored,Option.bind_eq_some_iff]
  constructor
  · rintro ⟨⟨i,hi,number⟩,found⟩
    exact ⟨i,(lookup_iff ok unique).mpr ⟨hi,(stable i hi j number).trans found⟩,number⟩
  · rintro ⟨i,hit,number⟩
    obtain ⟨hi,found⟩ := sound hit
    exact ⟨⟨i,hi,number⟩,(stable i hi j number).symm.trans found⟩

/-- A stable compaction. A client with a packed bucket may permute the
result or keep additional overflow marks without affecting the theorem. -/
def transfer (t : Table B I T) (f : I → Option J) : Table B J T where
  row b := (t.row b).filterMap fun e => (f e.id).map fun j => ⟨j,e.tag⟩
  overflow := t.overflow

theorem transfer_rows (t : Table B I T) (f : I → Option J) :
    Transfers t f (transfer t f) := by
  refine ⟨fun _ h => h, ?_⟩
  rintro b ⟨j,tag⟩
  simp [transfer,List.mem_filterMap,Option.map_eq_some_iff]

theorem transfer_fits {ways : Nat} (fits : Fits ways t) (f : I → Option J) :
    Fits ways (transfer t f) :=
  fun b => le_trans (List.length_filterMap_le _ _) (fits b)

/-- Discard by identity. If the key has a different owner, discarding
the previous handle must leave the current one alone. -/
def retire [DecidableEq I] (old i : I) := if i = old then none else some i

theorem retired [DecidableEq I] [DecidableEq K] (ok : Visible p t) (unique : Canonical p t)
    (old : I) (k : K) : lookup p (transfer t (retire old)) k =
      if lookup p t k = some old then none else lookup p t k := by
  have stable : Stable p t (retire old) p.key := by
    intro i _ j live
    unfold retire at live
    split at live
    · contradiction
    · exact congrArg p.key (Option.some.inj live)
  have h := (transfer_rows t (retire old)).lookup_eq stable ok unique k
  change lookup p _ k = _ at h
  rw [h]
  cases lookup p t k <;> simp [retire]

/-- Physical packing can use the last entry to fill a vacancy. Deleting
a row requires that its old number does not occur elsewhere. -/
theorem packed_retire [DecidableEq B] [DecidableEq I]
    {b : B} {e : Entry I T} {before after : List (Entry I T)}
    (atSlot : t.row b = before ++ e :: after)
    (last : ¬ Stored (remove t b before after) e.id) :
    Transfers t (retire e.id) (remove t b before after) := by
  refine ⟨fun _ h => h, ?_⟩
  intro d x
  constructor
  · intro retained
    have ne : x.id ≠ e.id := fun eq => last ⟨d,x,retained,eq⟩
    exact ⟨x,subset_remove atSlot d x retained,by simp [retire,ne],rfl⟩
  · rintro ⟨y,hy,id,tag⟩
    unfold retire at id
    split at id
    · contradiction
    · next different =>
      have same : y = x := by
        cases y
        cases x
        exact congrArg₂ Entry.mk (Option.some.inj id) tag
      subst x
      by_cases this : d = b
      · subst d
        rw [atSlot, List.mem_append, List.mem_cons] at hy
        simp only [remove, Function.update_self, compact_mem]
        exact hy.imp_right fun h => h.resolve_left (fun eq => different (congrArg Entry.id eq))
      · simpa [remove,this] using hy

/-- A new owner need not be a new key. In particular value addresses
can change during collection. Unlisted numbers remain untouched. -/
def handoff [DecidableEq I] (before after i : I) := some (if i = before then after else i)

theorem handoff_stable [DecidableEq I] {before after : I} (same : p.key before = p.key after) :
    Stable p t (handoff before after) p.key := by
  intro i _ j live
  simp only [handoff, Option.some.injEq] at live
  subst j
  split
  · next eq => exact (congrArg p.key eq).trans same
  · rfl

theorem replaced [DecidableEq I] [DecidableEq K] (ok : Visible p t) (unique : Canonical p t)
    (before after : I) (same : p.key before = p.key after) (k : K) :
    lookup p (transfer t (handoff before after)) k =
      if lookup p t k = some before then some after else lookup p t k := by
  have stable := handoff_stable (t := t) (p := p) same
  have h := (transfer_rows t (handoff before after)).lookup_eq stable ok unique k
  change lookup p _ k = _ at h
  rw [h]
  cases lookup p t k with
  | none => simp
  | some i => by_cases hi : i = before <;> simp [handoff,hi]

/-- Retiring a superseded copy using the original key alone would erase
the replacement. Conditional retirement leaves the new number intact. -/
theorem survives_retirement [DecidableEq I] [DecidableEq K]
    (ok : Visible p t) (unique : Canonical p t)
    {before after : I} (same : p.key before = p.key after)
    (different : after ≠ before) {k : K} (owner : lookup p t k = some before) :
    lookup p (transfer (transfer t (handoff before after)) (retire before)) k = some after := by
  have stable := handoff_stable (t := t) (p := p) same
  have tr := transfer_rows t (handoff before after)
  have visible : Visible p _ := tr.visible stable ok
  have canonical : Canonical p _ := tr.canonical stable unique
  rw [retired visible canonical, replaced ok unique before after same,owner]
  simp [different]

namespace Controls

open BucketProbe.Controls

def both : Table Bool Nat Bool where
  row b := if b then [first] else [second]
  overflow b := b

def renumber (i : Nat) := if i = 9 then some 7 else none

/-- A later key can inherit an earlier number even across a collision. -/
theorem numbered_after_hole :
    lookup (moved layout (fun _ : Nat => 9)) (transfer both renumber) 9 = some 7 ∧
    lookup (moved layout (fun _ : Nat => 9)) (transfer both renumber) 7 = none := by decide +kernel

/-- Reusing the old store after renumbering changes both observations. -/
theorem wrong_store :
    lookup layout (transfer both renumber) 9 = none ∧
    lookup layout (transfer both renumber) 7 = some 7 := by decide +kernel

end Controls

end Mettapedia.Machines.BucketProbe.RowIndex
