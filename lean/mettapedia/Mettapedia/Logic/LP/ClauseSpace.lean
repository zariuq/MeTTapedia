module

public import Mettapedia.Languages.MeTTa.SpaceKindEngine
public import Mettapedia.Logic.LP.RuntimeDatabase
public import Mettapedia.Logic.LP.RuntimeScopedCommit

/-!
# Ordered Prolog occurrences over one append log

A row records the end at which the clause was asserted and the identity of
that assertion. Payload equality does not identify two occurrences.
The space keeps insertion order. Its read puts front insertions in reverse
order before the rear insertions. The LP database instead inserts directly
at the requested end and retains erased clauses with their lifetimes.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Logic.LP.ClauseSpace

open Mettapedia.Languages.MeTTa.SpaceKindEngine
open RuntimeDatabase

universe u v
variable {α : Type u}

inductive End where
  | front
  | rear
  deriving DecidableEq

abbrev Row (α : Type u) := End × ClauseRef × α

def insert (xs : List (Row α)) (x : Row α) : List (Row α) :=
  match x.1 with
  | .front => x :: xs
  | .rear => xs ++ [x]

def order (xs : List (Row α)) := xs.foldl insert []

theorem order_snoc (xs : List (Row α)) (x : Row α) :
    order (xs ++ [x]) = insert (order xs) x := by
  simp [order]

theorem order_perm (xs : List (Row α)) : (order xs : Multiset (Row α)) = xs := by
  induction xs using List.reverseRecOn with
  | nil => rfl
  | append_singleton xs x ih =>
    rw [order_snoc, ← Multiset.coe_add]
    rcases x with ⟨e, x⟩
    cases e <;> simp only [insert, ← Multiset.cons_coe, ← Multiset.coe_add, ih]
    rw [← Multiset.singleton_add, add_comm]
    rfl

def plan : Plan (Row α) where
  add _ x := [.append x]
  remove _ x := [.erase x]
  read := order
  read_perm := order_perm

/-- Deleting a set of occurrences commutes with the presentation order. -/
theorem order_filter (p : Row α → Bool) (xs : List (Row α)) :
    order (xs.filter p) = (order xs).filter p := by
  induction xs using List.reverseRecOn with
  | nil => rfl
  | append_singleton xs x ih =>
    rcases x with ⟨e, x⟩
    cases h : p (e, x) <;> cases e <;> simp [order_snoc, h, ih, insert]

def observe (xs : List (Row α)) := (plan.read xs).map Prod.snd

/-- A call may hold an old observation. The live space need only represent
the current entries of the database, until another edit occurs. -/
def Represents (xs : List (Row α)) (d : RuntimeDatabase.Database α) : Prop :=
  ∀ g, d.generation ≤ g → observe xs = d.visibleClausesAt g

variable {E : Engine.{u,v} (Row α)} [DecidableEq α]

theorem empty (log : E.LogLaws) : Represents (E.rows E.empty) (Database.ofProgram []) := by
  rw [log.rows_empty]
  intro _ _
  rfl

theorem call (s : E.State) (d : RuntimeDatabase.Database α) (h : Represents (E.rows s) d) :
    ((plan.over E).observe s).map Prod.snd = d.snapshot.clauses :=
  h _ le_rfl

omit [DecidableEq α] in
private theorem visible_append (xs ys : List (Entry α)) (g : Generation) :
    Database.visibleClausesIn (xs ++ ys) g =
      Database.visibleClausesIn xs g ++ Database.visibleClausesIn ys g := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    by_cases h : x.VisibleAt g <;> simp [Database.visibleClausesIn, h, ih]

theorem append_front (log : E.LogLaws) (s : E.State) (d : RuntimeDatabase.Database α)
    (h : Represents (E.rows s) d) (a : α) :
    Represents (E.rows (E.append s (.front, d.nextRef, a))) (d.asserta a).2 := by
  intro g later
  change d.generation + 1 ≤ g at later
  rw [log.rows_append]
  change (order (_ ++ [_])).map Prod.snd = _
  rw [order_snoc]
  simp [insert, Database.asserta, Database.visibleClausesAt, Database.visibleClausesIn,
    Database.insertedEntry, Entry.VisibleAt, later]
  exact h g (Nat.le_of_succ_le later)

theorem append_rear (log : E.LogLaws) (s : E.State) (d : RuntimeDatabase.Database α)
    (h : Represents (E.rows s) d) (a : α) :
    Represents (E.rows (E.append s (.rear, d.nextRef, a))) (d.assertz a).2 := by
  intro g later
  change d.generation + 1 ≤ g at later
  rw [log.rows_append]
  change (order (_ ++ [_])).map Prod.snd = _
  rw [order_snoc]
  simp [insert, Database.assertz, Database.visibleClausesAt, visible_append,
    Database.visibleClausesIn, Database.insertedEntry, Entry.VisibleAt, later]
  exact h g (Nat.le_of_succ_le later)

omit [DecidableEq α] in
private theorem untouched (xs : List (Entry α)) (r : ClauseRef)
    (fresh : r ∉ xs.map Entry.reference) (g : Generation) :
    (Database.visibleClausesIn xs g).filter (fun x => x.1 != r) =
      Database.visibleClausesIn xs g := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.map_cons, List.mem_cons, not_or] at fresh
    by_cases h : x.VisibleAt g <;>
      simp [Database.visibleClausesIn, h, ih fresh.2, Ne.symm fresh.1]

omit [DecidableEq α] in
private theorem erased (xs ys : List (Entry α)) (r : ClauseRef) (a : α)
    (now g : Generation)
    (one : (xs.map Entry.reference).Nodup)
    (edit : Database.eraseFirst r now xs = some (a, ys)) :
    Database.visibleClausesIn ys g =
      if g ≤ now then Database.visibleClausesIn xs g
      else (Database.visibleClausesIn xs g).filter (fun x => x.1 != r) := by
  induction xs generalizing ys with
  | nil => simp [Database.eraseFirst] at edit
  | cons x xs ih =>
    simp only [List.map_cons, List.nodup_cons] at one
    rw [Database.eraseFirst] at edit
    by_cases here : x.reference = r ∧ x.VisibleAt now
    · simp [here] at edit
      obtain ⟨rfl, rfl⟩ := edit
      obtain ⟨rfl, live⟩ := here
      by_cases past : g ≤ now
      · have eq : (x.eraseAt (now + 1)).VisibleAt g ↔ x.VisibleAt g := by
          rw [Entry.visibleAt_eraseAt_iff]
          refine ⟨fun h => ⟨h.1, fun d hd => lt_of_le_of_lt past (live.2 d hd)⟩,
            fun h => ⟨h.1, Nat.lt_succ_of_le past⟩⟩
        simp only [Database.visibleClausesIn, eq, ite_eq_left past]
        rfl
      · have dead : ¬ (x.eraseAt (now + 1)).VisibleAt g := by
          rw [Entry.visibleAt_eraseAt_iff]
          exact fun h => past (Nat.le_of_lt_succ h.2)
        by_cases present : x.VisibleAt g <;>
          simp [Database.visibleClausesIn, dead, present, past, untouched xs _ one.1 g]
    · rw [ite_eq_right here] at edit
      cases h : Database.eraseFirst r now xs with
      | none => simp [h] at edit
      | some v =>
        obtain ⟨b, zs⟩ := v
        simp [h] at edit
        obtain ⟨rfl, rfl⟩ := edit
        have different : x.reference ≠ r := by
          intro same
          have no : Database.eraseFirst r now xs = none := by
            have fresh := same ▸ one.1
            clear h ih one
            induction xs with
            | nil => rfl
            | cons y ys tail =>
              simp only [List.map_cons, List.mem_cons, not_or] at fresh
              simp [Database.eraseFirst, Ne.symm fresh.1, tail fresh.2]
          rw [no] at h
          contradiction
        by_cases past : g ≤ now <;> by_cases live : x.VisibleAt g <;>
          simp [Database.visibleClausesIn, past, live, ih zs one.2 h, different]

private theorem erase_filter (x : Row α) (xs : List (Row α))
    (unique : (xs.map (fun y => y.2.1)).Nodup) (inLog : x ∈ xs) :
    xs.erase x = xs.filter (fun y => y.2.1 != x.2.1) := by
  induction xs with
  | nil => contradiction
  | cons y ys ih =>
    simp only [List.map_cons, List.nodup_cons] at unique
    by_cases equal : y = x
    · subst y
      simp only [List.erase_cons_head, List.filter_cons, bne_self_eq_false, Bool.false_eq_true,
        ↓reduceIte]
      symm
      apply List.filter_eq_self.mpr
      intro z hz
      exact bne_iff_ne.mpr fun hz' => unique.1 (List.mem_map.mpr ⟨z, hz, hz'⟩)
    · have mem := (List.mem_cons.mp inLog).resolve_left (Ne.symm equal)
      have different : y.2.1 ≠ x.2.1 :=
        fun e => unique.1 (List.mem_map.mpr ⟨x, mem, e.symm⟩)
      rw [List.erase_cons_tail (by simp [equal])]
      simp [different, ih unique.2 mem]

/-- Every old observation survives the erasure. The live log need only
drop the one physical occurrence, regardless of its insertion end. -/
theorem remove (log : E.LogLaws) (s : E.State) (x : Row α)
    (d d' : RuntimeDatabase.Database α)
    (one : (d.entries.map Entry.reference).Nodup)
    (unique : ((E.rows s).map (fun y => y.2.1)).Nodup) (present : x ∈ E.rows s)
    (h : Represents (E.rows s) d) (edit : d.eraseRef x.2.1 = some (x.2.2, d')) :
    Represents (E.rows (E.erase s x)) d' ∧
      ∀ g ≤ d.generation, d'.visibleClausesAt g = d.visibleClausesAt g := by
  unfold Database.eraseRef at edit
  cases he : Database.eraseFirst x.2.1 d.generation d.entries with
  | none => simp [he] at edit
  | some val =>
    obtain ⟨a, ys⟩ := val
    simp [he] at edit
    obtain ⟨rfl, rfl⟩ := edit
    constructor
    · intro g later
      change d.generation + 1 ≤ g at later
      rw [log.rows_erase, erase_filter x _ unique present]
      have eq := congrArg (List.filter (fun c : ClauseRef × α => c.1 != x.2.1))
        (h g (Nat.le_of_succ_le later))
      change _ = Database.visibleClausesIn ys g
      rw [erased d.entries ys _ _ _ _ one he, ite_eq_right (Nat.not_le_of_lt later)]
      simpa only [observe, plan, order_filter, List.filter_map, Function.comp_def,
        Database.visibleClausesAt] using eq
    · intro g past
      exact (erased d.entries ys _ _ _ _ one he).trans (ite_eq_left past)

/-- A trace of successful updates by occurrence. The only side conditions
on an erasure concern the identity of the selected occurrence. -/
inductive Edits (engine : Engine.{u,v} (Row α)) :
    engine.State → RuntimeDatabase.Database α →
    engine.State → RuntimeDatabase.Database α → Prop
  | stop s d : Edits engine s d s d
  | front {s} {d : RuntimeDatabase.Database α} {t e} (a : α)
      (rest : Edits engine (engine.append s (.front, d.nextRef, a)) (d.asserta a).2 t e) :
      Edits engine s d t e
  | rear {s} {d : RuntimeDatabase.Database α} {t e} (a : α)
      (rest : Edits engine (engine.append s (.rear, d.nextRef, a)) (d.assertz a).2 t e) :
      Edits engine s d t e
  | drop {s} {d d' : RuntimeDatabase.Database α} {t e} (x : Row α)
      (one : (d.entries.map Entry.reference).Nodup)
      (unique : ((engine.rows s).map (fun y => y.2.1)).Nodup)
      (present : x ∈ engine.rows s) (edit : d.eraseRef x.2.1 = some (x.2.2, d'))
      (rest : Edits engine (engine.erase s x) d' t e) : Edits engine s d t e

/-- Live reads track the complete trace. A pinned read, however old,
keeps both the order and identity of the occurrences it saw. -/
theorem live_and_pinned (log : E.LogLaws) {s t : E.State} {d e : RuntimeDatabase.Database α}
    (initial : Represents (E.rows s) d) (trace : Edits E s d t e) :
    Represents (E.rows t) e ∧
      ∀ g ≤ d.generation, e.visibleClausesAt g = d.visibleClausesAt g := by
  induction trace with
  | stop => exact ⟨initial, fun _ _ => rfl⟩
  | @front s d t e a _ ih =>
    obtain ⟨live, old⟩ := ih (append_front log s d initial a)
    refine ⟨live, fun g hg => ?_⟩
    rw [old g (Nat.le_succ_of_le hg)]
    simp [Database.asserta, Database.visibleClausesAt, Database.visibleClausesIn,
      Database.insertedEntry, Entry.VisibleAt, Nat.not_le_of_lt (Nat.lt_succ_of_le hg)]
  | @rear s d t e a _ ih =>
    obtain ⟨live, old⟩ := ih (append_rear log s d initial a)
    refine ⟨live, fun g hg => ?_⟩
    rw [old g (Nat.le_succ_of_le hg)]
    simp [Database.assertz, Database.visibleClausesAt, visible_append, Database.visibleClausesIn,
      Database.insertedEntry, Entry.VisibleAt, Nat.not_le_of_lt (Nat.lt_succ_of_le hg)]
  | @drop s d d' t e x one unique present edit _ ih =>
    obtain ⟨next, prev⟩ := remove log s x d d' one unique present initial edit
    obtain ⟨live, old⟩ := ih next
    refine ⟨live, fun g hg => ?_⟩
    rw [old g (by rw [Database.eraseRef_generation edit]; exact Nat.le_succ_of_le hg), prev g hg]

open RuntimeQuery

/-- Entry through the space and entry through the persistent LP log at
the original generation create the same activation, even after edits.
The caller delimiter, fresh scope and retry snapshot are included. -/
theorem call_after_edits (log : E.LogLaws) {s t : E.State} {d e : RuntimeDatabase.Database α}
    (initial : Represents (E.rows s) d) (trace : Edits E s d t e)
    {σ : LPSignature} {I : Type*} (q : StateCore σ I α)
    (goal : RuntimeMaterialize.RuntimeAtom σ.scoped) (rest : List I) :
    callStep q goal ((observe (E.rows s)).map Prod.snd) rest =
      callStep q goal ((e.visibleClausesAt d.generation).map Prod.snd) rest := by
  rw [(live_and_pinned log initial trace).2 d.generation le_rfl, initial _ le_rfl]

section Controls

private def duplicates : List (Row Nat) :=
  [(.rear, 0, 7), (.rear, 1, 7), (.front, 2, 9), (.front, 3, 8)]

example : observe duplicates = [(3,8), (2,9), (0,7), (1,7)] := by decide
example : observe (duplicates.erase (.rear, 0, 7)) ≠
    observe (duplicates.erase (.rear, 1, 7)) := by decide
example : (observe (duplicates.erase (.rear, 0, 7))).map Prod.snd =
    (observe (duplicates.erase (.rear, 1, 7))).map Prod.snd := by decide

end Controls

end Mettapedia.Logic.LP.ClauseSpace
