module

public import Mettapedia.Machines.SpaceFileOverlay
public import Mettapedia.Machines.Cursor.OrderedAlternatives
public import Mettapedia.Machines.Step.Firing

/-!
# Single-copy consumption over a read-only file

An occurrence pairs the payload with a publication number. The file layer
removes all exact copies of a key. On uniquely numbered occurrences this
same operation consumes just the selected copy. Numbers are independent of
physical offsets, including after compaction.

A reader can use any order-preserving posting that covers every possible
match. Proposals are checked again against the current layer. A spent
ticket does not regain authority when an equal value is added later.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Machines.Cursor.FileOccurrences

open Mettapedia.Data.List.OrderedOccurrenceCursor
open SpaceFileOverlay

variable {α β : Type} [DecidableEq α]

structure View (α : Type) where
  layer : Overlay (Occurrence α)
  next : Nat

def live (s : View α) : OrderedSpace α := facts s.layer

structure Valid (s : View α) : Prop where
  distinct : ((live s).map Occurrence.identity).Nodup
  bound : ∀ a ∈ live s, a.identity < s.next

def attach (file : List α) (start : Nat) : View α :=
  ⟨⟨(file.zipIdx start).map fun e => ⟨e.2,e.1⟩, [], []⟩,start + file.length⟩

theorem attach_values (file : List α) (start : Nat) :
    (live (attach file start)).map Occurrence.value = file := by
  simp [attach,live,facts,Function.comp_def]

theorem attach_valid (file : List α) (start : Nat) : Valid (attach file start) := by
  constructor
  · have h := zipIdx_increasing file start
    have nd : ((file.zipIdx start).map Prod.snd).Nodup := by
      rw [List.nodup_iff_pairwise_ne,List.pairwise_map]
      exact h.imp fun lt => Nat.ne_of_lt lt
    simpa [live,attach,facts,Function.comp_def] using nd
  · simp only [live,attach,facts]
    simp
    intro x n i hi heq
    subst x
    exact List.snd_lt_add_of_mem_zipIdx hi

def publish (s : View α) (v : α) : View α :=
  ⟨add s.layer ⟨s.next,v⟩,s.next+1⟩

theorem live_publish (s : View α) (v : α) :
    live (publish s v) = live s ++ [⟨s.next,v⟩] := by
  simp only [live,publish,add,facts,List.append_assoc]
  rfl

theorem Valid.publish {s : View α} (ok : Valid s) (v : α) :
    Valid (publish s v) := by
  constructor
  · rw [live_publish,List.map_append]
    simp [List.nodup_append,ok.distinct]
    exact fun x hx => Nat.ne_of_lt (ok.bound x hx)
  · intro x hx
    rw [live_publish,List.mem_append,List.mem_singleton] at hx
    rcases hx with old | rfl
    · exact Nat.lt_succ_of_lt (ok.bound x old)
    · exact Nat.lt_succ_self _

def pack (s : View α) : View α := ⟨compact s.layer,s.next⟩

theorem live_pack (s : View α) : live (pack s) = live s :=
  compact_same_bag s.layer

theorem Valid.pack {s : View α} (ok : Valid s) : Valid (pack s) := by
  constructor
  · rw [live_pack]; exact ok.distinct
  · rw [live_pack]; exact ok.bound

def drop (s : View α) (ticket : Occurrence α) : View α :=
  ⟨remove s.layer ticket,s.next⟩

theorem live_drop (s : View α) (t : Occurrence α) :
    live (drop s t) = (live s).filter fun a => decide (a ≠ t) := by
  simp [live,drop,remove,facts,List.filter_append,List.filter_filter]

theorem Valid.drop_one {s : View α} (ok : Valid s) (t : Occurrence α) : Valid (drop s t) := by
  have sub : (live (drop s t)).Sublist (live s) := by
    rw [live_drop]
    exact List.filter_sublist ..
  exact ⟨(sub.map _).nodup ok.distinct, fun x h => ok.bound x (sub.subset h)⟩

/-- An abstract erase by a selected occurrence agrees with hiding that
occurrence in the file or removing it from the live tail. -/
theorem one {s : View α} (ok : Valid s) (t : Occurrence α) :
    live (drop s t) = (live s).erase t := by
  rw [live_drop]
  have nd := List.Nodup.of_map Occurrence.identity ok.distinct
  generalize live s = xs at *
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    obtain ⟨fresh,tail⟩ := List.nodup_cons.mp nd
    by_cases h : a = t
    · subst a
      have all : xs.filter (fun b => decide (b ≠ t)) = xs :=
        List.filter_eq_self.mpr fun y hy => decide_eq_true fun e => fresh (e ▸ hy)
      rw [List.filter_cons,all]
      simp
    · rw [List.filter_cons,ih tail]
      simp [h]

/-- The selected occurrence is checked at the instant of the attempt.
Failure leaves the whole operation without a result. -/
def take (s : View α) (t : Occurrence α) : Option (View α) :=
  if t ∈ live s then some (drop s t) else none

def consume : View α → OrderedSpace α → Option (View α)
  | s, [] => some s
  | s, t :: ts => (take s t).bind fun u => consume u ts

theorem mem_drop (s : View α) (t x : Occurrence α) :
    x ∈ live (drop s t) ↔ x ∈ live s ∧ x ≠ t := by
  rw [live_drop,List.mem_filter,decide_eq_true_iff]

theorem consumed {s u : View α} {ts : OrderedSpace α}
    (h : consume s ts = some u) :
    u.next = s.next ∧ ∀ x, x ∈ live u ↔ x ∈ live s ∧ x ∉ ts := by
  induction ts generalizing s with
  | nil => cases h; simp
  | cons t ts ih =>
    rw [consume,take] at h
    split at h
    · obtain ⟨clock,mem⟩ := ih h
      refine ⟨clock, fun x => ?_⟩
      rw [mem,mem_drop]
      simp [and_assoc]
    · cases h

theorem valid_after {s u : View α} (ok : Valid s) {ts : OrderedSpace α}
    (h : consume s ts = some u) : Valid u := by
  induction ts generalizing s with
  | nil => cases h; exact ok
  | cons t ts ih =>
    rw [consume,take] at h
    split at h
    · exact ih (ok.drop_one t) h
    · cases h

/-- Acceptance has no dependence on the order in which the requests
arrive. A repeated ticket is inadmissible even if the value has copies. -/
theorem consumable (s : View α) (ts : OrderedSpace α) :
    (∃ u, consume s ts = some u) ↔ ts.Nodup ∧ ts ⊆ live s := by
  induction ts generalizing s with
  | nil => simp [consume]
  | cons t ts ih =>
    by_cases h : t ∈ live s
    · have choose : consume s (t :: ts) = consume (drop s t) ts := by
        simp [consume,take,h]
      simp only [choose,ih,List.nodup_cons,List.cons_subset,h,true_and]
      constructor
      · rintro ⟨d,mem⟩
        exact ⟨⟨fun ht => ((mem_drop s t t).mp (mem ht)).2 rfl,d⟩,
               fun x hx => ((mem_drop s t x).mp (mem hx)).1⟩
      · rintro ⟨⟨fresh,d⟩,mem⟩
        exact ⟨d, fun x hx => (mem_drop s t x).mpr
          ⟨mem hx, fun eq => fresh (eq ▸ hx)⟩⟩
    · simp [consume,take,h,List.cons_subset]

theorem consumed_live {s u : View α} {ts : OrderedSpace α}
    (h : consume s ts = some u) :
    live u = (live s).filter fun a => decide (a ∉ ts) := by
  induction ts generalizing s with
  | nil => cases h; simp
  | cons t ts ih =>
    rw [consume,take] at h
    split at h
    · have h' : consume (drop s t) ts = some u := h
      rw [ih h',live_drop,List.filter_filter]
      apply List.filter_congr
      intro a _
      simp [Bool.and_comm]
    · cases h

theorem permuted {s u : View α} {ts us : OrderedSpace α}
    (p : ts.Perm us) (h : consume s ts = some u) :
    ∃ v, consume s us = some v ∧ live v = live u := by
  obtain ⟨disjoint,present⟩ := (consumable s ts).mp ⟨u,h⟩
  obtain ⟨v,hv⟩ := (consumable s us).mpr
    ⟨p.nodup_iff.mp disjoint, fun _ hx => present (p.mem_iff.mpr hx)⟩
  refine ⟨v,hv,?_⟩
  rw [consumed_live h, consumed_live hv]
  apply List.filter_congr
  intro a _
  simp only [p.mem_iff]

/-- A new occurrence cannot rescue a stale guide, even after repacking. -/
theorem stale {s : View α} (ok : Valid s) (t : Occurrence α) (old : t ∈ live s) :
    take (pack (publish (drop s t) t.value)) t = none := by
  have ne : t ≠ ⟨s.next,t.value⟩ := fun eq =>
    (Nat.ne_of_lt (ok.bound t old)) (congrArg Occurrence.identity eq)
  simp [take,live_pack,live_publish,mem_drop]
  exact ne

/-- The order-independent resource observation. -/
def bag (s : View α) : Multiset α := (live s).map Occurrence.value

theorem drop_bag {s : View α} (ok : Valid s) {t : Occurrence α} (h : t ∈ live s) :
    bag s = t.value ::ₘ bag (drop s t) := by
  unfold bag
  rw [one ok]
  exact Multiset.coe_eq_coe.mpr ((List.perm_cons_erase h).map Occurrence.value)

theorem conservation {s u : View α} (ok : Valid s) {ts : OrderedSpace α}
    (h : consume s ts = some u) :
    bag s = (ts.map Occurrence.value : Multiset α) + bag u := by
  induction ts generalizing s with
  | nil => cases h; simp
  | cons t ts ih =>
    rw [consume,take] at h
    split at h
    · rename_i mem
      have success : consume (drop s t) ts = some u := h
      rw [drop_bag ok mem,ih (ok.drop_one t) success]
      exact (Multiset.cons_add _ _ _).symm
    · cases h

/-- Issue one ticket per value in request order. The first occurrence
of a value in the live layer is considered only after all surviving
copies of that value in the file. -/
def request : View α → List α → Option (View α)
  | s, [] => some s
  | s, a :: as =>
    ((live s).find? fun x => decide (x.value = a)).bind fun t => request (drop s t) as

theorem tickets {s u : View α} {xs : List α} (h : request s xs = some u) :
    ∃ ts : OrderedSpace α, ts.map Occurrence.value = xs ∧ consume s ts = some u := by
  induction xs generalizing s with
  | nil => cases h; exact ⟨[],rfl,rfl⟩
  | cons x xs ih =>
    rw [request,Option.bind_eq_some_iff] at h
    obtain ⟨t,found,rest⟩ := h
    obtain ⟨ts,values,spent⟩ := ih rest
    have mem := List.mem_of_find?_eq_some found
    have val : t.value = x := by simpa using List.find?_some found
    exact ⟨t :: ts,by simp [values,val],by simp [consume,take,mem,spent]⟩

theorem request_paid {s u : View α} (ok : Valid s) {xs : List α}
    (h : request s xs = some u) : Valid u ∧ bag s = (xs : Multiset α) + bag u := by
  obtain ⟨ts,rfl,spent⟩ := tickets h
  exact ⟨valid_after ok spent,conservation ok spent⟩

theorem request_iff {s : View α} (ok : Valid s) (xs : List α) :
    (∃ u, request s xs = some u) ↔ (xs : Multiset α) ≤ bag s := by
  constructor
  · rintro ⟨u,h⟩
    rw [(request_paid ok h).2]
    exact Multiset.le_add_right _ _
  · induction xs generalizing s with
    | nil => exact fun _ => ⟨s,rfl⟩
    | cons x xs ih =>
      intro le
      have has : x ∈ bag s := Multiset.mem_of_le le (by simp)
      obtain ⟨t,mem,val⟩ := List.mem_map.mp has
      cases found : (live s).find? (fun o => decide (o.value = x)) with
      | none =>
        have skip := List.find?_eq_none.mp found t mem
        simp [val] at skip
      | some r =>
        have rv : r.value = x := by simpa using List.find?_some found
        rw [drop_bag ok (List.mem_of_find?_eq_some found),rv] at le
        obtain ⟨u,res⟩ := ih (ok.drop_one r) ((Multiset.cons_le_cons_iff _).mp le)
        exact ⟨u,by rw [request,found]; exact res⟩

theorem publish_many {s : View α} (ok : Valid s) (outputs : List α) :
    Valid (outputs.foldl publish s) ∧
    bag (outputs.foldl publish s) = bag s + (outputs : Multiset α) := by
  induction outputs generalizing s with
  | nil => simp [ok]
  | cons a as ih =>
    have step : bag (publish s a) = bag s + {a} := by
      rw [bag,live_publish,List.map_append]
      rfl
    rw [List.foldl_cons]
    obtain ⟨valid,h⟩ := ih (ok.publish a)
    refine ⟨valid,?_⟩
    rw [h, step]
    simp [add_assoc]

open Mettapedia.Machines.Step

def firing (takes reads outputs : List α) (avoid : α → Bool) : Firing α :=
  { takes := takes, reads := reads, outputs := outputs, absent := fun x => avoid x }

/-- Check absence on entry. Only the survivors can witness reads,
which may use the same surviving occurrence any number of times. -/
def transact (s : View α) (takes reads outputs : List α) (avoid : α → Bool) :
    Option (View α) :=
  if (live s).any (fun o => avoid o.value) then none else
    (request s takes).bind fun u =>
      if reads.all (fun a => (live u).any (fun o => decide (o.value = a))) then
        some (outputs.foldl publish u)
      else none

private theorem reads_live (u : View α) (reads : List α) :
    (reads.all (fun a => (live u).any (fun o => decide (o.value = a)))) = true ↔
      ∀ a ∈ (reads : Multiset α), a ∈ bag u := by
  simp [List.all_eq_true, List.any_eq_true,bag]

private theorem clear (u : View α) (avoid : α → Bool) :
    (live u).any (fun o => avoid o.value) ≠ true ↔ ∀ a ∈ bag u, ¬avoid a := by
  simp [List.any_eq_true, bag]

theorem transact_sound {s v : View α} (ok : Valid s) {ts rs os : List α}
    {avoid : α → Bool} (success : transact s ts rs os avoid = some v) :
    Valid v ∧ (firing ts rs os avoid).Enabled (bag s) ∧
        bag v = (firing ts rs os avoid).fire (bag s) := by
  unfold transact at success
  split at success
  · cases success
  · rename_i h
    obtain ⟨u,spent,done⟩ := Option.bind_eq_some_iff.mp success
    obtain ⟨valid,eq⟩ := request_paid ok spent
    split at done
    · rename_i read
      cases done
      obtain ⟨final,add⟩ := publish_many valid os
      have sub : bag s - (ts : Multiset α) = bag u := by rw [eq,add_tsub_cancel_left]
      exact ⟨final,⟨(request_iff ok ts).mp ⟨u,spent⟩,
        by change ∀ a ∈ (rs : Multiset α), a ∈ bag s - (ts : Multiset α)
           rw [sub]
           exact (reads_live u rs).mp read, (clear s avoid).mp h⟩,
        by rw [Firing.fire]; simp only [firing,sub,add]⟩
    · cases done

theorem transact_iff {s : View α} (ok : Valid s) (ts rs os : List α) (avoid : α → Bool) :
    (∃ v, transact s ts rs os avoid = some v) ↔
      (firing ts rs os avoid).Enabled (bag s) := by
  constructor
  · rintro ⟨_,h⟩
    exact (transact_sound ok h).2.1
  · rintro ⟨enough,read,absent⟩
    obtain ⟨u,spent⟩ := (request_iff ok ts).mpr enough
    have h : bag s - (ts : Multiset α) = bag u := by
      rw [(request_paid ok spent).2,add_tsub_cancel_left]
    change ∀ a ∈ (rs : Multiset α), a ∈ bag s - (ts : Multiset α) at read
    rw [h] at read
    have clearAtEntry := (clear s avoid).mpr absent
    have canRead := (reads_live u rs).mpr read
    refine ⟨os.foldl publish u,?_⟩
    unfold transact
    rw [ite_eq_right clearAtEntry,spent]
    simp only [Option.bind_some,canRead,ite_true]

/-- Selection through an ordered posting is exact at the current revision.
A selector need only include every occurrence that can produce an answer. -/
theorem posted {s : View α} (ok : Valid s) {posting : OrderedSpace α}
    (ordered : posting.Sublist (live s)) (ask : Occurrence α → List β)
    (covers : ∀ t ∈ live s, ask t ≠ [] → t.identity ∈ posting.map Occurrence.identity) :
    posting.flatMap ask = (live s).flatMap ask :=
  OrderedAlternatives.posting_exact _ ok.distinct ordered ask covers

/-- The immutable index knows only the file. Filtering a posting for
old tombstones before asking the question still gives exactly the ordered
lookup, including contributions published after the file was attached. -/
theorem layered {s : View α} (file_ids : (s.layer.file.map Occurrence.identity).Nodup)
    {posting : OrderedSpace α} (ordered : posting.Sublist s.layer.file)
    (ask : Occurrence α → List β)
    (covers : ∀ t ∈ s.layer.file, t ∉ s.layer.tombstones → ask t ≠ [] →
      t.identity ∈ posting.map Occurrence.identity) :
    (posting.filter (fun t => decide (t ∉ s.layer.tombstones))).flatMap ask ++
      s.layer.added.flatMap ask = (live s).flatMap ask := by
  let visit := fun t => if t ∈ s.layer.tombstones then [] else ask t
  have asVisit : ∀ rows : OrderedSpace α,
      (rows.filter (fun t => decide (t ∉ s.layer.tombstones))).flatMap ask =
        rows.flatMap visit := by
    intro rows
    induction rows with
    | nil => rfl
    | cons t ts ih =>
      rw [List.filter_cons]
      by_cases h : t ∈ s.layer.tombstones <;> simp only [visit,List.flatMap_cons,h,
        decide_true,decide_false,ite_true,ite_false,List.nil_append,not_true_eq_false,
        Bool.false_eq_true,not_false_eq_true,ih]
  have hits : ∀ t ∈ s.layer.file, visit t ≠ [] →
      t.identity ∈ posting.map Occurrence.identity := by
    intro t ht hn
    by_cases h : t ∈ s.layer.tombstones
    · exact (hn (by simp [visit,h])).elim
    · exact covers t ht h (by simpa [visit,h] using hn)
  rw [live,facts,List.flatMap_append,asVisit,asVisit,
      OrderedAlternatives.posting_exact _ file_ids ordered visit hits]

section Controls

private def file : View Nat := attach [3,4,3] 40
private def observe (s : View Nat) := (live s).map fun t => (t.identity,t.value)

example : (request file [3]).map observe = some [(41,4),(42,3)] := by decide
example : (transact file [3] [3,3] [9] (· == 6)).map observe =
    some [(41,4),(42,3),(43,9)] := by decide
example : (transact file [3,3] [3] [3] (· == 6)).isNone := by decide
example : (transact file [3,3] [] [] (· == 3)).isNone := by decide
example : (consume file [⟨40,3⟩,⟨40,3⟩]).isNone := by decide
example : (take (publish (drop file ⟨40,3⟩) 3) ⟨40,3⟩).isNone := by decide
example : (facts (remove (Overlay.mk [3,4,3] [] []) 3)) = [4] := by decide

end Controls

end Mettapedia.Machines.Cursor.FileOccurrences
