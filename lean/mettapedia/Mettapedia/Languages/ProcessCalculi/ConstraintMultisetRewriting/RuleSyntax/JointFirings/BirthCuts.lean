module

public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.JointFirings.ContextualReplay

/-!
# Replay across an arbitrary succession of simultaneous firings

Inputs have lasting identities, but an output still on the drawing board
is not a reservation. The birth order lets a later publication rename its
outputs without changing the observation available to each role.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.JointFirings.Ports

open Mettapedia.OSLF.Binding (Signature)
open Mettapedia.OSLF.Binding.ContextualFamily

structure Cut (S : Signature) where
  store : Store S ℕ
  next : ℕ
  below : ∀ o ∈ store.live, o < next

variable {S : Signature} {u : Ports S}

namespace Cut

/-- Deletion is unconstrained. Allocation need not be consecutive. -/
inductive Step (a : Cut S) : Cut S → Prop
  | fire {b : Cut S} {v : Ports S} (p : Plan v ℕ) {take make : ℕ → Bool}
      {effect : Plan.Effect v ℕ} (source : p.Source a.store take make effect)
      (fresh : ∀ o ∈ p.selection.made, a.next ≤ o)
      (clock : a.next ≤ b.next) (result : b.store = effect.apply a.store) : Step a b

abbrev Later (a b : Cut S) := Relation.ReflTransGen Step a b

variable {a b c : Cut S}

theorem ancestry (h : Later a b) :
    a.next ≤ b.next ∧ ∀ o ∈ b.store.live, o < a.next →
      o ∈ a.store.live ∧ b.store.label o = a.store.label o := by
  induction h with
  | refl => exact ⟨le_rfl, fun _ live _ => ⟨live,rfl⟩⟩
  | @tail x y _ step ih =>
    cases step with
    | @fire _ p _ _ effect source fresh clock result =>
      refine ⟨ih.1.trans clock, ?_⟩
      intro o live before
      rw [result] at live ⊢
      rcases (source.labels o _).mp ⟨live,rfl⟩ with ⟨seen,_,eq⟩ | born
      · obtain ⟨old, same⟩ := ih.2 o seen before
        exact ⟨old,eq.symm.trans same⟩
      · have member : o ∈ effect.rows.map Prod.fst := List.mem_map.mpr ⟨_,born,rfl⟩
        rw [source.ids] at member
        exact (before.not_ge ((ih.1.trans (fresh o member)))).elim

/-- Even an indistinguishable replacement at a later cut is not this row. -/
theorem no_return (ab : Later a b) (bc : Later b c)
    {o : ℕ} (initial : o ∈ a.store.live) (gone : o ∉ b.store.live) :
    o ∉ c.store.live := fun here =>
  gone ((ancestry bc).2 o here ((a.below o initial).trans_le (ancestry ab).1)).1

/-- A forbidden configuration can use any number of rows. If it did
not occur before, at least one of its rows is new. Others can be old.
The test sees the entire tuple and the labels, not just its support. -/
theorem delta_iff (h : Later a b) (bad : List (Data S) → Prop)
    (absent : ∀ xs : List ℕ, (∀ o ∈ xs, o ∈ a.store.live) → ¬ bad (xs.map a.store.label)) :
    (∀ xs : List ℕ, (∀ o ∈ xs, o ∈ b.store.live) → ¬ bad (xs.map b.store.label)) ↔
    (∀ xs : List ℕ, (∀ o ∈ xs, o ∈ b.store.live) → (∃ o ∈ xs, a.next ≤ o) →
      ¬ bad (xs.map b.store.label)) := by
  refine ⟨fun all xs live _ => all xs live, ?_⟩
  intro test xs live
  by_cases hit : ∃ o ∈ xs, a.next ≤ o
  · exact test xs live hit
  have keep := fun o mem => (ancestry h).2 o (live o mem)
    (lt_of_not_ge (fun ge => hit ⟨o,mem,ge⟩))
  rw [List.map_congr_left (g := a.store.label) (fun o mem => (keep o mem).2)]
  exact absent xs (fun o mem => (keep o mem).1)

end Cut

namespace Plan

variable (p : Ports.Plan u ℕ) (f : u.Family (Closed S))

/-- Rename the private identities of future makes only. -/
def allocate (base : ℕ) : Ports.Plan u ℕ :=
  {p with picks := fun i =>
    {p.picks i with make := (p.picks i).make.map fun x => (base + x.1, x.2)}}

theorem allocated_ids (base : ℕ) :
    (p.allocate base).selection.made = p.selection.made.map (base + ·) := by
  simp [allocate, selection, List.map_flatMap, Function.comp_def]

/-- Observable output groups retain role order, multiplicities and labels. -/
def visible := (p.output f).map fun group => (group.1, group.2.map Prod.snd)

theorem allocate_visible (base : ℕ) :
    (p.allocate base).visible f = p.visible f := by
  simp [visible, output, allocate, Pick.outputs, Function.comp_def]

def intact (a b : Cut S) (take : ℕ → Bool) : Prop :=
  (∀ o ∈ p.selection.taken, o ∈ b.store.live ∧ take o) ∧
  (∀ o ∈ p.selection.read, o ∈ b.store.live) ∧
  ∀ i, ∀ x ∈ (p.picks i).absent, ∀ o ∈ b.store.live, a.next ≤ o →
    instantiateObservation (f i) x ≠ b.store.label o

variable {a b : Cut S} {tx mk : ℕ → Bool}

/-- A test on live input identities, rights and new rows alone. No old
successor is copied; makes get fresh names at the actual cut. -/
theorem intact_iff (prior : p.presentAt f a.store tx mk)
    (edits : a.Later b) (take : ℕ → Bool) :
    p.intact f a b take ↔
      (p.allocate b.next).presentAt f b.store take (fun o => decide (b.next ≤ o)) := by
  constructor
  · rintro ⟨taken,read,absent⟩
    obtain ⟨room,compatible,initial⟩ := prior
    have unchanged : ∀ o ∈ b.store.live, o ∈ a.store.live →
        b.store.label o = a.store.label o :=
      fun o live orig => ((Cut.ancestry edits).2 o live (a.below o orig)).2
    refine ⟨⟨room.1, ?_, taken, fun o h => ⟨read o h, (room.2.2.2.1 o h).2⟩, ?_⟩,
      compatible, fun i => ⟨⟨?_,?_⟩,?_⟩⟩
    · rw [allocated_ids]
      exact room.2.1.map (fun _ _ h => Nat.add_left_cancel h)
    · rw [allocated_ids]
      intro o mem
      obtain ⟨i,_,rfl⟩ := List.mem_map.mp mem
      have lower := Nat.le_add_right b.next i
      exact ⟨fun h => lower.not_gt (b.below _ h), decide_eq_true lower⟩
    · rintro ⟨o,x⟩ mem
      have m := (p.taken_iff o).mpr ⟨i,x,mem⟩
      exact ((initial i).1.1 _ mem).trans (unchanged o (taken o m).1 (room.2.2.1 o m).1).symm
    · rintro ⟨o,x⟩ mem
      have m := (p.read_iff o).mpr ⟨i,x,mem⟩
      exact ((initial i).1.2 _ mem).trans (unchanged o (read o m) (room.2.2.2.1 o m).1).symm

    · intro x mem o here
      by_cases newRow : a.next ≤ o
      · exact absent i x mem o here newRow
      · obtain ⟨old,eq⟩ := (Cut.ancestry edits).2 o here (lt_of_not_ge newRow)
        rw [eq]
        exact (initial i).2 x mem o old
  · rintro ⟨room,_,parts⟩
    exact ⟨room.2.2.1,fun o m => (room.2.2.2.1 o m).1,
      fun i x mem o here _ => (parts i).2 x mem o here⟩

/-- Rebuild the effect on survivors in the *target*. -/
def publishAt (b : Cut S) : Plan.Effect u ℕ :=
  ⟨(b.store.live \ p.selection.taken.toFinset) ∪
    (p.allocate b.next).selection.made.toFinset, (p.allocate b.next).output f⟩

theorem intact_source (prior : p.presentAt f a.store tx mk)
    (edits : a.Later b) {take : ℕ → Bool} (ok : p.intact f a b take) :
    (p.allocate b.next).Source b.store take (fun o => decide (b.next ≤ o)) (p.publishAt f b) := by
  obtain ⟨room,compat,parts⟩ := (p.intact_iff f prior edits take).mp ok
  exact ⟨room, rfl, f, compat, parts, rfl⟩

/-- A natural choice of the next clock makes this firing available
as a step for subsequent replays. No density of output names required. -/
theorem intact_step (prior : p.presentAt f a.store tx mk)
    (edits : a.Later b) {take : ℕ → Bool} (ok : p.intact f a b take) :
    ∃ c : Cut S, b.Step c ∧ c.store = (p.publishAt f b).apply b.store := by
  let out := p.publishAt f b
  let t := out.apply b.store
  let c : Cut S := ⟨t, max b.next (t.live.sup id + 1), by
    intro o live
    have le : o ≤ t.live.sup id := Finset.le_sup (f := id) live
    exact lt_of_lt_of_le (Nat.lt_succ_of_le le) (le_max_right ..)⟩
  refine ⟨c, .fire _ (p.intact_source f prior edits ok) ?_ (le_max_left ..) rfl, rfl⟩
  rw [allocated_ids]
  intro o h
  obtain ⟨i,_,rfl⟩ := List.mem_map.mp h
  exact Nat.le_add_right ..

end Plan

end Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.JointFirings.Ports
