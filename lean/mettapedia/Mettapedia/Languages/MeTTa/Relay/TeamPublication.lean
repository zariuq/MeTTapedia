module

public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.JointFirings.ContextualTeams
public import Mettapedia.Machines.VersionedValidation.DeferredStep

/-!
# Deferred publication of a simultaneous team firing

The state is for one world. Grant identities are fixed at issue and never
recycled. Some grants additionally require the issuing theory revision.
An opaque pending item retains original grant identities in role order,
separately from what an observer can read of its effects.

The data clock counts writes. A read-only proposal still spends its
ticket but need not invalidate another reader. The argument does not
assume a serial order for the participating actions.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.MeTTa.Relay.TeamPublication

open Mettapedia.OSLF.Binding (Signature)
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting
open RuleSyntax.JointFirings Ports
open Mettapedia.Machines.VersionedValidation.DeferredStep

variable {S : Signature} {O : Type} {u : Ports S}

/-- Each subject supplies a distinct grant. A basis is absent for grants
independent of changes to the issuing mathematical theory. -/
structure Roster (u : Ports S) where
  grant : u.Role ↪ ℕ
  basis : u.Role → Option ℕ

def Roster.Live (r : Roster u) (s : State (Store S O)) (revision : ℕ) : Prop :=
  ∀ i, r.grant i ∉ s.revoked ∧ ∀ t, r.basis i = some t → t = revision

def Roster.entries (r : Roster u) (p : Ports.Plan u O) :=
  p.order.map fun i => (r.grant i, r.basis i)

def authorized (entries : List (ℕ × Option ℕ)) (s : State (Store S O)) (revision : ℕ) : Bool :=
  entries.all fun pair =>
    decide (pair.1 ∉ s.revoked) && (pair.2 == none || pair.2 == some revision)

theorem authorized_iff (r : Roster u) (p : Ports.Plan u O)
    (s : State (Store S O)) (revision : ℕ) :
    authorized (r.entries p) s revision = true ↔ r.Live s revision := by
  simp only [authorized, Roster.entries, List.all_eq_true, List.forall_mem_map, p.all, forall_const,
    Bool.and_eq_true, decide_eq_true_eq,
    Bool.or_eq_true, beq_iff_eq, Roster.Live]
  apply forall_congr'
  intro i
  apply and_congr_right
  intro _
  cases r.basis i <;> simp

structure Pending (S : Signature) (O : Type) where
  entries : List (ℕ × Option ℕ)
  stamp : ℕ
  ticket : ℕ
  update : Option (Store S O)

def save [DecidableEq O] (s : State (Store S O)) (r : Roster u)
    (p : Ports.Plan u O) (ticket : ℕ) (out : Plan.Effect u O) : Pending S O :=
  ⟨r.entries p, s.clock, ticket,
    if p.selection.taken.isEmpty && p.selection.made.isEmpty then none else some (out.apply s.data)⟩

def commit (s : State (Store S O)) (rev : ℕ) (members : List ℕ)
    (item : Pending S O) : Option (State (Store S O)) :=
  if members == item.entries.map Prod.fst && authorized item.entries s rev &&
      s.clock == item.stamp && decide (item.ticket ∉ s.spent) then
    let paid := {s with spent := insert item.ticket s.spent}
    match item.update with
    | none => some paid
    | some data => some {paid with data := data, clock := s.clock + 1}
  else none

theorem commit_iff (s t : State (Store S O)) (rev : ℕ) (members : List ℕ)
    (item : Pending S O) :
    commit s rev members item = some t ↔
      members = item.entries.map Prod.fst ∧ authorized item.entries s rev = true ∧
      s.clock = item.stamp ∧ item.ticket ∉ s.spent ∧
      t = ⟨item.update.getD s.data, s.clock + item.update.toList.length, s.revoked,
        insert item.ticket s.spent⟩ := by
  unfold commit
  cases h : item.update <;> simp [and_assoc] <;> grind

/-- Every successful publication is a legitimate evolution for all
other pending proposals. In particular theory and permission changes
need not be encoded as fake changes to the store. -/
theorem later {s t : State (Store S O)} {rev : ℕ} {members : List ℕ}
    {item : Pending S O} (h : commit s rev members item = some t) : Later s t := by
  obtain ⟨_,_,_,_,rfl⟩ := (commit_iff ..).mp h
  cases item.update with
  | none => exact Relation.ReflTransGen.single (.consume s _)
  | some d => exact (Relation.ReflTransGen.single (Edit.consume s item.ticket)).tail (.rewrite _ d)

theorem spent_once {s t v : State (Store S O)} {rev : ℕ} {members : List ℕ}
    {item : Pending S O} (h : commit s rev members item = some t)
    (edits : Later t v) (nextRev : ℕ) (other : List ℕ) :
    commit v nextRev other item = none := by
  obtain ⟨_,_,_,_,rfl⟩ := (commit_iff ..).mp h
  have spent : item.ticket ∈ v.spent := (evolution edits).2.2.2 (Finset.mem_insert_self ..)
  simp [commit,spent]

variable [DecidableEq O] (p : Ports.Plan u O)

def changes : ℕ :=
  if p.selection.taken.isEmpty && p.selection.made.isEmpty then 0 else 1

theorem read_only {s : Store S O} {canTake canMake : O → Bool} {out : Plan.Effect u O}
    (valid : p.Source s canTake canMake out)
    (unchanged : (p.selection.taken.isEmpty && p.selection.made.isEmpty) = true) :
    out.apply s = s := by
  simp only [Bool.and_eq_true, List.isEmpty_iff] at unchanged
  obtain ⟨take,make⟩ := unchanged
  have empty : out.rows = [] := by
    have mapped := valid.ids.trans make
    exact List.map_eq_nil_iff.mp mapped
  have equal : out.live = s.live := by
    rw [valid.2.1, take, make]
    simp
  simp [Plan.Effect.apply, empty, equal, RuleSyntax.Metagraph.RootCommit.overlay]

theorem saved_commit_iff (origin now endState : State (Store S O)) (r : Roster u)
    (ticket revision : ℕ) (members : List ℕ) (out : Plan.Effect u O)
    {canTake canMake : O → Bool} (live : p.Source now.data canTake canMake out)
    (edits : Later origin now) :
    commit now revision members (save origin r p ticket out) = some endState ↔
      members = p.order.map r.grant ∧ r.Live now revision ∧ now.clock = origin.clock ∧
      ticket ∉ now.spent ∧
      endState = ⟨out.apply now.data, now.clock + changes p, now.revoked, insert ticket now.spent⟩ := by
  rw [commit_iff]
  simp only [save, authorized_iff]
  simp only [Roster.entries, List.map_map, Function.comp_def]
  apply and_congr_right
  intro _
  apply and_congr_right
  intro _
  apply and_congr_right
  intro same
  have data := (evolution edits).2.1 same.symm
  by_cases noWrite : (p.selection.taken.isEmpty && p.selection.made.isEmpty) = true
  · simp [changes,noWrite,read_only p live noWrite]
  · simp [changes,noWrite,data]

/-- Selection uses one solver and one issued roster. Commit checks the
original role order and every present grant, not the public description.
A surviving selection preserves the complete source judgment at the new
cut, including the negative premises and all grouped outputs. -/
theorem publication_iff (origin now endState : State (Store S O)) (r : Roster u)
    (ticket initialRev revision : ℕ) (members : List ℕ) (out : Plan.Effect u O)
    (canTake canMake : O → Bool) (solve : ContextualFrameWorklist.Result (p.positive origin.data))
    (edits : Later origin now) :
    (authorized (r.entries p) origin initialRev = true ∧
     p.Compiled origin.data canTake canMake solve out ∧
     commit now revision members (save origin r p ticket out) = some endState) ↔
    r.Live origin initialRev ∧ members = p.order.map r.grant ∧
      r.Live now revision ∧ now.clock = origin.clock ∧ ticket ∉ now.spent ∧
      p.Source now.data canTake canMake out ∧
      endState = ⟨out.apply now.data, now.clock + changes p, now.revoked, insert ticket now.spent⟩ := by
  rw [authorized_iff, p.compiled_iff]
  apply and_congr_right
  intro _
  constructor
  · rintro ⟨selected, committed⟩
    have clock : now.clock = origin.clock := ((commit_iff ..).mp committed).2.2.1
    rw [(evolution edits).2.1 clock.symm] at selected
    obtain ⟨ids, current, _, free, target⟩ :=
      (saved_commit_iff p origin now endState r ticket revision members out selected edits).mp committed
    exact ⟨ids,current,clock,free,selected,target⟩
  · rintro ⟨ids,current,clock,free,selected,target⟩
    exact ⟨(evolution edits).2.1 clock.symm ▸ selected,
      (saved_commit_iff p origin now endState r ticket revision members out selected edits).mpr
        ⟨ids,current,clock,free,target⟩⟩

end Mettapedia.Languages.MeTTa.Relay.TeamPublication
