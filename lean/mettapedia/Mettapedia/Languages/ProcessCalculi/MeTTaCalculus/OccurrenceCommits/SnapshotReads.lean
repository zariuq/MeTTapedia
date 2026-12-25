module

public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Bindings.Access
public import Mettapedia.Languages.ProcessCalculi.MeTTaCalculus.OccurrenceCommits.SearchAnswers

/-!
# Reading a snapshot takes and makes nothing

`Bindings.Access` treats programs that look at one snapshot: at a slot, at a region or at the
knowledge, with calls that see only their arguments in between. A saved execution is valid at
another snapshot exactly when the observations on its path agree (`Access.retained`,
`Access.Stable`).

This is the replay of `ProgramPaths` for steps that only read. The atoms and the knowledge of a
snapshot are the occurrences of a store. A slot that was found is kept, an empty slot and a region
are queries, and a call does nothing. The observations agree exactly when the composite of the path
is enabled at the other snapshot (`stable_iff_enabled_rule`).

The content of an address does not change here. An address that is used again for something else
would be another occurrence.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.ProcessCalculi.MeTTaCalculus.OccurrenceCommits.SnapshotReads

open Mettapedia.GSLT.Dynamics.ResumptionAlgebra
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Bindings

universe u v

variable {T O Q : Type} [DecidableEq O] {Local : Type → Type → Type u}

/-- What a snapshot consists of: the atoms at its addresses, and its knowledge. -/
abbrev Item (T O Q : Type) := O ⊕ Access.Store T Q

/-- The label of an atom is its content together with its address, so that one can ask whether an
address is empty. -/
def label (content : O → T) : Item T O Q → (O × T) ⊕ Access.Store T Q :=
  Sum.map (fun i => (i, content i)) id

/-- The occurrences of a snapshot. -/
def items (present : Finset O) (facts : Access.Store T Q) : Finset (Item T O Q) :=
  present.disjSum {facts}

/-- What can be observed of a snapshot. -/
def readout (content : O → T) (present : Finset O) (facts : Access.Store T Q) :
    Access.Readout T O Q where
  slot i := if i ∈ present then some (content i) else none
  region test := present.filter fun i => test (content i) = true
  knowledge := facts

/-- The requests of `Access` as steps that only read. -/
def reading (service : Meaning Local) (content : O → T) :
    StoreHandler (Item T O Q) ((O × T) ⊕ Access.Store T Q)
      (Adaptive.Request.Reply (Op := Access.Op T O Q Local)) where
  label := label content
  allow
    | ⟨.slot, i⟩, found => ∀ t, found = some t → t = content i
    | ⟨.region, _⟩, _ => True
    | ⟨.knowledge, _⟩, _ => True
    | ⟨.call c, a⟩, b => service c a b
  step
    | ⟨.slot, i⟩, some _ => .keepOne (.inl i)
    | ⟨.slot, i⟩, none =>
      ⟨∅, ∅, ∅, [⟨Sum.elim (fun x => decide (x.1 = i)) fun _ => false, ∅⟩]⟩
    | ⟨.region, test⟩, found =>
      ⟨∅, ∅, ∅, [⟨Sum.elim (fun x => test x.2) fun _ => false, found.map .inl⟩]⟩
    | ⟨.knowledge, _⟩, facts => .keepOne (.inr facts)
    | ⟨.call _, _⟩, _ => .idle

variable {service : Meaning Local} {content : O → T}

theorem readOnly (q : Adaptive.Request (Access.Op T O Q Local)) (r : q.Reply) :
    ((reading service content).step q r).ReadOnly := by
  obtain ⟨op, a⟩ := q
  cases op with
  | slot => cases r <;> exact ⟨rfl, rfl⟩
  | region => exact ⟨rfl, rfl⟩
  | knowledge => exact ⟨rfl, rfl⟩
  | call c => exact ⟨rfl, rfl⟩

/-- At a snapshot a request can have exactly the replies that `Access` gives it. -/
theorem offered_iff (present : Finset O) (facts : Access.Store T Q)
    (q : Adaptive.Request (Access.Op T O Q Local)) (r : q.Reply) :
    (reading service content).Offered (items present facts) q r ↔
      Adaptive.admits (Access.meaning service (readout content present facts)) q r := by
  obtain ⟨op, a⟩ := q
  cases op with
  | slot =>
    cases r with
    | none =>
      refine (and_iff_right fun t h => by cases h).trans (enabled_query_iff.trans ?_)
      change _ ↔ (if a ∈ present then some (content a) else none) = none
      rw [Finset.eq_empty_iff_forall_notMem]
      constructor
      · intro nothing
        exact ite_eq_right fun there => nothing (Sum.inl a) (mem_regionOf.mpr
          ⟨Finset.inl_mem_disjSum.mpr there, by simp [reading, label]⟩)
      · intro empty o member
        obtain ⟨there, same⟩ := mem_regionOf.mp member
        rcases o with i | k
        · obtain rfl : i = a := by simpa [reading, label] using same
          rw [ite_eq_left (Finset.inl_mem_disjSum.mp there)] at empty
          cases empty
        · simp [reading, label] at same
    | some t =>
      refine (and_congr_right fun _ => enabled_keepOne_iff).trans ?_
      change (∀ t', some t = some t' → t' = content a) ∧ Sum.inl a ∈ present.disjSum {facts} ↔
        (if a ∈ present then some (content a) else none) = some t
      rw [Finset.inl_mem_disjSum]
      by_cases there : a ∈ present <;> simp [there, eq_comm]
  | region =>
    refine (and_iff_right trivial).trans (enabled_query_iff.trans ?_)
    change _ ↔ (present.filter fun i => a (content i) = true) = r
    have same : regionOf (reading service content).label (items present facts)
        (Sum.elim (fun x => a x.2) fun _ => false) =
          (present.filter fun i => a (content i) = true).map Function.Embedding.inl := by
      ext (i | k) <;> simp [mem_regionOf, reading, label, items]
    exact (Eq.congr_left same).trans (Finset.map_injective _).eq_iff
  | knowledge =>
    refine (and_iff_right trivial).trans (enabled_keepOne_iff.trans ?_)
    change Sum.inr r ∈ present.disjSum {facts} ↔ facts = r
    rw [Finset.inr_mem_disjSum, Finset.mem_singleton, eq_comm]
  | call c => exact and_iff_left (enabled_idle _ _)

variable {A : Type v} {script : Adaptive.Program (Access.Op T O Q Local) A}
  {log : Adaptive.History (Access.Op T O Q Local)} {x : A} {present present' : Finset O}
  {facts facts' : Access.Store T Q}

variable [DecidableEq (Access.Store T Q)]

omit [DecidableEq (Access.Store T Q)] in
theorem onlyReads : (reading service content).OnlyReads script :=
  fun _ _ _ _ _ => readOnly _ _

/-- A script runs on the store of a snapshot just as it runs in `Access`. -/
theorem runs_iff_authorized :
    (reading service content).Runs (items present facts) script log x ↔
      Authorized (Adaptive.admits (Access.meaning service (readout content present facts)))
        script log x := by
  rw [StoreHandler.runs_iff_offered onlyReads, Authorized, Authorized]
  exact and_congr_right fun _ => forall₂_congr fun e _ => offered_iff present facts e.1 e.2

/-- **The observations agree exactly when the rule of the path is enabled.** An execution was found
at one snapshot. The condition of `Access` for its being valid at another one is the enabling of the
composite of its steps there. -/
theorem stable_iff_enabled_rule
    (found : Authorized (Adaptive.admits (Access.meaning service (readout content present facts)))
      script log x) :
    Access.Stable (readout content present facts) (readout content present' facts') log ↔
      Enabled (label content) (items present' facts') ((reading service content).rule log) := by
  rw [← Access.retained service _ (readout content present' facts') script log x found,
    ← runs_iff_authorized, (reading service content).replay_of_readOnly
      (runs_iff_authorized.mpr found) fun e _ => readOnly e.1 e.2, and_iff_right rfl]
  rfl

end Mettapedia.Languages.ProcessCalculi.MeTTaCalculus.OccurrenceCommits.SnapshotReads
