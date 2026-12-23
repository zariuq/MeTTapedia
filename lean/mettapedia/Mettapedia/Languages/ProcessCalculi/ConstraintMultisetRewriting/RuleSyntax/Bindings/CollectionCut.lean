module

public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Bindings.Atomic

/-!
# One observation of the sample region

A complete regional read can see an insertion even if it reads no row at
all. A certificate records the set of occupied sample slots and the sum.
We prove exactly when it can be used under the written rule, and relate a
single-pass implementation to the common atomic service. A different
sample payload at the same slot is possible between arbitrary snapshots.
Resource admission by itself does not test the payload.
-/

@[expose] public section
set_option autoImplicit false

namespace Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Bindings.CollectionCut

open Interface (Frames)
open Worlds.Packages (extend)
open MeTTaCalculus.OccurrenceCommits
open Collect

variable {Obj O V Q : Type} {Tm : Obj → Type} {Hom : Obj → Obj → Type}
  (s : Snapshot (Data Tm O V) O Q) (X : Frames Tm Hom)
  (i j : O) (confidence : Q) [DecidableEq O]

/-- Every sample, including two distinct occurrences of one value, belongs
to the commit's regional reads. -/
theorem observed (r : Finset O) (v : V) :
    (record s X i j confidence r v).commit.learnedFrom = insert i r := by
  ext k
  simp [Change.commit, Selection.commit, record]

theorem resource_iff (r : Finset O) (v : V) :
    (record s X i j confidence r v).Legal s ↔
      i ∈ s.present ∧ j ∉ s.present ∧ rows s = r := by
  constructor
  · intro h
    have e := h.2.2.2
    exact ⟨e.taken_subset (by simp [Change.commit,Selection.commit,record]),
      Finset.disjoint_left.mp e.fresh (by simp [Change.commit,Selection.commit,record]),
      e.queries_hold ⟨isSample,r⟩ (by simp [Change.commit,record])⟩
  · rintro ⟨live,free,rfl⟩
    refine ⟨List.nodup_singleton _,List.nodup_singleton _,rfl,?_,?_,?_,?_,?_⟩ <;>
      simp [Change.commit,Selection.commit,record,live,free,PredicateQuery.Holds,regionOf,rows]

/-- The order-independent result actually used by the continuation. -/
structure Reading (O V : Type) where
  ids : Finset O
  amount : V
  deriving DecidableEq

variable [AddCommMonoid V]

def observe : Reading O V := ⟨rows s,total s⟩

def issue (saved : Reading O V) : Proposal (Hom := Hom) s :=
  record s X i j confidence saved.ids saved.amount

omit [DecidableEq O] [AddCommMonoid V] in
theorem issue_injective : Function.Injective (issue s X i j confidence) := by
  rintro ⟨r,v⟩ ⟨u,w⟩ h
  simp [issue,record] at h
  simp_all

variable [LinearOrder V] (minimum : V) (w : Q) (external : V → V → Prop)

/-- The reference operation evaluates the actual four-premise body. -/
def accepted (p : Proposal (Hom := Hom) s) : Prop :=
  (rule minimum confidence w).code.Yields (meaning s X external)
    ((minimum,confidence),(i,j)) p ∧ p.Legal s

theorem accepted_iff (saved : Reading O V) :
    accepted s X i j confidence minimum w external (issue s X i j confidence saved) ↔
      s.label i = .inr .request ∧ i ∈ s.present ∧ j ∉ s.present ∧
      minimum ≤ saved.amount ∧ observe s = saved := by
  unfold accepted issue
  rw [binds, resource_iff]
  change ((s.label i = .inr .request ∧ minimum ≤ total s ∧
    issue s X i j confidence (observe s) = issue s X i j confidence saved) ∧ _) ↔ _
  rw [(issue_injective s X i j confidence).eq_iff]
  constructor
  · rintro ⟨⟨label,enough,rfl⟩,live,free,_⟩
    exact ⟨label,live,free,enough,rfl⟩
  · rintro ⟨label,live,free,enough,rfl⟩
    exact ⟨⟨label,enough,rfl⟩,live,free,rfl⟩

/-- Publish from a measured answer. No search, sum or regional query is
performed by this decision. Its caller supplies freshness of the reading. -/
def finish (saved : Reading O V) : Option (Proposal (Hom := Hom) s) :=
  match s.label i with
  | .inr .request =>
    if i ∈ s.present ∧ j ∉ s.present ∧ minimum ≤ saved.amount then
      some (issue s X i j confidence saved)
    else none
  | _ => none

omit [AddCommMonoid V] in
theorem finish_iff (saved : Reading O V) (p : Proposal (Hom := Hom) s) :
    finish s X i j confidence minimum saved = some p ↔
      s.label i = .inr .request ∧ i ∈ s.present ∧ j ∉ s.present ∧
      minimum ≤ saved.amount ∧ issue s X i j confidence saved = p := by
  cases h : s.label i with
  | inl => simp [finish,h]
  | inr r => cases r <;> simp [finish,h,ite_eq_iff,and_assoc]

theorem fresh (saved : Reading O V) (ok : observe s = saved)
    (p : Proposal (Hom := Hom) s) :
    finish s X i j confidence minimum saved = some p ↔
      accepted s X i j confidence minimum w external p := by
  subst saved
  rw [finish_iff]
  constructor
  · rintro ⟨a,b,c,d,rfl⟩
    exact (accepted_iff ..).mpr ⟨a,b,c,d,rfl⟩
  · intro h
    obtain ⟨y,e⟩ := h
    obtain ⟨a,d,rfl⟩ := (binds ..).mp y
    obtain ⟨b,c,_⟩ := (resource_iff ..).mp e
    exact ⟨a,b,c,d,rfl⟩

/-- Running without a gap requires one traversal. A traversal order is
input to the implementation and is absent from the returned report. -/
def onePass (order : List O) : Option (Proposal (Hom := Hom) s) × ℕ :=
  let r := Scan.scan s order
  (finish s X i j confidence minimum ⟨r.keys.toFinset,r.amount⟩,r.work)

theorem onePass_iff (order : List O) (covers : (order : Multiset O) = s.present.val)
    (p : Proposal (Hom := Hom) s) :
    ((onePass s X i j confidence minimum order).1 = some p ↔
      accepted s X i j confidence minimum w external p) ∧
    (onePass s X i j confidence minimum order).2 = s.present.card + (rows s).card ∧
    (onePass s X i j confidence minimum order).2 ≤ 2 * s.present.card := by
  obtain ⟨keys,value,work⟩ := Scan.spec s order covers
  refine ⟨fresh s X i j confidence minimum w external _ ?_ p,work,Scan.bound s order covers⟩
  rw [value]
  have k := congrArg Multiset.toFinset keys
  simpa [observe] using congrArg (fun r => Reading.mk r (total s)) k.symm


theorem atomic_iff (order : List O) (covers : (order : Multiset O) = s.present.val)
    (p : Proposal (Hom := Hom) s) (t : Snapshot (Data Tm O V) O Q) :
    Atomic.call (extend X _) (Atomic.Aggregate.region X external minimum confidence w)
      s ((),i,j) = (t,.committed s.frame p) ↔
      (onePass s X i j confidence minimum order).1 = some p ∧ publish (extend X _) s p = t := by
  rw [(onePass_iff s X i j confidence minimum w external order covers p).1]
  have h := Atomic.exact_call (extend X _) (Atomic.Aggregate.region X external minimum confidence w)
    s () (i,j) p t
  constructor
  · intro done
    obtain ⟨_,body,legal,out⟩ := h.mp done
    exact ⟨⟨body,legal⟩,out⟩
  · rintro ⟨⟨body,legal⟩,out⟩
    exact h.mpr ⟨rfl,body,legal,out⟩

/-- At a fixed cut one traversal and the resource checks suffice for the
whole operation, including refusal and the full committed record. -/
def serve (order : List O) :
    Snapshot (Data Tm O V) O Q × Atomic.Reply (Data Tm O V) Hom O Q :=
  match (onePass s X i j confidence minimum order).1 with
  | none => (s,.refused)
  | some p => (publish (extend X _) s p,.committed s.frame p)

theorem serves (order : List O) (covers : (order : Multiset O) = s.present.val) :
    serve s X i j confidence minimum order =
    Atomic.call (extend X _) (Atomic.Aggregate.region X external minimum confidence w)
      s ((),i,j) := by
  let R := Atomic.Aggregate.region (O := O) X external minimum confidence w
  unfold serve
  cases h : (onePass s X i j confidence minimum order).1 with
  | some p =>
    exact ((atomic_iff s X i j confidence minimum w external order covers p _).mpr ⟨h,rfl⟩).symm
  | none =>
    have inside : Atomic.inRegion R s () = true := rfl
    have impossible (p : Proposal (Hom := Hom) s) :
        ¬ Atomic.call (extend X _) R s ((),i,j) =
          (publish (extend X _) s p,.committed s.frame p) := by
      intro done
      have issued := ((atomic_iff s X i j confidence minimum w external order covers p _).mp done).1
      rw [h] at issued
      contradiction
    change (s,Atomic.Reply.refused) = Atomic.call _ R s _
    unfold Atomic.call at *
    simp only [inside, ite_true] at *
    split
    · rfl
    · split
      · rename_i p hp ok
        exact (impossible p (by simp only [hp,ite_eq_left ok])).elim
      · rfl

/-- Advice can be retained across an edit by a stable reading. Conditions
on the request slot, result slot and threshold are still decided at use. -/
theorem reuse (prior : Snapshot (Data Tm O V) O Q)
    (same : observe prior = observe s) (p : Proposal (Hom := Hom) s) :
    finish s X i j confidence minimum (observe prior) = some p ↔
      accepted s X i j confidence minimum w external p :=
  fresh s X i j confidence minimum w external _ same.symm p

omit [DecidableEq O] [LinearOrder V] in
theorem sufficient (prior : Snapshot (Data Tm O V) O Q)
    (membership : rows prior = rows s)
    (payload : ∀ i ∈ rows prior, value prior i = value s i) :
    observe prior = observe s := by
  have v : total prior = total s := by
    change Multiset.sum ((rows prior).val.map (value prior)) =
      Multiset.sum ((rows s).val.map (value s))
    rw [← membership]
    exact congrArg Multiset.sum (Multiset.map_congr rfl payload)
  rw [observe,observe,v,membership]

end Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Bindings.CollectionCut
