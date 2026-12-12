module

public import Mathlib.Data.Finset.Sort
public import Mathlib.Order.WithBot

/-! # Publishing below the remaining frontier

An occurrence has its own key, even when several occurrences carry the
same value. Each unfinished branch supplies a lower bound on the keys it
can still produce. These bounds justify an ordered publication while
other branches remain unfinished, even within the same guest depth.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Control.OrderedFrontier

variable {Key Branch : Type} [LinearOrder Key]

structure Frontier (source : Key → Prop) (future : Branch → Key → Prop) where
  ready : Finset Key
  running : Finset Branch
  sound : ∀ key ∈ ready, source key
  covers : ∀ key, source key → key ∈ ready ∨ ∃ branch ∈ running, future branch key

variable {source : Key → Prop} {future : Branch → Key → Prop}

def Frontier.BelowRemaining (frontier : Frontier source future) (cut : WithTop Key) : Prop :=
  ∀ branch ∈ frontier.running, ∀ key, future branch key → cut ≤ (key : WithTop Key)

def Frontier.publish (frontier : Frontier source future) (cut : WithTop Key) : List Key :=
  (frontier.ready.filter fun (key : Key) => (key : WithTop Key) < cut).sort

theorem Frontier.publish_exact (frontier : Frontier source future) (cut : WithTop Key)
    (qualified : frontier.BelowRemaining cut) (key : Key) :
    key ∈ frontier.publish cut ↔ source key ∧ (key : WithTop Key) < cut := by
  simp only [Frontier.publish,Finset.mem_sort,Finset.mem_filter]
  constructor
  · rintro ⟨ready,below⟩
    exact ⟨frontier.sound key ready,below⟩
  · rintro ⟨derived,below⟩
    rcases frontier.covers key derived with ready | ⟨branch,runs,possible⟩
    · exact ⟨ready,below⟩
    · exact (not_lt_of_ge (qualified branch runs key possible) below).elim

theorem Frontier.publish_sorted (frontier : Frontier source future) (cut : WithTop Key) :
    (frontier.publish cut).Pairwise (· ≤ ·) := Finset.pairwise_sort _ _

theorem Frontier.publish_nodup (frontier : Frontier source future) (cut : WithTop Key) :
    (frontier.publish cut).Nodup := Finset.sort_nodup _ _

private theorem filter_prefix (keys : List Key) (cut : WithTop Key)
    (sorted : keys.Pairwise (· ≤ ·)) :
    keys.filter (fun (key : Key) => decide ((key : WithTop Key) < cut)) <+: keys := by
  induction keys with
  | nil => simp
  | cons key rest ih =>
    obtain ⟨later,ordered⟩ := List.pairwise_cons.mp sorted
    by_cases below : (key : WithTop Key) < cut
    · obtain ⟨tail,extension⟩ := ih ordered
      exact ⟨tail,by simp [below,extension]⟩
    · have empty : rest.filter (fun (key : Key) => decide ((key : WithTop Key) < cut)) = [] := by
        apply List.filter_eq_nil_iff.mpr
        intro other present inside
        have order : (key : WithTop Key) ≤ (other : WithTop Key) := WithTop.coe_le_coe.mpr (later other present)
        exact below (lt_of_le_of_lt order (of_decide_eq_true inside))
      simp [below,empty]

/-- Growing the certified lower bound appends a contiguous interval.
Only the source occurrence relation is shared between the two states.
The representation and scheduling of their remaining branches may differ. -/
theorem Frontier.extends {Other : Type} {otherFuture : Other → Key → Prop}
    (early : Frontier source future) (late : Frontier source otherFuture)
    {left right : WithTop Key} (oldBound : early.BelowRemaining left) (newBound : late.BelowRemaining right)
    (advanced : left ≤ right) : early.publish left <+: late.publish right := by
  let inside : Key → Bool := fun key => decide ((key : WithTop Key) < left)
  have perm : (early.publish left).Perm ((late.publish right).filter inside) := by
    apply (List.perm_ext_iff_of_nodup (early.publish_nodup left) ((late.publish_nodup right).filter _)).mpr
    intro key
    rw [early.publish_exact left oldBound key, List.mem_filter, late.publish_exact right newBound key]
    simp only [inside,decide_eq_true_eq]
    exact ⟨fun h => ⟨⟨h.1,h.2.trans_le advanced⟩,h.2⟩,fun h => ⟨h.1.1,h.2⟩⟩
  have exactPrefix := perm.eq_of_pairwise' (early.publish_sorted left) ((late.publish_sorted right).filter _)
  rw [exactPrefix]
  exact filter_prefix (late.publish right) left (late.publish_sorted right)

theorem Frontier.finished_all (frontier : Frontier source future) (closed : frontier.running = ∅) (key : Key) :
    key ∈ frontier.publish ⊤ ↔ source key := by
  have noFuture : frontier.BelowRemaining ⊤ := by simp [Frontier.BelowRemaining,closed]
  simpa using frontier.publish_exact ⊤ noFuture key

private def withSibling (sibling : Nat) : Frontier (fun key => key = 1 ∨ key = sibling)
    (fun (_ : Unit) key => key = sibling) where
  ready := {1}
  running := {()}
  sound := fun _ h => .inl (Finset.mem_singleton.mp h)
  covers := by
    intro key seen
    rcases seen with rfl | equal
    · exact .inl (by simp)
    · exact .inr ⟨(),by simp,equal⟩

private theorem sibling_bound (sibling : Nat) : (withSibling sibling).BelowRemaining (sibling : WithTop Nat) := by
  intro branch running key possible
  change key = sibling at possible
  simp [possible]

/-- Later unfinished work permits the ready answer. An earlier sibling
with the same ready set permits an empty verified prefix. -/
example : (1 : Nat) ∈ (withSibling 2).publish ((2 : Nat) : WithTop Nat) ∧
    (withSibling 0).publish ((0 : Nat) : WithTop Nat) = [] := by
  refine ⟨(Frontier.publish_exact _ _ (sibling_bound 2) 1).mpr ⟨.inl rfl, WithTop.coe_lt_coe.mpr (by decide)⟩, ?_⟩
  apply List.eq_nil_iff_forall_not_mem.mpr
  intro key published
  have ltZero := ((withSibling 0).publish_exact _ (sibling_bound 0) key).mp published
  exact Nat.not_lt_zero key (WithTop.coe_lt_coe.mp ltZero.2)

end Mettapedia.GSLT.Control.OrderedFrontier
