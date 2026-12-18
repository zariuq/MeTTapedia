module

public import Mettapedia.CognitiveArchitecture.CollectiveAgency.ReplyViews
public import Mettapedia.GSLT.Scope.CoarsestTypedMemory

/-!
# Changing the scope of anonymous reply reports

The admissible view changes determine a set of reachable named slots.
An old memory can support a new policy iff no new slot becomes visible,
or at most one slot was hidden in the first place. In the latter case
the aggregate already determines the last response. This is inference
about replies, not authority to change them.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.CognitiveArchitecture.CollectiveAgency.ReplyViewChange

open AnonymousReplies ReplyViews Mettapedia.GSLT.Scope.CoarsestTypedMemory

variable {V W I A : Type*} [Fintype I] [DecidableEq I]
  (visible : V → Finset I) (gate : V → V → Prop) (allows : I → A → A → Prop)

theorem mergeable (s t : State V I A) :
    Mergeable (enabled gate allows) step (reports visible) s t ↔
      memory visible gate s = memory visible gate t := by
  constructor
  · intro h
    let P : TypedMemory (enabled gate allows) step (reports visible)
        (generated (enabled gate allows) step s t) :=
      ⟨generated_equivalence ..,h,generated_closed ..⟩
    obtain ⟨q,a⟩ := P.view _ _ _
    exact coarsest visible gate allows q a (Quot.sound (generated_base (enabled gate allows) step s t))
  intro e
  have P := TypedMemory.ofView _ _ _ (memory_answers visible gate)
    (memory_updates visible gate allows)
  exact P.mergeable _ _ _ e

variable (next : W → Finset I) (may : W → W → Prop)
  (later : I → A → A → Prop) (v : V) (w : W)

/-- Only information relevant to every permitted future use of the
    new policy needs to be recoverable. -/
def supports (x : I → A) :=
  ∀ y, Mergeable (enabled gate allows) step (reports visible) (v,x) (v,y) →
    Mergeable (enabled may later) step (reports next) (w,x) (w,y)

def unanimous (T : Finset I) (x : I → A) := ∀ i ∉ T, ∀ j ∉ T, x i = x j

theorem pointwise (x : I → A) :
    supports visible gate allows next may later v w x ↔
      exposed next may w ⊆ exposed visible gate v ∨ unanimous (exposed visible gate v) x := by
  constructor
  · intro reuse
    by_cases sub : exposed next may w ⊆ exposed visible gate v
    · exact .inl sub
    right
    obtain ⟨i,hi,hidden⟩ := Finset.not_subset.mp sub
    have forced : ∀ y : I → A, memory visible gate (v,x) = memory visible gate (v,y) → y i = x i := by
      intro y same
      have after := (mergeable next may later ..).mp
        (reuse y ((mergeable visible gate allows ..).mpr same))
      exact (((agrees_iff _).mp after).2 i hi).symm
    have seen := ((identifiable_iff visible gate i).mp forced).resolve_left hidden
    exact fun j a k b => (seen j a).trans (seen k b).symm
  intro valid y before
  have eq := (mergeable ..).mp before
  have now := (agrees_iff _).mp eq
  apply (mergeable ..).mpr
  apply (agrees_iff _).mpr
  refine ⟨now.1,?_⟩
  intro i hi
  by_cases known : i ∈ exposed visible gate v
  · exact now.2 i known
  have rest := valid.resolve_left (fun sub => known (sub hi))
  exact ((identifiable_iff visible gate i).mpr (.inr (fun j hj => rest j hj i known)) y eq).symm

theorem uniform [Nontrivial A] :
    (∀ x, supports visible gate allows next may later v w x) ↔
      exposed next may w ⊆ exposed visible gate v ∨
        {i | i ∉ exposed visible gate v}.Subsingleton := by
  constructor
  · intro reuse
    by_cases sub : exposed next may w ⊆ exposed visible gate v
    · exact .inl sub
    right
    intro i hi j hj
    by_contra diff
    obtain ⟨a,b,ne⟩ := exists_pair_ne A
    let x := fun k => if k = i then a else b
    have same := ((pointwise ..).mp (reuse x)).resolve_left sub
    exact ne (by simpa [x,Ne.symm diff] using same i hi j hj)
  rintro (sub|few) x
  · exact (pointwise ..).mpr (.inl sub)
  exact (pointwise ..).mpr (.inr fun _ a _ b => congrArg x (few a b))

namespace Controls

open ReplyViews.Controls

def names : Unit → Finset (Fin 3) := fun _ => {1}

def stay (x y : Unit) := x = y

theorem changing :
    supports window access revision names stay revision false () (fun _ => false) ∧
    ¬ supports window access revision names stay revision false () replies := by
  constructor
  · exact (pointwise ..).mpr (.inr (fun _ _ _ _ => rfl))
  intro ok
  have survived := ok exchanged ((mergeable ..).mpr views.2.2.1)
  have last := (mergeable ..).mp survived
  have pair := (agrees_iff _).mp last
  exact (by decide : replies 1 ≠ exchanged 1)
    (pair.2 1 (present names stay () (by decide)))

/-- When all but the last entry are already exposed the move to a
    fully named roster costs no additional reply information. -/
theorem one_hidden {s : Finset I} {i : I} (all : ∀ j, j ≠ i → j ∈ s)
    (allows : I → Bool → Bool → Prop) :
    ∀ x, supports (fun _ => s) stay allows (fun _ => Finset.univ) stay allows () () x := by
  apply (uniform ..).mpr
  right
  intro j hj k hk
  have only (r : I) (h : r ∉ exposed (fun _ => s) stay ()) : r = i :=
    Classical.byContradiction fun ne => h (present _ _ _ (all _ ne))
  exact (only _ hj).trans (only _ hk).symm

end Controls

end Mettapedia.CognitiveArchitecture.CollectiveAgency.ReplyViewChange
