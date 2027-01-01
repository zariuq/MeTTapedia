module

public import Mettapedia.OSLF.NativeTypes.GeneratedLogic.ChoiceProjection

/-!
# A smallest set of occurrences for all progress deadlines

Every nonempty row needs a witness to availability. One occurrence
suffices if it can witness both the earliest possible success and the
latest unavoidable success, including failure at every deadline.
Otherwise two suffice and two are necessary. The optimization is
simultaneous over all rows. It retains an observation of the original
relation and grants no power to control replies.
-/

@[expose] public section
set_option autoImplicit false

namespace Mettapedia.OSLF.NativeTypes.GeneratedLogic.Scheduling.Projection.ProgressBasis

open Mettapedia.GSLT.InevitableObservation
open Mettapedia.Logic.Relation.StrategyNeed

variable {E X : Type*}

def witnesses (p : E → ℕ → Prop) (row kept : Finset E) :=
  ∀ n, (∃ e ∈ row, p e n) → ∃ d ∈ kept, p d n

structure Covers (p q : E → ℕ → Prop) (row kept : Finset E) : Prop where
  inside : kept ⊆ row
  live : row.Nonempty → kept.Nonempty
  left : witnesses p row kept
  right : witnesses q row kept

open scoped Classical in
noncomputable def cost (p q : E → ℕ → Prop) (row : Finset E) : ℕ :=
  if row.Nonempty then
    if ∃ e ∈ row, witnesses p row {e} ∧ witnesses q row {e} then 1 else 2
  else 0

theorem lower_bound {p q : E → ℕ → Prop} {row kept : Finset E}
    (ok : Covers p q row kept) : cost p q row ≤ kept.card := by
  classical
  unfold cost
  split
  · rename_i active
    have pos := Finset.card_pos.mpr (ok.live active)
    split
    · exact pos
    · rename_i separate
      by_contra small
      obtain ⟨e,rfl⟩ := Finset.card_eq_one.mp (show kept.card = 1 by omega)
      exact separate ⟨e,ok.inside (Finset.mem_singleton_self e),ok.left,ok.right⟩
  · exact Nat.zero_le _

def nested (p : E → ℕ → Prop) :=
  ∀ e f, (∀ n, p e n → p f n) ∨ ∀ n, p f n → p e n

private theorem widest {p : E → ℕ → Prop} (order : nested p)
    (row : Finset E) (active : row.Nonempty) :
    ∃ e ∈ row, ∀ n, (∃ f ∈ row, p f n) → p e n := by
  classical
  induction row using Finset.induction_on with
  | empty => exact (Finset.not_nonempty_empty active).elim
  | @insert a row _ ih =>
    by_cases nonempty : row.Nonempty
    · obtain ⟨e,m,top⟩ := ih nonempty
      rcases order a e with le | ge
      · refine ⟨e,Finset.mem_insert_of_mem m,?_⟩
        rintro n ⟨f,h,q⟩
        rcases Finset.mem_insert.mp h with rfl | hf
        · exact le n q
        · exact top n ⟨f,hf,q⟩
      · refine ⟨a,Finset.mem_insert_self ..,?_⟩
        rintro n ⟨f,h,q⟩
        rcases Finset.mem_insert.mp h with rfl | hf
        · exact q
        · exact ge n (top n ⟨f,hf,q⟩)
    · rw [Finset.not_nonempty_iff_eq_empty.mp nonempty]
      exact ⟨a,Finset.mem_insert_self ..,by simp⟩

theorem optimum {p q : E → ℕ → Prop} (left : nested p) (right : nested q) (row : Finset E) :
    ∃ kept, Covers p q row kept ∧ kept.card = cost p q row := by
  classical
  by_cases active : row.Nonempty
  · by_cases joint : ∃ e ∈ row, witnesses p row {e} ∧ witnesses q row {e}
    · obtain ⟨e,m,h,k⟩ := joint
      have ok : Covers p q row {e} :=
        ⟨Finset.singleton_subset_iff.mpr m,fun _ => Finset.singleton_nonempty e,h,k⟩
      exact ⟨{e},ok,by simp [cost,active,show ∃ a ∈ row,
        witnesses p row {a} ∧ witnesses q row {a} from ⟨e,m,h,k⟩]⟩
    · obtain ⟨e,m,h⟩ := widest left row active
      obtain ⟨f,t,k⟩ := widest right row active
      have ok : Covers p q row {e,f} :=
        ⟨by simp [Finset.insert_subset_iff,m,t],fun _ => ⟨e,by simp⟩,
          fun n a => ⟨e,by simp,h n a⟩,fun n a => ⟨f,by simp,k n a⟩⟩
      refine ⟨{e,f},ok,le_antisymm ?_ (lower_bound ok)⟩
      simpa only [cost,ite_eq_left active,ite_eq_right joint,Finset.card_singleton] using
        Finset.card_insert_le e ({f} : Finset E)
  · rw [Finset.not_nonempty_iff_eq_empty.mp active]
    exact ⟨∅,⟨by simp,id,fun _ => id,fun _ => id⟩,by simp [cost]⟩

private theorem increasing {p : E → ℕ → Prop}
    (up : ∀ e m n, m ≤ n → p e m → p e n) : nested p := by
  classical
  intro e f
  by_cases forward : ∀ n, p e n → p f n
  · exact .inl forward
  push Not at forward
  obtain ⟨m,hit,miss⟩ := forward
  exact .inr fun n h => up e m n (le_of_not_gt fun lt => miss (up f n m lt.le h)) hit

variable (row : X → Finset E) (target : X → E → X) (goal : X → Prop)

def arcs (x y : X) := ∃ e ∈ row x, target x e = y

def early (x : X) (e : E) (n : ℕ) :=
  ¬goal x ∧ MayWithin (arcs row target) goal n (target x e)

def late (x : X) (e : E) (n : ℕ) :=
  ¬goal x ∧ ¬Within (arcs row target) goal n (target x e)

theorem row_optimum (x : X) :
    ∃ kept, Covers (early row target goal x) (late row target goal x) (row x) kept ∧
      kept.card = cost (early row target goal x) (late row target goal x) (row x) := by
  apply optimum
  · exact increasing fun _ _ _ le h => ⟨h.1,h.2.mono le⟩
  · let p (e : E) (k : ℕ) := Within (arcs row target) goal k (target x e)
    have nestedP : nested p := increasing fun _ _ _ le h => Within.mono h le
    intro e f
    rcases nestedP e f with le | ge
    · exact .inr fun n h => ⟨h.1,fun win => h.2 (le n win)⟩
    · exact .inl fun n h => ⟨h.1,fun win => h.2 (ge n win)⟩

/-- Occurrences, including duplicates, are available for selection.
The two observations compare entire paths in the resulting relation. -/
structure Preserves (kept : X → Finset E) : Prop where
  inside : ∀ x, kept x ⊆ row x
  live : Complete (arcs kept target) (arcs row target)
  may : ∀ k x, MayWithin (arcs kept target) goal k x ↔ MayWithin (arcs row target) goal k x
  must : ∀ k x, Within (arcs kept target) goal k x ↔ Within (arcs row target) goal k x

private theorem restricts {kept : X → Finset E} (h : ∀ x, kept x ⊆ row x) :
    IsStrategy (arcs kept target) (arcs row target) := by
  rintro x y ⟨e,m,eq⟩
  exact ⟨e,h x m,eq⟩

theorem preserves_iff (kept : X → Finset E) :
    Preserves row target goal kept ↔
      ∀ x, Covers (early row target goal x) (late row target goal x) (row x) (kept x) := by
  constructor
  · intro h x
    have sub : IsStrategy (arcs kept target) (arcs row target) := restricts row target h.inside
    refine ⟨h.inside x,?_,?_,?_⟩
    · rintro ⟨e,m⟩
      by_contra empty
      exact h.live x (fun _ ⟨d,k,_⟩ => empty ⟨d,k⟩) _ ⟨e,m,rfl⟩
    · rintro n ⟨e,m,miss,q⟩
      obtain ⟨_,⟨d,mem,rfl⟩,win⟩ :=
        (may_iff sub).mp h.may x miss n ⟨_,⟨e,m,rfl⟩,q⟩
      exact ⟨d,mem,miss,win⟩
    · rintro n ⟨e,m,miss,q⟩
      obtain ⟨_,⟨d,mem,rfl⟩,loss⟩ :=
        (must_iff sub h.live).mp h.must x miss n ⟨_,⟨e,m,rfl⟩,q⟩
      exact ⟨d,mem,miss,loss⟩
  · intro h
    have sub : IsStrategy (arcs kept target) (arcs row target) :=
      restricts row target fun x => (h x).inside
    have live : Complete (arcs kept target) (arcs row target) := by
      rintro x stopped _ ⟨e,m,_⟩
      obtain ⟨d,k⟩ := (h x).live ⟨e,m⟩
      exact stopped _ ⟨d,k,rfl⟩
    refine ⟨fun x => (h x).inside,live,(may_iff sub).mpr ?_,(must_iff sub live).mpr ?_⟩
    · rintro x miss n ⟨_,⟨e,m,rfl⟩,win⟩
      obtain ⟨d,k,_,w⟩ := (h x).left n ⟨e,m,miss,win⟩
      exact ⟨_,⟨d,k,rfl⟩,w⟩
    · rintro x miss n ⟨_,⟨e,m,rfl⟩,loss⟩
      obtain ⟨d,k,_,w⟩ := (h x).right n ⟨e,m,miss,loss⟩
      exact ⟨_,⟨d,k,rfl⟩,w⟩

theorem finite_row (x : X) : {y | arcs row target x y}.Finite := by
  apply ((row x).finite_toSet.image (target x)).subset
  exact fun _ h => h

/-- Finite occurrence rows suffice for unbounded progress as well,
even if the underlying language has infinitely many states. -/
theorem unbounded {kept : X → Finset E} (ok : Preserves row target goal kept) (x : X) :
    ((∃ y, Relation.ReflTransGen (arcs kept target) x y ∧ goal y) ↔
      ∃ y, Relation.ReflTransGen (arcs row target) x y ∧ goal y) ∧
    (Inevitable (arcs kept target) goal x ↔ Inevitable (arcs row target) goal x) := by
  constructor
  · rw [eventual,eventual]
    exact exists_congr fun n => ok.may n x
  · rw [inevitable_iff_bounded (fun s _ _ => finite_row kept target s),
        inevitable_iff_bounded (fun s _ _ => finite_row row target s)]
    exact exists_congr fun n => ok.must n x

/-- Local minima can be attained simultaneously, including around
cycles. No competing projection can be smaller at even one state. -/
theorem minimum :
    ∃ kept, Preserves row target goal kept ∧
      (∀ x, (kept x).card = cost (early row target goal x) (late row target goal x) (row x)) ∧
      ∀ alternative, Preserves row target goal alternative →
        ∀ x, (kept x).card ≤ (alternative x).card := by
  choose kept ok count using row_optimum row target goal
  refine ⟨kept,(preserves_iff row target goal kept).mpr ok,count,?_⟩
  intro alternative valid x
  rw [count]
  exact lower_bound ((preserves_iff row target goal alternative).mp valid x)

end Mettapedia.OSLF.NativeTypes.GeneratedLogic.Scheduling.Projection.ProgressBasis
