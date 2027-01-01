module

public import Mettapedia.GSLT.Core.InevitableDeadlines
public import Mettapedia.OSLF.NativeTypes.GeneratedLogic.PartialProgress
public import Mathlib.Data.Finset.Lattice.Fold

/-!
# Observing two strategies at a deadline

The same generated goal can be reached along some path or forced on
every maximal path. These formulas count transitions of the selected
label. The diamond in the universal test excludes premature deadlock.
A survey may resolve both formulas before the rest of the graph is known.
-/

@[expose] public section
set_option autoImplicit false

namespace Mettapedia.OSLF.NativeTypes.GeneratedLogic

open Mettapedia.GSLT.InevitableObservation

variable {X : Type*} {n : ℕ}

def Formula.mayBy (label : StepLabel) (goal : Formula n) : ℕ → Formula n
  | 0 => goal
  | k+1 => .or goal (.possibly label (mayBy label goal k))

def Formula.mustBy (label : StepLabel) (goal : Formula n) : ℕ → Formula n
  | 0 => goal
  | k+1 => .or goal (.and (.possibly label .top) (.necessarily label (mustBy label goal k)))

namespace NativeStructure

variable (S : NativeStructure X) (env : Env X n) (label : StepLabel) (goal : Formula n)

theorem sat_mayBy (k : ℕ) (s : X) :
    S.sat env (.mayBy label goal k) s ↔
      MayWithin (fun x y => S.step x label y) (S.sat env goal) k s := by
  induction k generalizing s with
  | zero => rfl
  | succ k ih => simp only [Formula.mayBy,sat,MayWithin,ih]

theorem sat_mustBy (k : ℕ) (s : X) :
    S.sat env (.mustBy label goal k) s ↔
      Within (fun x y => S.step x label y) (S.sat env goal) k s := by
  induction k generalizing s with
  | zero =>
    constructor
    · exact Within.hit
    · intro h
      cases h with | hit good => exact good
  | succ k ih =>
    constructor
    · rintro (good | ⟨⟨t,e,_⟩,all⟩)
      · exact .hit good
      · exact .progress ⟨t,e⟩ fun z m => (ih z).mp (all z m)
    · intro h
      cases h with
      | hit good => exact .inl good
      | progress enabled all =>
        obtain ⟨t,e⟩ := enabled
        exact .inr ⟨⟨t,e,True.intro⟩,fun z m => (ih z).mpr (all z m)⟩

def progressBy (k : ℕ) (s : X) : Prop × Prop :=
  (S.sat env (.mayBy label goal k) s,S.sat env (.mustBy label goal k) s)

end NativeStructure

namespace ProgressSurvey

variable {L : ProgressSurvey X} {S : NativeStructure X} {env : Env X n}
    {label : StepLabel} {goal : Formula n} {s : X} {k : ℕ}

theorem progressBy_of_settled (agree : L.Agrees S env label goal)
    (settled : L.listing.bounds.lowerObservation k s = L.listing.bounds.upperObservation k s) :
    S.progressBy env label goal k s = L.listing.bounds.lowerObservation k s := by
  rw [← L.listing.bounds.settled_iff.mp settled (L.completion agree)]
  exact Prod.ext (propext (S.sat_mayBy env label goal k s))
    (propext (S.sat_mustBy env label goal k s))

/-- Two controlled presentations may use unrelated state types,
step labels, and interpretations of their goals. -/
theorem compare_settled {Y : Type*} {m : ℕ} {R : ProgressSurvey Y}
    {T : NativeStructure Y} {env' : Env Y m} {label' : StepLabel} {goal' : Formula m} {t : Y}
    (left : L.Agrees S env label goal) (right : R.Agrees T env' label' goal')
    (hl : L.listing.bounds.lowerObservation k s = L.listing.bounds.upperObservation k s)
    (hr : R.listing.bounds.lowerObservation k t = R.listing.bounds.upperObservation k t) :
    S.progressBy env label goal k s = T.progressBy env' label' goal' k t ↔
      L.listing.bounds.lowerObservation k s = R.listing.bounds.lowerObservation k t := by
  rw [progressBy_of_settled left hl, progressBy_of_settled right hr]

end ProgressSurvey

namespace Deadline

/-- The first successful allowance. A missing finite bound is represented
by the top element, so it cannot collide with immediate success. -/
noncomputable def rank (ok : ℕ → Prop) : WithTop ℕ := by
  classical
  exact if h : ∃ k, ok k then ↑(Nat.find h) else ⊤

theorem rank_le {ok : ℕ → Prop} (up : Monotone ok) (n : ℕ) :
    rank ok ≤ ↑n ↔ ok n := by
  classical
  unfold rank
  split
  · rename_i h
    exact ⟨fun le => up (WithTop.coe_le_coe.mp le) (Nat.find_spec h),
      fun hit => WithTop.coe_le_coe.mpr (Nat.find_min' h hit)⟩
  · rename_i h
    exact iff_of_false (not_le_of_gt (WithTop.coe_lt_top n)) (fun hit => h ⟨n,hit⟩)

variable {I : Type*} (menu : Finset I) (live : menu.Nonempty)

/-- Half-open interval from the first success to the last. -/
def between (ok : I → ℕ → Prop) (n : ℕ) :=
  menu.inf' live (fun i => rank (ok i)) ≤ ↑n ∧ (↑n : WithTop ℕ) < menu.sup' live (fun i => rank (ok i))

theorem between_iff (ok : I → ℕ → Prop) (up : ∀ i, Monotone (ok i)) (k : ℕ) :
    between menu live ok k ↔ ∃ i ∈ menu, ∃ j ∈ menu, ok i k ∧ ¬ok j k := by
  rw [between,Finset.inf'_le_iff,Finset.lt_sup'_iff]
  simp only [← not_le,rank_le (up _)]
  exact ⟨fun ⟨⟨i,m,a⟩,⟨j,t,b⟩⟩ => ⟨i,m,j,t,a,b⟩,fun ⟨i,m,j,t,a,b⟩ => ⟨⟨i,m,a⟩,⟨j,t,b⟩⟩⟩

/-- Two intervals describe every distinguishing deadline, even when
each strategy has a different state space. -/
theorem separates_iff {State : I → Type*} (P : ∀ i, NativeStructure (State i))
    (env : ∀ i, Env (State i) n) (label : I → StepLabel) (goal : I → Formula n)
    (start : ∀ i, State i) (k : ℕ) :
    (∃ i ∈ menu, ∃ j ∈ menu,
      (P i).progressBy (env i) (label i) (goal i) k (start i) ≠
      (P j).progressBy (env j) (label j) (goal j) k (start j)) ↔
      between menu live (fun i t => (P i).sat (env i) (.mayBy (label i) (goal i) t) (start i)) k ∨
      between menu live (fun i t => (P i).sat (env i) (.mustBy (label i) (goal i) t) (start i)) k := by
  let may := fun i t => (P i).sat (env i) (.mayBy (label i) (goal i) t) (start i)
  let must := fun i t => (P i).sat (env i) (.mustBy (label i) (goal i) t) (start i)
  have mayUp (i : I) : Monotone (may i) := by
    intro a b le h
    exact ((P i).sat_mayBy ..).mpr ((((P i).sat_mayBy ..).mp h).mono le)
  have mustUp (i : I) : Monotone (must i) := by
    intro a b le h
    exact ((P i).sat_mustBy ..).mpr ((((P i).sat_mustBy ..).mp h).mono le)
  rw [between_iff menu live may mayUp,between_iff menu live must mustUp]
  constructor
  · rintro ⟨i,m,j,t,ne⟩
    by_contra! same
    apply ne
    exact Prod.ext (propext ⟨same.1 i m j t,same.1 j t i m⟩)
      (propext ⟨same.2 i m j t,same.2 j t i m⟩)
  · rintro (⟨i,m,j,t,a,b⟩ | ⟨i,m,j,t,a,b⟩)
    · exact ⟨i,m,j,t,fun eq => b (Eq.mp (congrArg Prod.fst eq) a)⟩
    · exact ⟨i,m,j,t,fun eq => b (Eq.mp (congrArg Prod.snd eq) a)⟩

end Deadline
end Mettapedia.OSLF.NativeTypes.GeneratedLogic
