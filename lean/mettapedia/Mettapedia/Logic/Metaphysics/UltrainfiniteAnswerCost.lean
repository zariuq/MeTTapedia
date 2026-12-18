module

public import Mettapedia.Logic.Metaphysics.AnswerMessages
public import Mettapedia.Logic.Metaphysics.UltrainfiniteJointObservation

/-!
# One bit per deadline, but no finite message for every deadline

A claim names a parity and a deadline for the first signal. Each claim
is decidable by a finite prefix. Abstention makes no claim. The two
parities give two chains of answer profiles; both accumulate at silence.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Logic.Metaphysics.Ultrainfinite.DisjunctiveReports.Messages.Late

open Mettapedia.Logic.TheoryModel DisjunctiveAnswers CommitmentFrontier
open JointObservation (Tape first unique_first silent side limit_silent leaves_silence)
open Set

abbrev Claim := Option (Bool × ℕ)

def accepts (t : Tape) : Claim → Prop
  | none => True
  | some (odd,n) => ∃ i < n, first i t ∧ i % 2 = odd.toNat

def blind (_ : Tape) := silent

theorem checked (a : Claim) : IsClopen {t | accepts t a} := by
  classical
  rcases a with _|⟨p,n⟩
  · simp [accepts,isClopen_univ]
  let U := {t | accepts t (some (p,n))}
  apply (continuous_boolIndicator_iff_isClopen U).mp
  apply continuous_of_depth (n := n)
  intro x y he
  rw [Bool.eq_iff_iff,← U.mem_iff_boolIndicator,← U.mem_iff_boolIndicator]
  have move {v w : Tape} (eq : depth n v = depth n w) : v ∈ U → w ∈ U := by
    rintro ⟨i,lt,⟨b,early⟩,parity⟩
    have e := depth_eq_depth_iff.mp eq
    exact ⟨i,lt,⟨(e i lt).symm.trans b,fun j l =>
      (e j (l.trans lt)).symm.trans (early j l)⟩,parity⟩
  exact ⟨move he,move he.symm⟩

theorem bottom (y : Tape) : profile accepts silent ⊆ profile accepts y := by
  rintro (_|⟨b,n⟩) h
  · exact h
  obtain ⟨i,_,past,_⟩ := h
  exact (Bool.false_ne_true past.1).elim

theorem earlier {x y : Tape} {i j : ℕ} (a : first i x) (b : first j y)
    (le : i ≤ j) (parity : i%2 = j%2) : profile accepts y ⊆ profile accepts x := by
  rintro (_|⟨p,n⟩) h
  · exact h
  obtain ⟨k,lt,hit,yes⟩ := h
  obtain rfl := unique_first b hit
  exact ⟨i,lt_of_le_of_lt le lt,a,parity.trans yes⟩

/-- An abstract labelling, not a sensor for the future. -/
noncomputable def ideal (x : Tape) : Bits 1 := fun _ => (side true).boolIndicator x

theorem parity {x : Tape} {i : ℕ} (hit : first i x) :
    ideal x 0 = true ↔ i%2 = 1 := by
  change (side true).boolIndicator x = true ↔ _
  rw [← Set.mem_iff_boolIndicator]
  refine ⟨?_,fun h => ⟨i,hit,h⟩⟩
  rintro ⟨j,h,e⟩
  rwa [unique_first hit h]

theorem one_bit : separates blind accepts ideal := by
  intro x y _ eq
  by_cases hx : x = silent
  · subst x; exact Or.inl (bottom _)
  by_cases hy : y = silent
  · subst y; exact Or.inr (bottom _)
  have pulse (t : Tape) (ht : t ≠ silent) : ∃ i, first i t := by
    rcases leaves_silence ht with ⟨i,h,_⟩|⟨i,h,_⟩ <;> exact ⟨i,h⟩
  obtain ⟨i,hi⟩ := pulse x hx
  obtain ⟨j,hj⟩ := pulse y hy
  have same : i%2 = 1 ↔ j%2 = 1 := by rw [← parity hi,← parity hj,eq]
  have pe : i % 2 = j % 2 := by omega
  rcases le_total i j with le|le
  · exact Or.inr (earlier hi hj le pe)
  exact Or.inl (earlier hj hi le pe.symm)

/-- In particular, any fixed finite vocabulary of these claims has
a continuous single-bit publisher. -/
theorem finite_stage {A : Type*} [Finite A] [Nonempty A] (request : A → Claim) :
    ∃ send : Tape → Bits 1, Continuous send ∧
      robust (publish blind send) (fun w a => accepts w (request a)) := by
  apply (capacity (m := blind) continuous_const (fun a => checked (request a))).mpr
  apply necessary (send := ideal)
  intro x y hx eq
  exact (one_bit x y hx eq).imp
    (fun le _ h => le h) (fun le _ h => le h)

theorem apart {x y : Tape} {i j : ℕ} (a : first i x) (b : first j y)
    (diff : i%2 ≠ j%2) : ¬ profile accepts x ⊆ profile accepts y := by
  let p := decide (i%2 = 1)
  have he : i%2 = p.toNat := by
    rcases Nat.mod_two_eq_zero_or_one i with h|h <;> simp [p,h]
  intro le
  have yes : some (p,i+1) ∈ profile accepts x := ⟨i,by omega,a,he⟩
  obtain ⟨k,_,hit,par⟩ := le yes
  obtain rfl := unique_first b hit
  exact diff (he.trans par.symm)

/-- Both kinds of late signal must share the message at silence for
some sufficiently late arrivals, regardless of the finite alphabet. -/
theorem no_continuous_separator {C : Type*} [TopologicalSpace C] [DiscreteTopology C]
    (send : Tape → C) (hc : Continuous send) :
    ∃ x y, send x = send y ∧
      ¬ (profile accepts x ⊆ profile accepts y ∨ profile accepts y ⊆ profile accepts x) := by
  have witness (b : Bool) : ∃ t, send t = send silent ∧ t ∈ side b :=
    mem_closure_iff.mp (limit_silent b) (send ⁻¹' {send silent})
      ((isOpen_discrete _).preimage hc) rfl
  obtain ⟨x,hx,i,a,left⟩ := witness false
  obtain ⟨y,hy,j,b,right⟩ := witness true
  have ne : i%2 ≠ j%2 := by rw [left,right]; decide
  exact ⟨x,y,hx.trans hy.symm,fun h => h.elim (apart a b ne) (apart b a ne.symm)⟩

theorem no_uniform_message (d : ℕ) :
    fits blind accepts 1 ∧ ¬ ∃ send : Tape → Bits d, Continuous send ∧
      robust (publish blind send) accepts := by
  refine ⟨necessary one_bit,?_⟩
  rintro ⟨send,hc,works⟩
  obtain ⟨x,y,same,notNested⟩ := no_continuous_separator send hc
  exact notNested (((publish_iff continuous_const checked hc).mp works) x y rfl same)

/-- Report only whether an odd first signal has been seen by this
deadline. The bit can change at most once. -/
noncomputable def flag (x : Tape) (n : ℕ) :=
  {t | accepts t (some (true,n))}.boolIndicator x

theorem flag_true {x : Tape} {n : ℕ} : flag x n = true ↔ accepts x (some (true,n)) :=
  (Set.mem_iff_boolIndicator _ _).symm

theorem persists {x : Tape} {i j : ℕ} (le : i ≤ j) (yes : flag x i = true) :
    flag x j = true := by
  obtain ⟨k,lt,h,e⟩ := flag_true.mp yes
  exact flag_true.mpr ⟨k,lt_of_lt_of_le lt le,h,e⟩

theorem flag_continuous : Continuous flag :=
  continuous_pi fun _ => (continuous_boolIndicator_iff_isClopen _).mpr (checked _)

theorem ideal_true (x : Tape) : ideal x 0 = true ↔ ∃ n, flag x n = true := by
  rw [ideal,← Set.mem_iff_boolIndicator]
  constructor
  · rintro ⟨i,h,yes⟩
    exact ⟨i+1,flag_true.mpr ⟨i,Nat.lt_succ_self _,h,yes⟩⟩
  rintro ⟨n,here⟩
  obtain ⟨i,_,h,yes⟩ := flag_true.mp here
  exact ⟨i,h,yes⟩

theorem progressive : robust flag accepts := by
  apply (robust_iff flag_continuous checked).mpr
  intro x y hy z hz
  have eq := (show flag y = flag x from hy).trans (show flag z = flag x from hz).symm
  apply one_bit y z rfl
  funext i
  fin_cases i
  change ideal y 0 = ideal z 0
  rw [Bool.eq_iff_iff,ideal_true,ideal_true,eq]

end Mettapedia.Logic.Metaphysics.Ultrainfinite.DisjunctiveReports.Messages.Late
