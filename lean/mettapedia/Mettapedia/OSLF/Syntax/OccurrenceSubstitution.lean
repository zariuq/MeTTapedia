module

public import Mettapedia.OSLF.Syntax.BindingSignature

/-!
# Variable multiplicities under simultaneous substitution

The contribution of a source variable to a target variable is the
multiplicity of the former times the number of copies of the latter in
its substitution image. Lifting contributes zero for each freshly bound
variable. This calculation needs no decidable equality on sorts.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.OSLF.Binding.Occurrences

abbrev Weights {A : Type} (Γ : List A) := (s : A) → Var Γ s → ℕ

/-- Pair the entries of two vectors indexed by the variables of a context. -/
def dot {A : Type} : {Γ : List A} → Weights Γ → Weights Γ → ℕ
  | [], _, _ => 0
  | s :: _, u, v => u s .zero * v s .zero + dot (fun _ x => u _ (.succ x)) (fun _ x => v _ (.succ x))

variable {A : Type} {Γ : List A}

theorem dot_zero (v : Weights Γ) : dot (fun _ _ => 0) v = 0 := by
  induction Γ with
  | nil => rfl
  | cons _ Γ ih => simp [dot,ih]

theorem dot_zero_right (v : Weights Γ) : dot v (fun _ _ => 0) = 0 := by
  induction Γ with
  | nil => rfl
  | cons _ Γ ih => simp [dot,ih]

/-- Compare entries by position, without comparing sort names. -/
def equalWeights {A : Type} : {Γ : List A} → Weights Γ → Weights Γ → Bool
  | [], _, _ => true
  | s :: _, u, v => u s .zero == v s .zero &&
      equalWeights (fun _ x => u _ (.succ x)) (fun _ x => v _ (.succ x))

theorem equalWeights_iff (u v : Weights Γ) : equalWeights u v = true ↔ u = v := by
  induction Γ with
  | nil =>
    exact ⟨fun _ => funext fun _ => funext fun x => (nomatch x),fun _ => rfl⟩
  | cons s Γ ih =>
    rw [equalWeights,Bool.and_eq_true,beq_iff_eq,ih]
    constructor
    · rintro ⟨head,tail⟩
      funext a x
      cases x with
      | zero => exact head
      | succ y => exact congrFun (congrFun tail a) y
    · rintro rfl
      exact ⟨rfl,rfl⟩

theorem dot_add (u v w : Weights Γ) :
    dot (fun s x => u s x + v s x) w = dot u w + dot v w := by
  induction Γ with
  | nil => rfl
  | cons _ Γ ih =>
    rw [dot,dot,dot,Nat.add_mul,ih (fun _ x => u _ (.succ x)) (fun _ x => v _ (.succ x))]
    omega

variable {S : Signature} {Δ Ξ : Ctx S} {c s : S.Srt}

def profile (t : Term S Δ s) : Weights Δ := fun _ x => countVar x t

def column (σ : Sub S Δ Ξ) (x : Var Ξ c) : Weights Δ := fun _ y => countVar x (σ _ y)

theorem dot_unit (v : Weights Δ) (x : Var Δ c) :
    dot (fun _ y => if sameVar (S := S) y x then 1 else 0) v = v c x := by
  induction x with
  | zero => simp [dot,sameVar,dot_zero]
  | succ x ih =>
    simp only [dot,sameVar,Bool.false_eq_true,↓reduceIte,Nat.zero_mul,Nat.zero_add]
    exact ih _

theorem dot_unit_right (v : Weights Δ) (x : Var Δ c) :
    dot v (fun _ y => if sameVar (S := S) x y then 1 else 0) = v c x := by
  induction x with
  | zero => simp [dot,sameVar,dot_zero_right]
  | succ x ih =>
    simp only [dot,sameVar,Bool.false_eq_true,↓reduceIte,Nat.mul_zero,Nat.zero_add]
    exact ih _

theorem count_weaken (x : Var Δ c) (t : Term S Δ s) (b : S.Srt) :
    countVar (Var.succ (t := b) x) (weaken t) = countVar x t :=
  countVar_rename_of_reflect (fun _ v => .succ v) x (fun _ _ => rfl) t

/-- The newly bound variables are orthogonal to the column of any old variable. -/
theorem dot_lift (σ : Sub S Δ Ξ) (x : Var Ξ c) (bs : Ctx S) (v : Weights (bs ++ Δ)) :
    dot v (column (liftSub σ bs) (weakenVar bs x)) =
      dot (fun s y => v s (weakenVar bs y)) (column σ x) := by
  induction bs with
  | nil => rfl
  | cons b bs ih =>
    rw [dot]
    simp only [column,weakenVar,liftSub,countVar,sameVar,Bool.false_eq_true,↓reduceIte,
      Nat.mul_zero,Nat.zero_add,count_weaken]
    exact ih (fun _ y => v _ (.succ y))

mutual

/-- A row of occurrence counts multiplied by one column of the substitution. -/
theorem count_bind {Δ Ξ : Ctx S} (σ : Sub S Δ Ξ) (x : Var Ξ c) :
    ∀ {s : S.Srt} (t : Term S Δ s), countVar x (bind σ t) = dot (profile t) (column σ x)
  | _, .var y => (dot_unit (column σ x) y).symm
  | _, .op _ args => count_bindArgs σ x args

theorem count_bindArgs {Δ Ξ : Ctx S} (σ : Sub S Δ Ξ) (x : Var Ξ c) :
    ∀ {ars : List (List S.Srt × S.Srt)} (args : Args S ars Δ),
      countVarArgs x (bindArgs σ args) = dot (fun _ y => countVarArgs y args) (column σ x)
  | _, .nil => (dot_zero (column σ x)).symm
  | _, .cons (bs := bs) h t => by
    rw [bindArgs,countVarArgs,count_bind (liftSub σ bs) (weakenVar bs x) h,
        count_bindArgs σ x t,dot_lift]
    exact (dot_add (fun _ y => countVar (weakenVar bs y) h)
      (fun _ y => countVarArgs y t) (column σ x)).symm

end

theorem profile_bind {t u : Term S Δ s} (balance : profile t = profile u) (σ : Sub S Δ Ξ) :
    profile (bind σ t) = profile (bind σ u) := by
  funext _ x
  simp only [profile,count_bind,balance]

theorem profile_rename {t u : Term S Δ s} (balance : profile t = profile u) (ρ : Ren S Δ Ξ) :
    profile (rename ρ t) = profile (rename ρ u) := by
  simpa only [bind_var_eq_rename] using profile_bind balance (fun _ x => Term.var (ρ _ x))

/-- Plugging contributes one copy of the input per use of the hole. -/
theorem count_inst (x : Var Δ c) {d : S.Srt} (K : Term S (d :: Δ) s) (r : Term S Δ d) :
    countVar x (inst K r) = countVar (Var.succ x) K + holeCount K * countVar x r := by
  rw [inst,count_bind,dot,add_comm]
  exact congrArg (· + holeCount K * countVar x r)
    (dot_unit_right (fun _ y => countVar (.succ y) K) x)

theorem linear_inst (x : Var Δ c) {d : S.Srt} (K : Term S (d :: Δ) s) (one : holeCount K = 1)
    (r : Term S Δ d) : countVar x (inst K r) = countVar (Var.succ x) K + countVar x r := by
  rw [count_inst,one,one_mul]

/-- Substituting for the surrounding variables leaves the hole untouched. -/
theorem holeCount_lift (σ : Sub S Δ Ξ) (K : Term S (c :: Δ) s) :
    holeCount (bind (liftSub σ [c]) K) = holeCount K := by
  rw [holeCount,count_bind,dot]
  have zero : ∀ (a) (v : Var Δ a), countVar (Var.zero (s := c)) (weaken (σ a v)) = 0 :=
    fun _ _ => holeCount_weaken _
  simp only [profile,column,liftSub,zero,countVar,sameVar,↓reduceIte,Nat.mul_one,dot_zero_right,
    Nat.add_zero]
  rfl

/-- Expose any variable as a hole in a fresh leading slot. All other
variables remain distinguishable in the original context. -/
def expose {A : Type} : {Γ : List A} → {c : A} → Var Γ c →
    (s : A) → Var Γ s → Var (c :: Γ) s
  | _, _, .zero, _, .zero => .zero
  | _, _, .zero, _, .succ v => .succ (.succ v)
  | _, _, .succ _, _, .zero => .succ .zero
  | _, c, .succ x, s, .succ v => liftRen (fun _ y => .succ y) [c] s (expose x s v)

theorem expose_self (x : Var Δ c) : expose x c x = .zero := by
  induction x with
  | zero => rfl
  | succ x ih => simp only [expose,ih,liftRen]

theorem same_expose (x : Var Δ c) :
    ∀ a (v : Var Δ a), sameVar (S := S) (expose x c x) (expose x a v) = sameVar (S := S) x v := by
  induction x with
  | zero => intro a v; cases v <;> rfl
  | succ x ih =>
    intro a v
    rw [expose_self]
    cases v with
    | zero => rfl
    | succ y =>
      have h := ih _ y
      rw [expose_self] at h
      rw [expose,sameVar,← h]
      cases expose x a y <;> rfl

theorem count_as_hole (x : Var Δ c) (t : Term S Δ s) :
    holeCount (rename (expose x) t) = countVar x t := by
  simpa only [holeCount,expose_self] using countVar_rename_of_reflect (expose x) x (same_expose x) t

end Mettapedia.OSLF.Binding.Occurrences
