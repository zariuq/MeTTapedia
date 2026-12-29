module

public import Mathlib.Data.Finset.Lattice.Fold
public import Mathlib.Data.Fintype.Basic

/-!
# When a small controller loses nothing by taking over

A state is an information state: for example a list of the possible
worlds with their multiplicities. The controller sees only its visible
label and a memory of its own. Each alternative next information state
occurs once per branch. Rewards are joint masses, so a branch of twice
the weight contributes twice the reward, not a second normalization.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.CognitiveArchitecture.SmallController

variable {O M : Type} {S A : O → Type}

structure Problem {O : Type} (S A : O → Type) where
  reward : (x : Sigma S) → A x.1 → ℤ
  next : (x : Sigma S) → A x.1 → List (Sigma S)

/-- The update can use the next observation but not the hidden state. -/
abbrev Policy {O : Type} (A : O → Type) (M : Type) :=
  ℕ → M → (o : O) → A o × (O → M)

def total {X : Type} (f : X → ℤ) : List X → ℤ
  | [] => 0
  | x :: xs => f x + total f xs

variable (p : Problem S A) (π : Policy A M)

def run : ℕ → M → Sigma S → ℤ
  | 0, _, _ => 0
  | n+1, m, x =>
    let cmd := π n m x.1
    p.reward x cmd.1 + total (fun y => run n (cmd.2 y.1) y) (p.next x cmd.1)

variable [∀ o, Fintype (A o)] [∀ o, Nonempty (A o)]

def best : ℕ → Sigma S → ℤ
  | 0, _ => 0
  | n+1, x => Finset.univ.sup' Finset.univ_nonempty
      (fun a : A x.1 => p.reward x a + total (best n) (p.next x a))

def score (n : ℕ) (x : Sigma S) (a : A x.1) :=
  p.reward x a + total (best p n) (p.next x a)

theorem upper (n : ℕ) (x : Sigma S) (a : A x.1) : score p n x a ≤ best p (n+1) x :=
  Finset.le_sup' (score p n x) (Finset.mem_univ a)

theorem attains (n : ℕ) (x : Sigma S) : ∃ a : A x.1, best p (n+1) x = score p n x a := by
  obtain ⟨a,_,h⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty (score p n x)
  exact ⟨a,h⟩

/-- At each visited cell charge only the choice now, not a mistake
made later. Both alternatives are compared using optimal continuations. -/
def loss : ℕ → M → Sigma S → ℤ
  | 0, _, _ => 0
  | n+1, m, x =>
    let cmd := π n m x.1
    best p (n+1) x - score p n x cmd.1 +
      total (fun y => loss n (cmd.2 y.1) y) (p.next x cmd.1)

theorem loss_eq (n : ℕ) (m : M) (x : Sigma S) :
    loss p π n m x = best p n x - run p π n m x := by
  induction n generalizing m x with
  | zero => rfl
  | succ n ih =>
    let cmd := π n m x.1
    have tail (ys : List (Sigma S)) :
        total (fun y => loss p π n (cmd.2 y.1) y) ys =
        total (best p n) ys - total (fun y => run p π n (cmd.2 y.1) y) ys := by
      induction ys with
      | nil => rfl
      | cons y ys rest => rw [total,rest,ih,total,total]; omega
    rw [loss,run]
    dsimp only [score]
    dsimp only [cmd] at tail
    rw [tail]
    omega

private theorem sum_bound {X : Type} {f g : X → ℤ} (h : ∀ x, f x ≤ g x)
    (xs : List X) : total f xs ≤ total g xs ∧
      (total f xs = total g xs ↔ ∀ x ∈ xs, f x = g x) := by
  induction xs with
  | nil => simp [total]
  | cons x xs ih =>
    have := h x
    simp only [total,List.forall_mem_cons,← ih.2]
    omega

theorem bounded (n : ℕ) (m : M) (x : Sigma S) : run p π n m x ≤ best p n x := by
  induction n generalizing m x with
  | zero => exact le_rfl
  | succ n ih =>
    let cmd := π n m x.1
    apply le_trans _ (upper p n x cmd.1)
    exact Int.add_le_add_left (sum_bound (fun y => ih (cmd.2 y.1) y) (p.next x cmd.1)).1 _

/-- No positive-mass mistake is cancelled by a success elsewhere.
Nothing is imposed on branches not reached by this choice. -/
theorem step_iff (n : ℕ) (m : M) (x : Sigma S) :
    let cmd := π n m x.1
    run p π (n+1) m x = best p (n+1) x ↔
      score p n x cmd.1 = best p (n+1) x ∧
        ∀ y ∈ p.next x cmd.1, run p π n (cmd.2 y.1) y = best p n y := by
  intro cmd
  have sums := sum_bound (fun y => bounded p π n (cmd.2 y.1) y) (p.next x cmd.1)
  have bound := upper p n x cmd.1
  rw [← sums.2]
  change p.reward x cmd.1 +
    total (fun y => run p π n (cmd.2 y.1) y) (p.next x cmd.1) = _ ↔ _
  unfold score at *
  omega

/-- At each memory and visible label the controller must be able to
choose one common optimal action AND one common update per next label.
The invariant need not include all states sharing that label. -/
def Closed (M : Type) (I : ℕ → M → Sigma S → Prop) : Prop :=
  ∀ n m o, ∃ cmd : A o × (O → M), ∀ s : S o, I (n+1) m ⟨o,s⟩ →
    score p n ⟨o,s⟩ cmd.1 = best p (n+1) ⟨o,s⟩ ∧
      ∀ y ∈ p.next ⟨o,s⟩ cmd.1, I n (cmd.2 y.1) y

/-- Synthesis criterion for any set of starting information states.
The local obligations mention no policy and no delegated total. -/
theorem sufficient_iff (start : Sigma S → Prop) (horizon : ℕ) (init : M) :
    (∃ policy : Policy A M, ∀ x, start x →
        run p policy horizon init x = best p horizon x) ↔
    ∃ I, Closed p M I ∧ ∀ x, start x → I horizon init x := by
  constructor
  · rintro ⟨policy,good⟩
    refine ⟨fun n m x => run p policy n m x = best p n x, ?_,good⟩
    exact fun n m o => ⟨policy n m o, fun s => (step_iff p policy n m ⟨o,s⟩).mp⟩
  rintro ⟨I,closed,initial⟩
  let policy : Policy A M := fun n m o => (closed n m o).choose
  have sound (n : ℕ) (m : M) (x : Sigma S) (hx : I n m x) :
      run p policy n m x = best p n x := by
    induction n generalizing m x with
    | zero => rfl
    | succ n ih =>
      obtain ⟨o,s⟩ := x
      obtain ⟨head,children⟩ := (closed n m o).choose_spec s hx
      exact (step_iff p policy n m ⟨o,s⟩).mpr ⟨head,fun y hy => ih _ y (children y hy)⟩
  exact ⟨policy,fun x hx => sound _ _ x (initial x hx)⟩

def informed (pick : ℕ → (x : Sigma S) → A x.1) : ℕ → Sigma S → ℤ
  | 0, _ => 0
  | n+1, x =>
    p.reward x (pick n x) + total (informed pick n) (p.next x (pick n x))

/-- The upper bound is attained by a single strategy with access to
the full information state, simultaneously for every horizon. -/
theorem achievable :
    ∃ pick, ∀ n x, informed p pick n x = best p n x := by
  let pick := fun n x => (attains p n x).choose
  refine ⟨pick,?_⟩
  intro n
  induction n with
  | zero => intro x; rfl
  | succ n ih =>
    intro x
    rw [informed, funext ih]
    exact (attains p n x).choose_spec.symm

namespace Recall

variable {X : Type} [DecidableEq X] [Fintype X] [Nonempty X]

/-- At first the material is visible. At the second decision only
the generic observation remains. No first action changes the task. -/
def inspect (X : Type) [DecidableEq X] :
    Problem (O := Option X) (fun _ => X) (fun _ => X) where
  reward x a := if x.1.isSome then 0 else if a = x.2 then 1 else 0
  next x _ := if x.1.isSome then [⟨none,x.2⟩] else []

def start (x : X) : Sigma (fun _ : Option X => X) := ⟨some x,x⟩

theorem optimum (x : X) : best (inspect X) 2 (start x) = 1 := by
  let y : Sigma (fun _ : Option X => X) := ⟨none,x⟩
  have final : best (inspect X) 1 y = 1 := by
    have low := upper (inspect X) 0 y x
    obtain ⟨a,eq⟩ := attains (inspect X) 0 y
    rw [eq] at low ⊢
    simp [score,y,inspect,total] at low ⊢
    split at low <;> simp_all
  obtain ⟨a,h⟩ := attains (inspect X) 1 (start x)
  rw [h]
  change 0 + (best (inspect X) 1 y + 0) = 1
  simp [final]

/-- A sharp memory lower bound with a matching construction. The
first and second decisions separately have simple optimal answers. -/
theorem memory_iff (init : M) :
    (∃ policy : Policy (fun _ : Option X => X) M,
      ∀ x, run (inspect X) policy 2 init (start x) = best (inspect X) 2 (start x)) ↔
      ∃ encode : X → M, ∃ decode : M → X, Function.LeftInverse decode encode := by
  have computes (policy : Policy (fun _ : Option X => X) M) (x : X) :
      run (inspect X) policy 2 init (start x) = best (inspect X) 2 (start x) ↔
      (policy 0 ((policy 1 init (some x)).2 none) none).1 = x := by
    rw [optimum]
    simp [run,inspect,start,total]
  constructor
  · rintro ⟨policy,good⟩
    exact ⟨fun x => (policy 1 init (some x)).2 none,
      fun m => (policy 0 m none).1,fun x => (computes policy x).mp (good x)⟩
  rintro ⟨encode,decode,exactly⟩
  let act : Policy (fun _ : Option X => X) M :=
    fun _ m o => (decode m,fun _ => o.elim m encode)
  exact ⟨act, fun x => (computes act x).mpr (exactly x)⟩

theorem bit :
    (∃ p : Policy (fun _ : Option Bool => Bool) Bool,
      ∀ x, run (inspect Bool) p 2 false (start x) = best (inspect Bool) 2 (start x)) ∧
    ¬ (∃ p : Policy (fun _ : Option Bool => Bool) Unit,
      ∀ x, run (inspect Bool) p 2 () (start x) = best (inspect Bool) 2 (start x)) := by
  rw [memory_iff,memory_iff]
  refine ⟨⟨id,id,fun _ => rfl⟩,?_⟩
  rintro ⟨e,_,h⟩
  exact Bool.false_ne_true (h.injective (Subsingleton.elim (e false) (e true)))

end Recall

end Mettapedia.CognitiveArchitecture.SmallController
