module

public import Mettapedia.Coalgebra.ExhaustibleStream

/-!
# The observable laws of independent withdrawals

A machine may use arbitrary private state. Testing a key asks whether
a withdrawal would find a copy. We characterize when its observable
state has a unique representation by extended counts with pointwise
decrement. Literal commutation of updates suffices together with the
one-step tests, but need not hold on unobserved state.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Coalgebra.WithdrawalMachine

open StreamFinality ExhaustibleStream

variable {W I : Type*} [DecidableEq I] (has : W → I → Bool) (withdraw : I → W → W)

abbrev probe (i : I) : Coalgebra Bool where
  Carrier := W
  observe w := has w i
  next := withdraw i

def durable := ∀ i, persistent (probe has withdraw i)

def localRead := ∀ x i j, i ≠ j → has (withdraw j x) i = has x i

def independent :=
  ∀ x i j, i ≠ j → ∀ n,
    unfold (probe has withdraw i) (withdraw j x) n = unfold (probe has withdraw i) x n

def pay (j : I) (z : I → ℕ∞) := Function.update z j (z j - 1)

def represents (f : W → I → ℕ∞) :=
  (∀ x i, test (f x i) 0 = has x i) ∧
  (∀ j x, f (withdraw j x) = pay j (f x))

variable {has withdraw} {f : W → I → ℕ∞}

def represents.atKey (h : represents has withdraw f) (i : I) :
    Hom (probe has withdraw i) stock where
  toFun x := f x i
  observe_preserved x := h.1 x i
  next_preserved x := by
    change f x i - 1 = f (withdraw i x) i
    rw [h.2,pay,Function.update_self]

theorem represents.measured (h : represents has withdraw f) (x : W) (i : I) (n : ℕ) :
    test (f x i) n = unfold (probe has withdraw i) x n := by
  let probeMap := h.atKey i
  exact (stock_unfold (f x i) n).symm.trans
    (congrFun (congrFun (hom_to_stream_eq_unfold _ (probeMap.comp (unfoldHom stock))) x) n)

theorem necessary (h : represents has withdraw f) : durable has withdraw ∧ independent has withdraw := by
  refine ⟨fun i => (final_iff _).mp ⟨h.atKey i⟩,?_⟩
  intro x i j diff n
  rw [← h.measured,← h.measured,h.2,pay,Function.update_of_ne diff]

variable (has withdraw)

noncomputable def inventory (h : durable has withdraw) (x : W) (i : I) :=
  count (probe has withdraw i) (h i) x

theorem sufficient (h : durable has withdraw) (apart : independent has withdraw) :
    represents has withdraw (inventory has withdraw h) := by
  refine ⟨fun x i => exposes _ (h i) x 0,?_⟩
  intro j x
  funext i
  by_cases same : i = j
  · subst i
    rw [pay,Function.update_self]
    exact ((interpret _ (h j)).next_preserved x).symm
  rw [pay,Function.update_of_ne same]
  apply test_ext
  intro n
  exact (exposes _ (h i) (withdraw j x) n).trans
    ((apart x i j same n).trans (exposes _ (h i) x n).symm)

theorem final_iff :
    (∃! f, represents has withdraw f) ↔ durable has withdraw ∧ independent has withdraw := by
  constructor
  · rintro ⟨_,h,_⟩
    exact necessary h
  rintro ⟨h,away⟩
  refine ⟨inventory has withdraw h,sufficient has withdraw h away,?_⟩
  intro f ok
  funext x i
  exact ExhaustibleStream.unique _ (h i) (ok.atKey i) x

omit [DecidableEq I] in
theorem independent_of_commute (now : localRead has withdraw)
    (commute : ∀ i j, Function.Commute (withdraw i) (withdraw j)) :
    independent has withdraw := by
  intro x i j ne n
  induction n generalizing x with
  | zero => exact now x i j ne
  | succ k ih =>
    change unfold (probe has withdraw i) (withdraw i (withdraw j x)) k =
      unfold (probe has withdraw i) (withdraw i x) k
    rw [commute i j x,ih]

def after : List I → W → W
  | [], x => x
  | i :: rest, x => after rest (withdraw i x)

omit [DecidableEq I] in
theorem repeated (x : W) (i : I) (n : ℕ) :
    has (after withdraw (List.replicate n i) x) i = unfold (probe has withdraw i) x n := by
  induction n generalizing x with
  | zero => rfl
  | succ k ih => exact ih _

theorem future_iff (h : represents has withdraw f) (x y : W) :
    f x = f y ↔ ∀ w i, has (after withdraw w x) i = has (after withdraw w y) i := by
  constructor
  · intro same w i
    induction w generalizing x y with
    | nil => exact (h.1 x i).symm.trans ((congrArg (fun z => test (z i) 0) same).trans (h.1 y i))
    | cons j w ih =>
      apply ih (withdraw j x) (withdraw j y)
      rw [h.2,h.2,same]
  intro all
  funext i
  apply test_ext
  intro n
  rw [h.measured,h.measured,← repeated,← repeated,all]

namespace Controls

def available (p : ℕ × ℕ) (i : Bool) := decide (0 < if i then p.1 else p.2)

/-- Withdrawing from the second stock also removes all but one
    copy of the first. Its current presence never changes. -/
def linked : Bool → ℕ × ℕ → ℕ × ℕ
  | true, (x,y) => (x-1,y)
  | false, (x,y) => (min x 1,y-1)

theorem local_passes :
    durable available linked ∧ localRead available linked := by
  constructor
  · intro i x empty
    change available (linked i x) i = false
    change available x i = false at empty
    cases i <;> simp [available,linked] at empty ⊢ <;> omega
  rintro ⟨x,y⟩ (_|_) (_|_) ne <;> first | contradiction | simp [available,linked]

theorem future_fails : ¬ independent available linked := by
  intro h
  have wrong := h (2,1) true false (by decide) 1
  cases wrong

theorem no_counter : ¬ ∃ f, represents available linked f :=
  fun ⟨_,h⟩ => future_fails (necessary h).2

/-- Recording the last key is irrelevant to the chosen observer. -/
abbrev Logged := (Bool → ℕ∞) × Bool
def readable (s : Logged) (i : Bool) := test (s.1 i) 0
def logged (i : Bool) (s : Logged) : Logged := (pay i s.1,i)

theorem projection : represents readable logged Prod.fst := ⟨fun _ _ => rfl,fun _ _ => rfl⟩

theorem private_order :
    ¬ Function.Commute (logged true) (logged false) ∧
    ∀ x w i,
      readable (after logged w (logged true (logged false x))) i =
      readable (after logged w (logged false (logged true x))) i := by
  constructor
  · intro order
    exact (by decide : true ≠ false) (congrArg Prod.snd (order (fun _ => 1,true)))
  intro x
  apply (future_iff _ _ projection _ _).mp
  change pay true (pay false x.1) = pay false (pay true x.1)
  funext i
  cases i <;> simp [pay]

theorem next_witness :
    readable (logged true (fun _ => 1,false)) true = false ∧
    readable (logged true (fun _ => ⊤,false)) true = true := by
  simp only [readable,logged,pay,Function.update_self,test_next]
  exact ⟨by decide,test_top _⟩

end Controls

end Mettapedia.Coalgebra.WithdrawalMachine
