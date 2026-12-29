module

public import Mettapedia.OSLF.Syntax.SortedConstructorConstruction

/-!
# Sharpness of the uniform height bound

The free unary signature has one term of each positive height. A cyclic
algebra with m+1 states observes the number of unary nodes modulo m+1.
For the last state in the cycle, k distinct terms require height at least
(m+1) times k. This matches the general bound for every positive number
of states and every threshold.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.OSLF.SortedConstructors.Sampling

universe u v w

variable {S : Signature.{u,v}} {A : Algebra.{u,v,w} S} {k j : ℕ}

namespace Cycle

abbrev signature : Signature where
  Srt := Unit
  Constructor := Bool
  arity
    | false => 0
    | true => 1
  input _ _ := ()
  output _ := ()

abbrev Tree := Term signature ()

def zero : Tree := .node false (fun i => Fin.elim0 i)

def step (t : Tree) : Tree := .node true (fun _ => t)

def term : ℕ → Tree
  | 0 => zero
  | n+1 => step (term n)

def count : {s : signature.Srt} → Term signature s → ℕ
  | _,.node false _ => 0
  | _,.node true a => count (a 0) + 1

@[simp] theorem count_term (n : ℕ) : count (term n) = n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change count (term n) + 1 = _
    rw [ih]

@[simp] theorem term_count (t : Tree) : term (count t) = t := by
  apply Term.rec (motive := fun _ x => term (count x) = x) (t := t)
  intro c a ih
  cases c with
  | false =>
    exact congrArg (Term.node (signature := signature) false) (funext fun i => Fin.elim0 i)
  | true =>
    apply congrArg (Term.node (signature := signature) true)
    funext i
    obtain rfl : i = 0 := Fin.eq_zero i
    exact ih 0

theorem term_injective : Function.Injective term := Function.LeftInverse.injective count_term

theorem count_injective : Function.Injective (count (s := ())) :=
  Function.LeftInverse.injective term_count

theorem infinite : Infinite Tree := Infinite.of_injective term term_injective

theorem shallow_iff {d : ℕ} {t : Tree} : Shallow d t ↔ count t < d := by
  revert d
  apply Term.rec (motive := fun _ x => ∀ n, Shallow n x ↔ count x < n) (t := t)
  intro c a ih d
  cases d with
  | zero => simp [Shallow]
  | succ d =>
    cases c with
    | false => exact ⟨fun _ => Nat.zero_lt_succ _,fun _ i => Fin.elim0 i⟩
    | true =>
      constructor
      · intro h
        exact Nat.succ_lt_succ ((ih 0 d).mp (h 0))
      · intro h i
        obtain rfl : i = 0 := Fin.eq_zero i
        exact (ih 0 d).mpr (Nat.lt_of_succ_lt_succ h)

abbrev algebra (m : ℕ) : Algebra signature where
  Carrier _ := Fin (m+1)
  operation
    | false,_ => 0
    | true,a => ⟨((a 0).val + 1) % (m+1), Nat.mod_lt _ (Nat.succ_pos _)⟩

theorem evaluate (m : ℕ) (t : Tree) :
    ((algebra m).evaluate t).val = count t % (m+1) := by
  apply Term.rec (motive := fun _ x => ((algebra m).evaluate x).val = count x % (m+1)) (t := t)
  intro c a ih
  cases c with
  | false => exact (Nat.zero_mod _).symm
  | true =>
    change (((algebra m).evaluate (a 0)).val + 1) % (m+1) =
      (count (a 0) + 1) % (m+1)
    rw [ih 0,Nat.mod_add_mod]

theorem budget (m k : ℕ) : capacity (algebra m) k = (m+1) * k := by
  simp [capacity,Key,algebra,signature,Fintype.card_sigma]

def Last (m : ℕ) (t : Tree) := (algebra m).evaluate t = Fin.last m

theorem state_test (m : ℕ) : Invariant (algebra m) (Last m) :=
  fun x y h => by unfold Last; rw [h]

theorem last_iff {m : ℕ} {t : Tree} : Last m t ↔ count t % (m+1) = m := by
  rw [Last,Fin.ext_iff,evaluate]; rfl

def witness (m : ℕ) : ℕ ↪ Tree where
  toFun i := term (m + (m+1)*i)
  inj' _ _ h := Nat.eq_of_mul_eq_mul_left (Nat.succ_pos _)
    (Nat.add_left_cancel (term_injective h))

theorem witness_last (m i : ℕ) : Last m (witness m i) := by
  rw [last_iff]
  change count (term _) % _ = _
  rw [count_term,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt (Nat.lt_succ_self _)]

theorem enough (m k : ℕ) : AtLeast k (Last m) := by
  refine ⟨(Finset.range k).map (witness m),by simp,?_⟩
  intro t h
  obtain ⟨i,_,rfl⟩ := Finset.mem_map.mp h
  exact witness_last _ _

theorem cutoff_necessary {m d : ℕ}
    (h : AtLeast k (fun t => Shallow d t ∧ Last m t)) : (m+1)*k ≤ d := by
  obtain ⟨ws,size,good⟩ := h
  have bound : ws.card ≤ (Finset.range (d/(m+1))).card := by
    refine Finset.card_le_card_of_injOn (fun t => count t / (m+1)) ?_ ?_
    · intro t h
      obtain ⟨shallow,last⟩ := good t h
      have ht := shallow_iff.mp shallow
      have eq := Nat.mod_add_div (count t) (m+1)
      rw [last_iff.mp last] at eq
      apply Finset.mem_range.mpr
      change count t / (m+1) < d / (m+1)
      apply (Nat.le_div_iff_mul_le (Nat.succ_pos m)).mpr
      rw [Nat.mul_comm,Nat.mul_succ,Nat.succ_eq_add_one]
      omega
    · intro t ht u hu eq
      apply count_injective
      change count t / (m+1) = count u / (m+1) at eq
      have a := Nat.mod_add_div (count t) (m+1)
      have b := Nat.mod_add_div (count u) (m+1)
      rw [last_iff.mp (good t ht).2,eq] at a
      rw [last_iff.mp (good u hu).2] at b
      exact a.symm.trans b
  rw [Finset.card_range] at bound
  rw [Nat.mul_comm]
  exact (Nat.le_div_iff_mul_le (Nat.succ_pos _)).mp (size.trans bound)

theorem exact_cutoff (m : ℕ) (positive : 0 < k) (d : ℕ) :
    AtLeast k (fun t => Shallow d t ∧ Last m t) ↔ capacity (algebra m) k ≤ d := by
  rw [budget]
  refine ⟨cutoff_necessary,fun h => ?_⟩
  have ws := (height_cutoff positive (state_test m) le_rfl).mp (enough m k)
  obtain ⟨ws,size,good⟩ := ws
  refine ⟨ws,size,?_⟩
  intro t ht
  obtain ⟨height,last⟩ := good t ht
  rw [budget] at height
  exact ⟨shallow_iff.mpr ((shallow_iff.mp height).trans_le h),last⟩

/-- Equality to an unretained tree looks past the value of the algebra. -/
theorem arbitrary_fails (m k : ℕ) :
    ∃ P : Tree → Prop, (∃ t, P t) ∧ ¬ Invariant (algebra m) P ∧
      ∀ t, Kept (build (algebra m) k) t → ¬ P t := by
  let i := (m+1)*k
  refine ⟨fun t => t = term i,⟨_,rfl⟩,?_,?_⟩
  · intro inv
    have same : (algebra m).evaluate (term i) = (algebra m).evaluate (term (i + (m+1))) := by
      rw [Fin.ext_iff,evaluate,evaluate,count_term,count_term,Nat.add_mod_right]
    have eq := term_injective ((inv _ _ same).mp rfl)
    omega
  · rintro t keep rfl
    have height := (construction (A := algebra m) (k := k)).2.2.2 _ _ keep
    rw [budget,shallow_iff,count_term] at height
    exact Nat.lt_irrefl _ height

theorem over_cap {T : Table (algebra j)} (valid : Valid T) (bounded : Bounded T k) :
    AtLeast (k+1) (Last j) ∧ ¬ AtLeast (k+1) (fun t => Kept T t ∧ Last j t) := by
  refine ⟨enough _ _,fun h => ?_⟩
  have impossible := (bucket_threshold (b := Fin.last j) valid).mp h
  exact Nat.not_succ_le_self _ (impossible.trans (bounded _))

theorem incomplete (m : ℕ) (positive : 0 < k) :
    ∃ T : Table (algebra m), Valid T ∧ Bounded T k ∧ ¬ Closed T k ∧
      (∃ t, Last m t) ∧ ¬ ∃ t, Kept T t ∧ Last m t := by
  let T : Table (algebra m) := fun _ => ∅
  have valid : Valid T := by simp [T,Valid]
  have no : ¬ ∃ t, Kept T t ∧ Last m t := by simp [T,Kept]
  have yes : ∃ t, Last m t := ⟨_,witness_last m 0⟩
  exact ⟨T,valid,by simp [T,Bounded],fun h =>
    no ((valid.exists_iff h positive (state_test m)).mp yes),yes,no⟩

end Cycle

end Mettapedia.OSLF.SortedConstructors.Sampling

