module

public import Mettapedia.Computability.FiniteOrbitColouring
public import Mathlib.Data.Nat.Sqrt

/-!
# State cost of distinguishing a unary length from its square

A device reads one token per occurrence and is told when to stop.
For all 2 ≤ n ≤ m the final report at n must differ from that at n².
Neither elapsed time nor a second pass is available to the decoder.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Computability.SquareExperiments

open FiniteIteration

variable {T : Type*}

def Separates (m : ℕ) (f : ℕ → T) : Prop :=
  ∀ n, 1 < n → n ≤ m → f n ≠ f (n * n)

theorem multiple {a d m : ℕ} (hm : 2 ≤ m) (pos : 0 < d) (fits : a + d ≤ m+1)
    (small : d ≤ m) :
    ∃ n, 1 < n ∧ n ≤ m ∧ a ≤ n ∧ d ∣ n := by
  refine ⟨m - m % d,?_,by omega,?_,?_⟩
  · by_cases one : d = 1
    · simp [one]; omega
    have eql : m % d + d ≤ m := by
      have lower := Nat.mul_le_mul_left d ((Nat.le_div_iff_mul_le pos).mpr
        (by simpa only [Nat.one_mul] using small) : 1 ≤ m / d)
      rw [Nat.mul_one] at lower
      have := Nat.mod_add_div m d
      omega
    omega
  · have := Nat.mod_lt m pos
    omega
  · exact Nat.dvd_sub_mod m

/-- No one finite machine distinguishes every count from its square.
More sharply, with at most m+1 states, escaping a collision through m
requires a full cycle and no transient. -/
theorem rigidity {p : Probe} {m : ℕ} (hm : 2 ≤ m)
    (bound : size p ≤ m+1) (sep : Separates m (run p)) :
    size p = m+1 ∧ Function.IsPeriodicPt p.tick (m+1) (run p 0) := by
  obtain ⟨a,d,pos,space,cycle⟩ := orbit p
  have large : m < d := by
    by_contra! h
    obtain ⟨n,many,le,start,dvd⟩ := multiple hm pos (space.trans bound) h
    apply sep n many le
    apply later cycle start (start.trans (Nat.le_mul_self n))
    show n % d = (n*n) % d
    rw [Nat.mod_eq_zero_of_dvd dvd, Nat.mod_eq_zero_of_dvd (dvd_mul_of_dvd_left dvd n)]
  have fromZero : a = 0 := by omega
  have period : d = m + 1 := by omega
  rw [fromZero, period] at cycle
  exact ⟨by omega,cycle⟩

theorem state_bound {m : ℕ} (hm : 2 ≤ m) (p : Probe) (read : p.State → T)
    (sep : Separates m (read ∘ run p)) : m+1 ≤ size p := by
  by_contra! h
  have enough : Separates m (run p) :=
    fun n hn le eq => sep n hn le (congrArg read eq)
  exact h.ne (rigidity hm h.le enough).1

theorem never (p : Probe) (read : p.State → T) :
    ∃ n, 1 < n ∧ n ≤ max 2 (size p) ∧ read (run p n) = read (run p (n*n)) := by
  by_contra! h
  have bound := state_bound (le_max_left 2 (size p)) p read h
  omega

def CanReport (m d : ℕ) (T : Type*) : Prop :=
  ∃ (p : Probe) (read : p.State → T), size p ≤ d ∧ Separates m (read ∘ run p)

def Colours (m : ℕ) (T : Type*) : Prop :=
  ∃ paint : Fin (m+1) → T, Separates m (paint ∘ run (clock (m+1) (by omega)))

/-- At the lower bound *every* solution factors through the same
clock. The output alphabet matters even with unrestricted decoding. -/
theorem threshold {m : ℕ} (hm : 2 ≤ m) :
    CanReport m (m+1) T ↔ Colours m T := by
  constructor
  · rintro ⟨p,read,bound,sep⟩
    have facts := rigidity hm bound (p := p) (fun n hn le eq => sep n hn le (congrArg read eq))
    let paint (i : Fin (m+1)) := read (run p i.val)
    refine ⟨paint,?_⟩
    have eq : paint ∘ run (clock (m+1) (by omega)) = read ∘ run p := by
      funext i
      change read (run p (run (clock (m+1) (by omega)) i : Fin (m+1)).val) = read (run p i)
      rw [clock_value]
      apply congrArg read
      exact later facts.2 (by omega) (by omega) (by show _ % (m+1) = i % (m+1); rw [Nat.mod_mod])
    rwa [eq]
  · rintro ⟨paint,ok⟩
    exact ⟨clock (m+1) (by omega),paint,by rw [size_clock],ok⟩

def shade (m n : ℕ) : Bool :=
  if _h : 1 < n ∧ n ≤ m then !(shade m (n * n)) else false
termination_by m + 1 - n
decreasing_by
  have large := Nat.mul_lt_mul_of_pos_left _h.1 (by omega : 0 < n)
  rw [Nat.mul_one] at large
  omega

theorem upper (m : ℕ) : CanReport m (m+2) Bool := by
  let paint (i : Fin (m+1+1)) := shade m i.val
  refine ⟨counter (m+1),paint,by rw [size_counter],?_⟩
  have eq : paint ∘ run (counter (m+1)) = shade m := by
    funext j
    change shade m (run (counter (m+1)) j : Fin (m+1+1)).val = shade m j
    rw [counter_value]
    rcases Nat.le_total j (m+1) with le|gt
    · rw [min_eq_left le]
    rw [min_eq_right gt,shade,dite_eq_right (by omega),shade,dite_eq_right (by omega)]
  change Separates m (paint ∘ (run (counter (m+1)) : ℕ → Fin (m+1+1)))
  rw [eq]
  intro n many below
  rw [shade,dite_eq_left ⟨many,below⟩]
  cases shade m (n*n) <;> decide

theorem can_report_iff (m d : ℕ) :
    CanReport m d Bool ↔
      (m ≤ 1 ∧ 0 < d) ∨ (2 ≤ m ∧ ((Colours m Bool ∧ m + 1 ≤ d) ∨ m + 2 ≤ d)) := by
  constructor
  · rintro ⟨p,read,size_le,sep⟩
    by_cases small : m ≤ 1
    · exact .inl ⟨small,(size_pos p).trans_le size_le⟩
    have big : 2 ≤ m := by omega
    have lower := state_bound big p read sep
    refine .inr ⟨big,?_⟩
    by_cases enough : m+2 ≤ d
    · exact .inr enough
    exact .inl ⟨(threshold big).mp ⟨p,read,by omega,sep⟩,by omega⟩
  · rintro (⟨tiny,live⟩ | ⟨hm,⟨col,h⟩|h⟩)
    · exact ⟨counter 0,fun _ => false,by rw [size_counter]; omega,fun _ many below => by omega⟩
    · obtain ⟨p,read,le,ok⟩ := (threshold hm).mpr col
      exact ⟨p,read,le.trans h,ok⟩
    · obtain ⟨p,read,le,ok⟩ := upper m
      exact ⟨p,read,le.trans h,ok⟩

def step (m : ℕ) (i : Fin (m+1)) : Fin (m+1) :=
  ⟨i.val * i.val % (m+1),Nat.mod_lt _ (by omega)⟩

theorem colours_iff (m : ℕ) :
    Colours m T ↔ ∃ paint : Fin (m+1) → T,
      ∀ i, 1 < i.val → paint i ≠ paint (step m i) := by
  have clockAt (n : ℕ) : run (clock (m+1) (by omega)) n =
      (⟨n % (m+1),Nat.mod_lt _ (by omega)⟩ : Fin (m+1)) := Fin.ext (clock_value _ _ _)
  have short (i : Fin (m+1)) : run (clock (m+1) (by omega)) i.val = i :=
    Fin.ext ((clock_value ..).trans (Nat.mod_eq_of_lt i.isLt))
  constructor
  · rintro ⟨paint,sep⟩
    refine ⟨paint, fun i large => ?_⟩
    have result := sep i.val large (by omega)
    intro same
    exact result ((congrArg paint (short i)).trans
      (same.trans (congrArg paint (clockAt (i.val*i.val))).symm))
  · rintro ⟨paint,col⟩
    refine ⟨paint, fun n large small => ?_⟩
    let i : Fin (m+1) := ⟨n,by omega⟩
    intro same
    exact col i large ((congrArg paint (short i)).symm.trans
      (same.trans (congrArg paint (clockAt (i.val*i.val)))))

theorem stops (m : ℕ) (i : Fin (m+1)) (h : ¬ 1 < i.val) : step m i = i := by
  apply Fin.ext
  have sq : i.val * i.val = i.val := by
    rcases (by omega : i.val = 0 ∨ i.val = 1) with e|e <;> simp [e]
  exact (congrArg (· % (m+1)) sq).trans (Nat.mod_eq_of_lt i.isLt)

theorem binary_iff (m : ℕ) :
    Colours m Bool ↔ FiniteOrbitColouring.ShortReturnsEven (step m) (fun i => 1 < i.val) := by
  rw [colours_iff]
  exact FiniteOrbitColouring.criterion _ _ (stops m)

def pass (m : ℕ) : Bool :=
  decide (∀ i : Fin (m+1), 1 < i.val →
    ∀ n : Fin (m+2), (step m)^[n.val] i = i → n.val % 2 = 0)

theorem pass_iff (m : ℕ) : pass m = true ↔ Colours m Bool := by
  rw [pass,decide_eq_true_eq,binary_iff]
  unfold FiniteOrbitColouring.ShortReturnsEven
  rw [Nat.card_fin]
  constructor
  · intro test i hi n le h
    exact test i hi ⟨n,by omega⟩ h
  · intro ok i hi n h
    exact ok i hi n.val (by omega) h

def memory (m : ℕ) :=
  if m ≤ 1 then 1 else if pass m then m+1 else m+2

theorem memory_le (m d : ℕ) :
    memory m ≤ d ↔ CanReport m d Bool := by
  rw [can_report_iff,memory,← pass_iff]
  split <;> [skip;split] <;> grind

/-- With enough report values only active fixed points obstruct the clock. -/
theorem full_clock (m : ℕ) :
    Colours m (Fin (m+1)) ↔ ∀ i, 1 < i.val → i ≠ step m i := by
  rw [colours_iff]
  exact ⟨fun ⟨_,h⟩ i hi eq => h i hi (congrArg _ eq),fun h => ⟨id,h⟩⟩

theorem small :
    memory 0 = 1 ∧ memory 1 = 1 ∧ memory 2 = 3 ∧ memory 5 = 7 ∧ memory 6 = 7 :=
  by decide +kernel

/-- 7 → 20 → 23 → 7. A 29-state clock works with full output
but not with a binary output, despite the lack of active self-loops. -/
theorem odd_orbit :
    CanReport 28 29 (Fin 29) ∧ ¬ CanReport 28 29 Bool ∧ memory 28 = 30 := by
  have none : ¬ Colours 28 Bool := by
    intro colours
    have even := (binary_iff 28).mp colours 7 (by decide) 3 (by rw [Nat.card_fin]; decide)
      (by decide)
    exact (by decide : (3:ℕ) % 2 ≠ 0) even
  refine ⟨(threshold (by decide)).mpr ((full_clock 28).mpr (by decide +kernel)),
    fun yes => none ((threshold (by decide)).mp yes),?_⟩
  have reject : pass 28 ≠ true := fun h => none ((pass_iff _).mp h)
  simp [memory,reject]

end Mettapedia.Computability.SquareExperiments
