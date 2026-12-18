module

public import Mathlib.Data.Finset.Card
public import Mathlib.Data.List.Range
public import Mathlib.Algebra.BigOperators.Group.List.Basic
public import Mathlib.Tactic

/-!
# Response roles and the costs of coordinating a population

A fixed role has a positive number of workers taking the same binary
action. All roles see demand. We compare three promises: exact output
counts, exact counts with no reversals as demand rises, and implementation
by individual activation thresholds. There is no learning or stochastic
assumption in this finite control problem.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.CognitiveArchitecture.CollectiveAgency.ResponseRoles

/-- All achievable demands, retaining one entry per bit pattern. -/
def totals : List ℕ → List ℕ
  | [] => [0]
  | w :: rest => totals rest ++ (totals rest).map (w + ·)

def covers (sizes : List ℕ) := ∀ d ≤ sizes.sum, d ∈ totals sizes

def staffed (sizes : List ℕ) := ∀ w ∈ sizes, 0 < w

theorem patterns (sizes : List ℕ) : (totals sizes).length = 2 ^ sizes.length := by
  induction sizes with
  | nil => rfl
  | cons w rest ih =>
    rw [totals,List.length_append,List.length_map,ih,List.length_cons,pow_succ]
    omega

theorem lower_bound (sizes : List ℕ) (full : covers sizes) :
    sizes.sum < 2 ^ sizes.length := by
  have sub : Finset.range (sizes.sum + 1) ⊆ (totals sizes).toFinset := by
    intro d mem
    exact List.mem_toFinset.mpr (full d (Nat.le_of_lt_succ (Finset.mem_range.mp mem)))
  have cap := (Finset.card_le_card sub).trans (List.toFinset_card_le _)
  rw [Finset.card_range,patterns] at cap
  exact cap

theorem bounded {d : ℕ} (sizes : List ℕ) (member : d ∈ totals sizes) : d ≤ sizes.sum := by
  induction sizes generalizing d with
  | nil => simpa [totals] using member
  | cons w rest ih =>
    rw [totals,List.mem_append,List.mem_map] at member
    rw [List.sum_cons]
    rcases member with m|⟨k,m,rfl⟩
    · exact (ih m).trans (Nat.le_add_left _ _)
    exact Nat.add_le_add_left (ih m) _

/-- A new role translates the interval of previously realizable
    demands. The intervals must meet or touch. -/
theorem extend {w : ℕ} {rest : List ℕ} (small : w ≤ rest.sum + 1)
    (all : covers rest) : covers (w :: rest) := by
  intro d bound
  rw [totals,List.mem_append,List.mem_map]
  rw [List.sum_cons] at bound
  by_cases le : d ≤ rest.sum
  · exact .inl (all d le)
  exact .inr ⟨d - w,all _ (by omega),by omega⟩

/-- Finite version of the complete-sequence criterion. Sizes are
    listed from largest to smallest. -/
def noGap : List ℕ → Prop
  | [] => True
  | w :: rest => w ≤ rest.sum + 1 ∧ noGap rest

theorem covers_of_noGap {sizes : List ℕ} (h : noGap sizes) : covers sizes := by
  induction sizes with
  | nil => simp [covers,totals]
  | cons w rest ih => exact extend h.1 (ih h.2)

private theorem short_demands (sizes : List ℕ) (u : ℕ)
    (sorted : sizes.Pairwise (· ≥ ·)) (upper : ∀ w ∈ sizes, w ≤ u)
    (short : ∀ d ≤ sizes.sum, d < u → d ∈ totals sizes) : noGap sizes := by
  induction sizes generalizing u with
  | nil => trivial
  | cons w rest ih =>
    rw [List.pairwise_cons] at sorted
    rw [List.sum_cons] at short
    constructor
    · by_contra! gap
      have test := short (rest.sum + 1) (by omega)
        (gap.trans_le (upper _ List.mem_cons_self))
      rw [totals,List.mem_append,List.mem_map] at test
      rcases test with m|⟨_,_,eq⟩
      · have := bounded _ m
        omega
      omega
    refine ih w sorted.2 sorted.1 (fun d le bound => ?_)
    have test := short d (by omega) (bound.trans_le (upper _ List.mem_cons_self))
    rw [totals,List.mem_append,List.mem_map] at test
    rcases test with m|⟨_,_,eq⟩
    · exact m
    omega

theorem complete_iff (sizes : List ℕ) (sorted : sizes.Pairwise (· ≥ ·)) :
    covers sizes ↔ noGap sizes :=
  ⟨fun full => short_demands sizes sizes.sum sorted
    (fun _ m => List.single_le_sum (fun x _ => Nat.zero_le x) _ m)
    (fun d h _ => full d h),covers_of_noGap⟩

theorem build (n k : ℕ) :
    n < 2 ^ k →
    ∃ sizes : List ℕ, sizes.sum = n ∧ sizes.length ≤ k ∧ staffed sizes ∧ noGap sizes := by
  induction k generalizing n with
  | zero =>
    intro small
    rw [pow_zero] at small
    have := Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ small)
    subst n
    exact ⟨[],by simp [staffed,noGap]⟩
  | succ k ih =>
    intro small
    by_cases room : n < 2 ^ k
    · obtain ⟨ws,total,len,good,all⟩ := ih _ room
      exact ⟨ws,total,by omega,good,all⟩
    let m := 2 ^ k - 1
    have pos : 0 < 2 ^ k := by positivity
    obtain ⟨ws,total,len,good,all⟩ := ih m (by unfold m; omega)
    rw [pow_succ] at small
    unfold m at total
    refine ⟨(n-ws.sum) :: ws,by rw [List.sum_cons]; omega,
      by rw [List.length_cons]; omega,?_,show noGap (_ :: ws) from ⟨by omega,all⟩⟩
    intro w h
    rcases List.mem_cons.mp h with rfl|a
    · omega
    exact good _ a

/-- A programmable role, not necessarily monotone in demand. -/
structure Role where
  size : ℕ
  on : ℕ → Bool

def units (r : Role) (d : ℕ) := if r.on d then r.size else 0

def output (program : List Role) (d : ℕ) := (program.map (units · d)).sum

def exactOutput (program : List Role) :=
  ∀ d ≤ (program.map Role.size).sum, output program d = d

theorem member (program : List Role) (d : ℕ) :
    output program d ∈ totals (program.map Role.size) := by
  induction program with
  | nil => simp [output,totals]
  | cons r rs ih =>
    rw [List.map_cons,totals,List.mem_append,List.mem_map]
    change units r d + output rs d ∈ _ ∨ ∃ _, _ ∧ _ = units r d + output rs d
    unfold units
    split
    · exact .inr ⟨_,ih,rfl⟩
    exact .inl (by simpa using ih)

theorem programmed (p : List Role) (ok : exactOutput p) : covers (p.map Role.size) :=
  fun d h => ok d h ▸ member p d

/-- Process the largest roles first. Each remaining role is asked for
    the original demand less the weights already used. -/
def greedy : List ℕ → List Role
  | [] => []
  | w :: rest => ⟨w,fun d => decide (w ≤ d)⟩ ::
    (greedy rest).map fun r =>
      ⟨r.size,fun d => r.on (if w ≤ d then d - w else d)⟩

theorem greedy_sizes (sizes : List ℕ) : (greedy sizes).map Role.size = sizes := by
  induction sizes with
  | nil => rfl
  | cons w rest ih =>
    rw [greedy,List.map_cons,List.map_map]
    exact congrArg (w :: ·) ih

theorem greedy_correct (sizes : List ℕ) (h : noGap sizes) : exactOutput (greedy sizes) := by
  intro d le
  rw [greedy_sizes] at le
  induction sizes generalizing d with
  | nil =>
    simp at le
    subst d
    rfl
  | cons w rest ih =>
    rw [List.sum_cons] at le
    rw [greedy,output,List.map_cons,List.sum_cons,List.map_map]
    change (if decide (w ≤ d) then w else 0) +
      output (greedy rest) (if w ≤ d then d-w else d) = d
    have := h.1
    by_cases small : w ≤ d
    · simp [small,ih h.2 _ (show d-w ≤ rest.sum by omega)]
    simp [small,ih h.2 _ (show d ≤ rest.sum by omega)]

def noReversal (p : List Role) := ∀ r ∈ p, ∀ d, r.on d = true → r.on (d+1) = true

theorem units_mono {r : Role} (h : ∀ d, r.on d = true → r.on (d+1) = true)
    (d : ℕ) : units r d ≤ units r (d+1) := by
  by_cases a : r.on d = true
  · simp [units,a,h d a]
  simp [units,a]

theorem output_mono {p : List Role} (h : noReversal p) (d : ℕ) :
    output p d ≤ output p (d+1) := by
  induction p with
  | nil => exact le_rfl
  | cons r rs ih =>
    exact Nat.add_le_add (units_mono (h r List.mem_cons_self) d)
      (ih fun s m => h _ (List.mem_cons_of_mem _ m))

theorem output_cons (r : Role) (rs : List Role) (d : ℕ) :
    output (r :: rs) d = units r d + output rs d := rfl

theorem output_append (p q : List Role) (d : ℕ) :
    output (p ++ q) d = output p d + output q d := by
  simp [output]

theorem output_bound (p : List Role) (d : ℕ) :
    output p d ≤ (p.map Role.size).sum := bounded _ (member p d)

/-- Without reversals, the unit rise in demand bounds the size of
    every group which can turn on. The endpoints require all of them. -/
theorem individual {p : List Role} (ok : exactOutput p) (up : noReversal p)
    {r : Role} (m : r ∈ p) : r.size ≤ 1 := by
  obtain ⟨l,u,rfl⟩ := List.append_of_mem m
  have left : noReversal l := fun s h => up _ (by simp [h])
  have right : noReversal u := fun s h => up _ (by simp [h])
  let n := ((l ++ r :: u).map Role.size).sum
  by_contra! big
  have never (d : ℕ) (le : d ≤ n) : units r d = 0 := by
    induction d with
    | zero =>
      have start := ok 0 (Nat.zero_le _)
      rw [output_append,output_cons] at start
      omega
    | succ d ih =>
      have low := ok d (Nat.le_of_succ_le le)
      have next := ok (d+1) le
      rw [output_append,output_cons] at low next
      have := ih (Nat.le_of_succ_le le)
      have := output_mono left d
      have := output_mono right d
      have rise : units r (d+1) ≤ 1 := by omega
      unfold units at rise ⊢
      split at rise
      · omega
      rename_i off
      exact ite_eq_right off
  have top := ok n le_rfl
  rw [output_append,output_cons,never n le_rfl] at top
  have := output_bound l n
  have := output_bound u n
  have eq : n = (l.map Role.size).sum + (r.size + (u.map Role.size).sum) := by
    simp [n]
  omega

theorem many {p : List Role} (ok : exactOutput p) (up : noReversal p)
    (live : staffed (p.map Role.size)) :
    p.length = (p.map Role.size).sum := by
  have shape : p.map Role.size = p.map (fun _ => 1) := by
    apply List.map_congr_left
    intro r m
    exact Nat.le_antisymm (individual ok up m) (live _ (List.mem_map_of_mem m))
  rw [shape]
  simp

def trigger (t : ℕ) : Role := ⟨1,fun d => decide (t ≤ d)⟩

def staged (thresholds : List ℕ) := thresholds.map trigger

theorem monotone (ts : List ℕ) : noReversal (staged ts) := by
  intro r m d h
  obtain ⟨t,_,rfl⟩ := List.mem_map.mp m
  exact decide_eq_true (Nat.le_succ_of_le (of_decide_eq_true h))

theorem staged_population (ts : List ℕ) :
    ((staged ts).map Role.size).sum = ts.length := by
  induction ts with
  | nil => rfl
  | cons t ts ih =>
    rw [List.length_cons,Nat.add_comm,← ih]
    rfl

theorem ramp (n d : ℕ) : output (staged (List.range' 1 n)) d = min d n := by
  induction n with
  | zero => simp [staged,output]
  | succ n ih =>
    rw [List.range'_1_concat, staged, List.map_append, output_append]
    change output (staged (List.range' 1 n)) d + (units (trigger (1+n)) d + 0) = _
    rw [ih]
    simp only [units,trigger,decide_eq_true_eq]
    split <;> omega

theorem curve (ts : List ℕ) (full : exactOutput (staged ts)) (d : ℕ) :
    output (staged ts) d = min d ts.length := by
  rw [exactOutput, staged_population] at full
  induction d with
  | zero => exact (full _ (Nat.zero_le _)).trans (Nat.zero_min _).symm
  | succ d ih =>
    have := output_bound (staged ts) (d+1)
    rw [staged_population] at this
    have := output_mono (monotone ts) d
    by_cases small : d+1 ≤ ts.length
    · exact (full _ small).trans (min_eq_left small).symm
    omega

theorem at_zero (ts : List ℕ) :
    output (staged ts) 0 = ts.count 0 := by
  induction ts with
  | nil => rfl
  | cons t ts ih =>
    change units (trigger t) 0 + output (staged ts) 0 = _
    rw [ih,List.count_cons]
    by_cases h : t = 0 <;> simp [units,trigger,h,Nat.add_comm]

/-- Discrete differentiation of the requested response curve. -/
theorem increment (ts : List ℕ) (d : ℕ) :
    output (staged ts) (d+1) = output (staged ts) d + ts.count (d+1) := by
  induction ts with
  | nil => rfl
  | cons t ts ih =>
    change units (trigger t) (d+1) + output (staged ts) (d+1) =
      units (trigger t) d + output (staged ts) d + _
    rw [ih,List.count_cons]
    simp only [units,trigger,decide_eq_true_eq,beq_iff_eq]
    split_ifs <;> omega

theorem thresholds_iff (ts : List ℕ) :
    exactOutput (staged ts) ↔ ts.Perm (List.range' 1 ts.length) := by
  constructor
  · intro full
    rw [List.perm_iff_count]
    intro t
    cases t with
    | zero => rw [← at_zero,curve ts full, ← at_zero,ramp]
    | succ d =>
      have one := increment ts d
      have two := increment (List.range' 1 ts.length) d
      rw [curve ts full,curve ts full] at one
      rw [ramp,ramp] at two
      omega
  intro valid d small
  rw [staged_population] at small
  have eq := ((valid.map trigger).map (units · d)).sum_eq
  exact eq.trans ((ramp ..).trans (min_eq_left small))

/-- Exact budget for independently programmable roles. -/
theorem role_budget (n k : ℕ) :
    (∃ p : List Role, (p.map Role.size).sum = n ∧ p.length ≤ k ∧
        staffed (p.map Role.size) ∧ exactOutput p) ↔ n < 2 ^ k := by
  constructor
  · rintro ⟨program,rfl,cap,_,full⟩
    have le : (program.map Role.size).length ≤ k := by simpa using cap
    exact (lower_bound _ (programmed _ full)).trans_le (Nat.pow_le_pow_right (by decide) le)
  intro small
  obtain ⟨ws,total,len,good,all⟩ := build n k small
  refine ⟨greedy ws,?_,?_,?_,greedy_correct _ all⟩
  · rwa [greedy_sizes]
  · rw [← List.length_map (f := Role.size),greedy_sizes]
    exact len
  rwa [greedy_sizes]

theorem seven :
    exactOutput (greedy [4,2,1]) ∧ ¬ noReversal (greedy [4,2,1]) ∧
    ¬ exactOutput (staged [1,1,1,1,1,1,1]) := by
  have yes := greedy_correct [4,2,1] (by simp [noGap])
  refine ⟨yes,fun up => ?_,fun h => ?_⟩
  · have tooLarge := individual yes up List.mem_cons_self
    exact Nat.not_succ_le_self 1 (by exact Nat.le_trans (by decide : 2 ≤ 4) tooLarge)
  have miss := h 1 (by decide)
  cases miss

end Mettapedia.CognitiveArchitecture.CollectiveAgency.ResponseRoles
