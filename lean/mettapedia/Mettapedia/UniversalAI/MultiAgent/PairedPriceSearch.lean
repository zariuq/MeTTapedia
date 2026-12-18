module

public import Mettapedia.UniversalAI.MultiAgent.PartialCooperationTests

/-!
# An adaptive search for a four-price certificate

The search receives a price oracle, not the hidden preference. A horizon
and a proposed ceiling only guide search. The final comparison rechecks
all four offers, so a wrong ceiling cannot certify a false positive.
Each row of the transcript records an actual oracle query.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.UniversalAI.MultiAgent.PairedPriceSearch

open ContextualHelping ContextualHelping.Crossed
open PartialCooperationTests.Crossed

abbrev Poll := Cell → ℚ → Bool

def ask (f : Cell → ℚ) : Poll := fun x cost => decide (cost ≤ f x)

structure Result where
  lower : ℚ
  transcript : List (ℚ × Bool)

def halve (test : ℚ → Bool) : ℕ → ℚ → ℚ → Result
  | 0, lo, _ => ⟨lo,[]⟩
  | n+1, lo, size =>
    let middle := lo + size / 2
    let answer := test middle
    let tail := halve test n (if answer then middle else lo) (size / 2)
    ⟨tail.lower,(middle,answer) :: tail.transcript⟩

theorem cost (test : ℚ → Bool) (n : ℕ) (lo size : ℚ) :
    (halve test n lo size).transcript.length = n := by
  induction n generalizing lo size with
  | zero => rfl
  | succ n ih => simp only [halve,List.length_cons,ih]

def width (budget : ℕ) (size : ℚ) := size / 2^budget

theorem shrink (n : ℕ) (size : ℚ) : width (n+1) size = width n (size/2) := by
  rw [width,width,pow_succ,mul_comm,div_div]

theorem issued (test : ℚ → Bool) (n : ℕ) (lo size : ℚ) (start : 0 ≤ lo) (valid : 0 ≤ size) :
    0 ≤ (halve test n lo size).lower ∧
    ∀ q ∈ (halve test n lo size).transcript, 0 ≤ q.1 ∧ test q.1 = q.2 := by
  induction n generalizing lo size with
  | zero => simp [halve,start]
  | succ n ih =>
    let next := lo + size / 2
    have mid : 0 ≤ next := add_nonneg start (div_nonneg valid (by norm_num))
    have yes := ih (if test next then next else lo) (size/2)
      (by split <;> assumption) (div_nonneg valid (by norm_num))
    refine ⟨yes.1,?_⟩
    intro q mem
    rw [halve] at mem
    rcases List.mem_cons.mp mem with rfl|later
    · exact ⟨mid,rfl⟩
    exact yes.2 q later

theorem bracket (t : ℚ) (n : ℕ) (lo size : ℚ) (a : lo ≤ t) (b : t < lo + size) :
    let l := (halve (fun x => decide (x ≤ t)) n lo size).lower
    l ≤ t ∧ t < l + width n size := by
  induction n generalizing lo size with
  | zero => simpa [halve,width] using And.intro a b
  | succ n ih =>
    rw [halve,shrink]
    by_cases small : lo + size/2 ≤ t
    · simp only [decide_eq_true small,ite_true]
      exact ih (lo + size/2) (size/2) small (by linarith)
    simp only [decide_eq_false small,Bool.false_eq_true,ite_false]
    exact ih lo (size/2) a (lt_of_not_ge small)

def cells : List Cell := [(false,false),(true,false),(true,true),(false,true)]

def propose (l : Cell → ℚ) (w : ℚ) : Cell → ℚ
  | (false,true) => l (false,true) + w
  | (true,false) => max 0 (l (false,false) + l (true,true) - (l (false,true) + w))
  | x => l x

def verify (query : Poll) (price : Cell → ℚ) :=
  certifies price (fun i => query i (price i))

def table {α : Type} (f : Cell → α) : Cell → α :=
  let a := f (false,false)
  let b := f (false,true)
  let c := f (true,false)
  let d := f (true,true)
  fun x => match x with
    | (false,false) => a
    | (false,true) => b
    | (true,false) => c
    | (true,true) => d

theorem table_eq {α : Type} (f : Cell → α) : table f = f := by
  funext ⟨a,b⟩
  cases a <;> cases b <;> rfl

structure Record where
  intervals : Cell → Result
  price : Cell → ℚ
  replies : Cell → Bool

def Record.observations (r : Record) (x : Cell) :=
  (r.intervals x).transcript ++ [(r.price x,r.replies x)]

def Record.count (r : Record) :=
  (cells.flatMap (fun x => (r.observations x).map (fun reply => (x,reply)))).length

/-- False means that this run did not exhibit a certificate. -/
def Record.found (r : Record) := certifies r.price r.replies

def run (query : Poll) (ceiling : ℚ) (n : ℕ) :=
  let intervals := table fun x => halve (query x) n 0 ceiling
  let price := table (propose (fun x => (intervals x).lower) (width n ceiling))
  let replies := table fun x => query x (price x)
  Record.mk intervals price replies

theorem cost_exact (query : Poll) (u : ℚ) (n : ℕ) :
    (run query u n).count = 4 * (n+1) := by
  simp [run,Record.count,Record.observations,cells,table_eq,cost]
  omega

theorem issued_prices (query : Poll) {u : ℚ} (valid : 0 ≤ u) (n : ℕ) (x : Cell) :
    ∀ q ∈ (run query u n).observations x, 0 ≤ q.1 ∧ query x q.1 = q.2 := by
  let steps := fun i => halve (query i) n 0 u
  have ok (i : Cell) := issued (query i) n 0 u le_rfl valid
  have lo (i : Cell) : 0 ≤ (steps i).lower := (ok i).1
  have w : 0 ≤ width n u := div_nonneg valid (by positivity)
  have last : 0 ≤ propose (fun i => (steps i).lower) (width n u) x := by
    rcases x with ⟨_|_,_|_⟩
    · exact lo _
    · exact add_nonneg (lo _) w
    · exact le_max_left ..
    exact lo _
  simp only [run,Record.observations,table_eq,List.mem_append,List.mem_singleton]
  rintro q (early|rfl)
  · exact (ok x).2 q early
  exact ⟨last,rfl⟩

theorem strong (t l : Cell → ℚ) (w : ℚ)
    (pos : ∀ i, 0 ≤ t i) (within : ∀ i, l i ≤ t i ∧ t i < l i + w)
    (large : 4*w ≤ gap t) : verify (ask t) (propose l w) = true := by
  obtain ⟨a,a'⟩ := within (false,false)
  obtain ⟨b,b'⟩ := within (false,true)
  obtain ⟨c,c'⟩ := within (true,false)
  obtain ⟨d,d'⟩ := within (true,true)
  unfold gap at large
  let price := l (false,false) + l (true,true) - (l (false,true) + w)
  have above : t (true,false) < price := by unfold price; linarith
  have bal : gap (propose l w) = 0 := by
    change l (false,false) - max 0 price + l (true,true) - (l (false,true) + w) = 0
    rw [max_eq_right ((pos _).trans above.le)]
    unfold price
    ring
  have miss : ¬ max 0 price ≤ t (true,false) := not_le.mpr (lt_of_lt_of_le above (le_max_right ..))
  rw [verify,certifies,decide_eq_true bal]
  change true && decide (l (false,false) ≤ _) && decide (l (true,true) ≤ _) &&
    !decide (l (false,true) + w ≤ _) && !decide (max 0 price ≤ _) = true
  rw [decide_eq_true a,decide_eq_true d,decide_eq_false b'.not_ge,decide_eq_false miss]
  rfl

open ContextualHelping.Controls (sample)
variable (p : Preference Bool Bool ℚ)

theorem sound (u : ℚ) (n : ℕ)
    (got : (run (ask (threshold sample p)) u n).found = true) : 0 < p.recipient := by
  simp only [run,Record.found,table_eq] at got
  rw [← measured p]
  exact evidence got

theorem detects {u : ℚ} {n : ℕ} (covered : ∀ i, threshold sample p i < u)
    (resolution : 4 * width n u ≤ p.recipient) :
    (run (ask (threshold sample p)) u n).found = true := by
  let l i := (halve (ask (threshold sample p) i) n 0 u).lower
  simp only [run,Record.found,table_eq]
  exact strong _ l _ (nonnegative sample p)
    (fun i => bracket _ n 0 u (nonnegative sample p i) (by simpa using covered i))
    (by rwa [measured])

theorem with_gap {u h : ℚ} {n : ℕ} (covered : ∀ i, threshold sample p i < u)
    (resolution : 4 * width n u ≤ h) (promise : 0 < p.recipient → h ≤ p.recipient) :
    (run (ask (threshold sample p)) u n).found = true ↔ 0 < p.recipient :=
  ⟨sound _ _ _,fun paid => detects p covered (resolution.trans (promise paid))⟩

/-- No upper bound or minimum positive coefficient need be supplied
    to the sequence of tests. Success can be recognized at a finite
    stage; failure at any particular stage is not a negative result. -/
def stage (query : Poll) (n : ℕ) := run query (2^n) (n+n)

theorem eventually_found :
    (∃ n, (stage (ask (threshold sample p)) n).found = true) ↔ 0 < p.recipient := by
  refine ⟨fun ⟨_,h⟩ => sound _ _ _ h,?_⟩
  intro pos
  obtain ⟨i,_,top⟩ := Finset.exists_max_image Finset.univ (threshold sample p)
    ⟨(false,false),Finset.mem_univ _⟩
  obtain ⟨n,above⟩ := pow_unbounded_of_one_lt
    (max (threshold sample p i) (4 / p.recipient)) (by norm_num : (1 : ℚ) < 2)
  rw [max_lt_iff] at above
  refine ⟨n,detects _ (fun j => lt_of_le_of_lt (top j (Finset.mem_univ _)) above.1) ?_⟩
  have two : (0 : ℚ) < 2^n := by positivity
  have gain := (div_lt_iff₀ pos).mp above.2
  rw [width,pow_add,← mul_div_assoc,div_le_iff₀ (mul_pos two two)]
  calc
    _ ≤ 2^n * p.recipient * 2^n := mul_le_mul_of_nonneg_right gain.le two.le
    _ = _ := by ring

namespace Controls

def small : Preference Bool Bool ℚ :=
  ⟨fun _ => 0,fun _ => 0,1/8,fun _ => le_rfl,fun _ => le_rfl,by norm_num⟩

def waiting : Preference Bool Bool ℚ :=
  ⟨fun _ => 2,fun _ => 3,0,fun _ => by norm_num,fun _ => by norm_num,le_rfl⟩

theorem finite_search :
    (run (ask (threshold sample small)) 1 0).found = false ∧
    (run (ask (threshold sample small)) 1 5).found = true := by
  constructor
  · norm_num [run,table_eq,Record.found,certifies,gap,propose,halve,width]
  apply detects
  · rintro ⟨a,b⟩
    cases a <;> cases b <;>
      norm_num [threshold,sample,design,ContextualHelping.Controls.amount,small]
  norm_num [small,width]

theorem never (u : ℚ) (n : ℕ) :
    (run (ask (threshold sample waiting)) u n).found = false :=
  Bool.eq_false_iff.mpr fun h => (lt_irrefl (0 : ℚ)) (sound _ _ _ h)

end Controls

end Mettapedia.UniversalAI.MultiAgent.PairedPriceSearch
