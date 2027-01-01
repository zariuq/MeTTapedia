module

public import Mettapedia.Machines.TIsa.EquationCompiler.CollatzPlaces

/-!
# What a successful visit counts

The orbit here has no allowance, overflow test or reset. A finite
first hitting time records reaching one and avoiding it at every
earlier step. The sum takes one such time for every index strictly
below the limit, starting with the possibly partial current orbit.
Only intermediate products and their successors need a separate
guard. The final count bounds all the preceding increments.

These statements characterize finite answers. They assert no
existence of a hitting time for an arbitrary starting value.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Machines.TIsa.EquationCompiler.Collatz.Trajectory

open PreparedWordGuards (Fits)

def advance (n : Int) := if n % 2 = 0 then n/2 else 3*n+1

def orbit : Nat → Int → Int
  | 0, n => n
  | t+1, n => orbit t (advance n)

def Safe (n : Int) : Prop := n % 2 = 0 ∨ -tripleLimit ≤ n ∧ n ≤ tripleLimit

def First (n : Int) (steps : Nat) : Prop :=
  orbit steps n = 1 ∧ ∀ j < steps, orbit j n ≠ 1 ∧ Safe (orbit j n)

theorem first_zero {n : Int} : First n 0 ↔ n = 1 := by simp [First,orbit]

theorem first_succ {n : Int} {k : Nat} :
    First n (k+1) ↔ n ≠ 1 ∧ Safe n ∧ First (advance n) k := by
  constructor
  · rintro ⟨hit, prior⟩
    exact ⟨(prior 0 (Nat.zero_lt_succ _)).1, (prior 0 (Nat.zero_lt_succ _)).2,
      hit, fun j lt => prior (j+1) (Nat.succ_lt_succ lt)⟩
  · rintro ⟨cont, safe, hit, prior⟩
    refine ⟨hit,?_⟩
    rintro (_|j) lt
    · exact ⟨cont,safe⟩
    · exact prior j (Nat.lt_of_succ_lt_succ lt)

theorem unique {n : Int} {a b : Nat} (x : First n a) (y : First n b) : a = b := by
  rcases lt_trichotomy a b with lt|eq|gt
  · exact ((y.2 a lt).1 x.1).elim
  · exact eq
  · exact ((x.2 b gt).1 y.1).elim

/-- The first index may already have taken steps. All subsequent
orbits start at their own index. The limit itself contributes zero. -/
inductive Sum (limit : Int) : Int → Int → Nat → Prop where
  | stop (n : Int) : Sum limit limit n 0
  | add {i n : Int} {t r : Nat} (lt : i < limit)
      (head : First n t) (tail : Sum limit (i+1) (i+1) r) :
      Sum limit i n (t+r)

variable {i m n k v : Int} {t : Nat}

theorem Sum.le (h : Sum m i n t) : i ≤ m := by
  cases h with
  | stop => exact le_rfl
  | add lt => exact le_of_lt lt

theorem limit : Sum m m n t ↔ t = 0 := by
  constructor
  · intro h
    cases h with
    | stop => rfl
    | add lt => exact (lt_irrefl _ lt).elim
  · rintro rfl
    exact .stop n

theorem reset (cont : i ≠ m) : Sum m i 1 t ↔ Sum m (i+1) (i+1) t := by
  constructor
  · intro h
    cases h with
    | stop => contradiction
    | @add _ _ a b lt hit tail =>
      have zero := unique hit (first_zero.mpr rfl)
      rwa [zero, Nat.zero_add]
  · intro tail
    have := tail.le
    simpa only [Nat.zero_add] using
      Sum.add (i := i) (limit := m) (by omega) (first_zero.mpr rfl) tail

theorem iter (cont : i ≠ m) (active : n ≠ 1) :
    Sum m i n t ↔ Safe n ∧ ∃ u, t = u+1 ∧ Sum m i (advance n) u := by
  constructor
  · intro h
    cases h with
    | stop => contradiction
    | @add _ _ a b lt hit tail =>
      cases a with
      | zero => exact (active (first_zero.mp hit)).elim
      | succ a =>
        obtain ⟨_, safe, head⟩ := first_succ.mp hit
        exact ⟨safe,a+b,by omega,.add lt head tail⟩
  · rintro ⟨safe,u,rfl,h⟩
    cases h with
    | stop => contradiction
    | @add _ _ a b lt hit tail =>
      rw [show a+b+1 = a+1+b by omega]
      exact .add lt (first_succ.mpr ⟨active,safe,hit⟩) tail

def Total (i m n k v : Int) : Prop :=
  Within v ∧ ∃ t : Nat, v = k + t ∧ Sum m i n t

theorem at_limit (ok : Within k) : Total m m n k v ↔ k = v := by
  constructor
  · rintro ⟨_, t, val, done⟩
    rw [limit.mp done] at val
    omega
  · rintro rfl
    exact ⟨ok,0,by simp,.stop n⟩

theorem at_reset (lo : Within i) (hi : Within m) (cont : i ≠ m) :
    Total i m 1 k v ↔ Within (i+1) ∧ Total (i+1) m (i+1) k v := by
  simp only [Total, reset cont]
  constructor
  · intro h
    refine ⟨?_,h⟩
    obtain ⟨_,_,_,tail⟩ := h
    have := tail.le
    unfold Within Fits at *
    omega
  · exact And.right

theorem at_iter (ok : Within k) (cont : i ≠ m) (active : n ≠ 1) :
    Total i m n k v ↔ Safe n ∧ Within (k+1) ∧ Total i m (advance n) (k+1) v := by
  constructor
  · rintro ⟨bound,t,val,total⟩
    obtain ⟨safe,u,rfl,tail⟩ := (iter cont active).mp total
    refine ⟨safe,?_,bound,u,by omega,tail⟩
    unfold Within Fits at *
    omega
  · rintro ⟨safe,_,bound,u,val,tail⟩
    exact ⟨bound,u+1,by omega,(iter cont active).mpr ⟨safe,u,rfl,tail⟩⟩

def Answer (s : Inputs Int) (v : Int) := Total (s 0) (s 1) (s 2) (s 3) v

theorem unroll {s : Inputs Int} (ok : Representable s) (value : Int) :
    Answer s value ↔
      match walk s with
      | .answer a => a = value
      | .elsewhere => False
      | .again u => Answer u value := by
  unfold Answer walk
  dsimp only
  split_ifs with same hit ready even count both
  · rw [same]
    exact at_limit (ok 3)
  · rw [hit, at_reset (ok 0) (ok 1) same]
    exact and_iff_right ready
  · rw [hit, at_reset (ok 0) (ok 1) same]
    exact iff_of_false (fun h => ready h.1) id
  · rw [at_iter (ok 3) same hit]
    simp only [Safe,advance,even,true_or,count,true_and,↓reduceIte]
    rfl
  · rw [at_iter (ok 3) same hit]
    exact iff_of_false (fun h => count h.2.1) id
  · rw [at_iter (ok 3) same hit]
    have safe := (triple_iff _).mp ⟨both.1,both.2.1⟩
    simp only [Safe,advance,even,false_or,safe,both.2.2,true_and,↓reduceIte]
    rfl
  · rw [at_iter (ok 3) same hit]
    apply iff_of_false _ id
    rintro ⟨eq|safe, count, _⟩
    · exact even eq
    · exact both ⟨((triple_iff _).mpr safe).1,((triple_iff _).mpr safe).2,count⟩

/-- A finite allowance suffices precisely for this sum and its index
changes, plus one final test. -/
theorem answer {s : Inputs Int} (ok : Representable s) (budget : Nat) (value : Int) :
    (calls walk budget s).stop = .answer value ↔
      Answer s value ∧ s 1 + value + 1 ≤ s 0 + s 3 + budget := by
  induction budget generalizing s with
  | zero =>
    apply iff_of_false (by intro h; cases h)
    rintro ⟨⟨_, t, val, total⟩, paid⟩
    have := total.le
    omega
  | succ b ih =>
    rw [calls, unroll ok]
    cases h : walk s with
    | elsewhere => simp
    | answer a =>
      obtain ⟨same, count⟩ := answer_iff.mp h
      simp only [Stop.answer.injEq]
      omega
    | again u =>
      change (calls walk b u).stop = .answer value ↔ Answer u value ∧ _
      rw [ih (preserved ok h)]
      obtain ⟨same, cost, _, _⟩ := toll h
      exact and_congr_right fun _ => by omega

theorem benchmark_ok : Representable benchmark := representable_args.mpr (by decide)

theorem counted (budget steps : Nat) :
    (calls walk budget benchmark).stop = .answer (steps : Int) ↔
      Within steps ∧ Sum 3000000 1 1 steps ∧ 3000000 + steps ≤ budget := by
  rw [answer benchmark_ok]
  change Total 1 3000000 1 0 steps ∧ 3000000 + (steps : Int) + 1 ≤ 1 + 0 + budget ↔ _
  simp [Total,and_assoc]
  omega

/-- The physical return and receipt name exactly the bounded sum of
first hitting times over starting values one through 2,999,999. -/
theorem measured {F : Type} (budget : Word) (steps : Nat) (spare : Fin 16 → Word) (flags : F → Bool) :
    Physical.Observed Physical.firstTwelve
        (Physical.load budget (encode benchmark) spare flags)
        ⟨3000000 + steps,.answer (word steps)⟩ ↔
      Within steps ∧ Sum 3000000 1 1 steps ∧ 3000000 + steps ≤ budget.toNat := by
  rw [Physical.correct,decode_encode benchmark_ok,← counted]
  constructor
  · intro report
    have paid : 3000000 + steps = (calls walk budget.toNat benchmark).spent :=
      congrArg Report.spent report
    have stop := congrArg Report.stop report
    simp only [encodeReport] at stop
    cases h : (calls walk budget.toNat benchmark).stop with
    | pause | returnToSource => simp [h, encodeStop] at stop
    | answer a =>
      obtain ⟨nonneg, cost⟩ := benchmark_cost h
      exact congrArg Stop.answer (by omega)
  · intro h
    obtain ⟨_, cost⟩ := benchmark_cost h
    simp only [encodeReport,cost,h,encodeStop,Int.toNat_natCast]

end Mettapedia.Machines.TIsa.EquationCompiler.Collatz.Trajectory
