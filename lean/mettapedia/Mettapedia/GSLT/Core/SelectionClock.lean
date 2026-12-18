module

public import Mettapedia.GSLT.Core.RankedGivenClause
public import Mathlib.Tactic.Linarith

/-!
# Clocks for given-clause selection

Two different uses of a quota: charge a signed balance at each
selection, or take an entire block from an evaluator. The former
models the deterministic age/weight switch of Vampire, the latter
the standard weighted rotation in E. Only the choice of *lane* is
specified here. Lane scores, tie rules, simplification, answer tests,
and random or resource-dependent control remain separate.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Core.GivenClauseLoop.Clock

open Mettapedia.GSLT.Core Timed

/-- Count actual turns of one lane, not the size of its queue. -/
def visits {k : ℕ} (f : ℕ → Fin k) (lane : Fin k) : ℕ → ℕ
  | 0 => 0
  | n+1 => visits f lane n + if f n = lane then 1 else 0

namespace Balance

/-- Lane zero uses age, lane one weight. At balance zero, take the
larger quota, favouring weight at a tie. Arithmetic is unbounded. -/
def choose (a w : ℕ) (b : ℤ) : Fin 2 :=
  if b < 0 ∨ b = 0 ∧ w < a then 0 else 1

def debt (a w : ℕ) : ℕ → ℤ
  | 0 => 0
  | n+1 =>
      let b := debt a w n
      if choose a w b = 0 then b + w else b - a

def clock (a w : ℕ) (n : ℕ) := choose a w (debt a w n)

theorem update (a w n : ℕ) : debt a w (n+1) =
    if clock a w n = 0 then debt a w n + w else debt a w n - a := by
  rw [debt]; rfl

theorem bounds (a w n : ℕ) (pos : 0 < a+w) :
    (a ≤ w → -(a : ℤ) ≤ debt a w n ∧ debt a w n < (w : ℤ)) ∧
    (w < a → -(a : ℤ) < debt a w n ∧ debt a w n ≤ (w : ℤ)) := by
  induction n with
  | zero => rw [debt]; omega
  | succ n ih =>
    rw [update,clock,choose]
    split <;> simp only [↓reduceIte,show (1 : Fin 2) ≠ 0 by decide] <;> omega

theorem account (a w n : ℕ) :
    debt a w n + (n : ℤ) * a = ((a : ℤ) + w) * visits (clock a w) 0 n := by
  induction n with
  | zero => simp [visits,debt]
  | succ n ih =>
    rw [update,visits]
    split <;> simp only [Nat.cast_add,Nat.cast_one,Nat.cast_zero] <;> linarith

/-- Every window of a+w activations contains exactly a age turns.
The endpoints need not be reset points. -/
theorem quota (a w n : ℕ) (pos : 0 < a+w) :
    visits (clock a w) 0 (n+(a+w)) = visits (clock a w) 0 n + a := by
  have bal := account a w (n+(a+w))
  push_cast at bal
  have eq : (((a : ℤ)+w) * ((visits (clock a w) 0 (n+(a+w)) : ℤ) -
      visits (clock a w) 0 n - a)) = debt a w (n+(a+w)) - debt a w n := by
    linarith [account a w n]
  let d : ℤ := visits (clock a w) 0 (n+(a+w)) - (visits (clock a w) 0 n : ℤ) - a
  change _ * d = _ at eq
  have h := bounds a w n pos
  have k := bounds a w (n+(a+w)) pos
  have width : (0 : ℤ) ≤ a + (w : ℤ) := by omega
  by_cases large : 1 ≤ d
  · have := mul_le_mul_of_nonneg_left large width
    rw [eq,mul_one] at this
    omega
  by_cases small : d ≤ -1
  · have := mul_le_mul_of_nonneg_left small width
    rw [eq,mul_neg_one] at this
    omega
  unfold d at small large
  omega

theorem periodic (a w n : ℕ) (pos : 0 < a+w) : clock a w (n+(a+w)) = clock a w n := by
  have h := account a w (n+(a+w))
  rw [quota _ _ _ pos] at h
  push_cast at h
  exact congrArg (choose a w) (show debt a w (n+(a+w)) = debt a w n by
    linarith [account a w n])

theorem age_window {a : ℕ} (w n : ℕ) (pos : 0 < a) :
    ∃ i, n ≤ i ∧ i < n+(a+w) ∧ clock a w i = 0 := by
  by_contra! no
  have none (i : ℕ) (lo : n ≤ i) (hi : i ≤ n+(a+w)) :
      visits (clock a w) 0 i = visits (clock a w) 0 n := by
    induction i,lo using Nat.le_induction with
    | base => rfl
    | succ i ge ih =>
      rw [visits,ite_eq_right (no i ge hi),Nat.add_zero,ih (by omega)]
  have eq := none _ (show n ≤ n+(a+w) by omega) le_rfl
  rw [quota _ _ _ (by omega)] at eq
  omega

theorem recurs_iff (a w : ℕ) :
    Recurs (clock a w) (· = 0) ↔ 0 < a := by
  constructor
  · intro h
    obtain ⟨n,_,e⟩ := h 0
    by_contra! no
    have nonneg : 0 ≤ debt a w n := by
      clear e
      induction n with
      | zero => rw [debt]
      | succ n ih => rw [update]; split <;> omega
    rw [clock,choose] at e
    split at e
    · omega
    contradiction
  intro pos n
  obtain ⟨j,le,_,yes⟩ := age_window w n pos
  exact ⟨j,le,yes⟩

theorem scale_choice (a w k : ℕ) (pos : 0 < k) (b : ℤ) :
    choose (k*a) (k*w) (k*b) = choose a w b := by
  have gt : (0 : ℤ) < k := by omega
  have neg : (k : ℤ)*b < 0 ↔ b < 0 := by
    simpa only [mul_zero] using (show (k : ℤ)*b < k*0 ↔ b < 0 from mul_lt_mul_iff_right₀ gt)
  simp only [choose,neg,mul_eq_zero,ne_of_gt gt,false_or,mul_lt_mul_iff_right₀ pos]

theorem scale_debt (a w k : ℕ) (pos : 0 < k) (n : ℕ) :
    debt (k*a) (k*w) n = k * debt a w n := by
  induction n with
  | zero => simp [debt]
  | succ n ih =>
    simp only [debt,ih,scale_choice a w k pos,Nat.cast_mul]
    split <;> simp [mul_add,mul_sub]

theorem scale (a w k : ℕ) (pos : 0 < k) : clock (k*a) (k*w) = clock a w := by
  funext n
  rw [clock,scale_debt _ _ _ pos,scale_choice _ _ _ pos]
  rfl

theorem periods (a w k : ℕ) (pos : 0 < a+w) :
    visits (clock a w) 0 (k*(a+w)) = k*a := by
  induction k with
  | zero => simp [visits]
  | succ k ih => rw [Nat.succ_mul,quota _ _ _ pos,ih,Nat.succ_mul]

/-- For balance scheduling the ratio is complete information. -/
theorem equal_iff {a w b v : ℕ} (p : 0 < a+w) (q : 0 < b+v) :
    clock a w = clock b v ↔ a*v = b*w := by
  constructor
  · intro eq
    have h := periods a w (b+v) p
    rw [eq,mul_comm (b+v),periods b v _ q] at h
    nlinarith
  intro prop
  rw [← scale a w (b+v) q,← scale b v (a+w) p]
  exact congrArg₂ clock (by nlinarith) (by nlinarith)

end Balance

namespace Blocks

variable {k : ℕ}

abbrev Plan (k : ℕ) := List (Fin k × ℕ)

def slots (p : Plan k) := p.flatMap fun q => List.replicate q.2 q.1

/-- Look up a turn by jumping across entire blocks. No list of
individual turns is required. -/
def lookup : Plan k → ℕ → Option (Fin k)
  | [],_ => none
  | (i,w)::p,n => if n < w then some i else lookup p (n-w)

theorem lookup_eq (p : Plan k) (n : ℕ) : lookup p n = (slots p)[n]? := by
  induction p generalizing n with
  | nil => simp [slots,lookup]
  | cons q p ih =>
    obtain ⟨i,w⟩ := q
    change lookup ((i,w)::p) n = (List.replicate w i ++ slots p)[n]?
    rw [lookup]
    split
    next small => rw [List.getElem?_append_left (by simpa using small),List.getElem?_replicate,ite_eq_left small]
    next large => rw [List.getElem?_append_right (by simpa using not_lt.mp large),
      List.length_replicate,ih]

def period (p : Plan k) := (p.map Prod.snd).sum

theorem length_slots (p : Plan k) : (slots p).length = period p := by
  induction p with
  | nil => rfl
  | cons q p ih =>
    change (List.replicate q.2 q.1 ++ slots p).length = _
    rw [List.length_append,List.length_replicate,ih]
    simp [period]

variable (p : Plan k) (pos : 0 < period p)

def clock (pos : 0 < period p) (n : ℕ) : Fin k :=
  (lookup p (n % period p)).get (by
    have bound : n % period p < (slots p).length := by rw [length_slots]; exact Nat.mod_lt n pos
    rw [lookup_eq,List.getElem?_eq_getElem bound]
    rfl)

theorem turn (n : ℕ) : (slots p)[n % period p]? = some (clock p pos n) := by
  rw [← lookup_eq,clock]
  exact (Option.some_get _).symm

theorem periodic (n : ℕ) : clock p pos (n+period p) = clock p pos n := by
  apply Option.some.inj
  rw [← turn,← turn, Nat.add_mod_right]

theorem recurs_iff (i : Fin k) :
    Recurs (clock p pos) (· = i) ↔ ∃ w > 0, (i,w) ∈ p := by
  have membership : i ∈ slots p ↔ ∃ w > 0, (i,w) ∈ p := by
    rw [slots,List.mem_flatMap]
    constructor
    · rintro ⟨⟨j,w⟩,h,e⟩
      obtain ⟨ne,same⟩ := List.mem_replicate.mp e
      exact ⟨w,Nat.pos_of_ne_zero ne,by rw [same]; exact h⟩
    rintro ⟨w,gt,h⟩
    exact ⟨(i,w),h,List.mem_replicate.mpr ⟨Nat.ne_of_gt gt,rfl⟩⟩
  rw [← membership]
  constructor
  · intro h
    obtain ⟨n,_,e⟩ := h 0
    exact List.mem_of_getElem? ((turn p pos n).trans (congrArg some e))
  intro hit start
  obtain ⟨j,lt,eq⟩ := List.mem_iff_getElem.mp hit
  have bound : j < period p := by rwa [← length_slots]
  refine ⟨j+start*period p,?_,?_⟩
  · exact (Nat.le_mul_of_pos_right _ pos).trans (Nat.le_add_left _ _)
  apply Option.some.inj
  rw [← turn, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt bound, List.getElem?_eq_getElem lt,eq]

/-- Two ordered positive blocks. Zero-sized blocks and repeated
adjacent lane names require normalization before this comparison. -/
def two (a w : ℕ) : Plan 2 := [(1,w),(0,a)]

theorem width (a w : ℕ) : period (two a w) = w + a := by simp [period,two]

def alternate (a w : ℕ) (p : 0 < w + a) :=
  clock (two a w) (by rwa [width])

theorem first_period {a w n : ℕ} (p : 0 < w + a) (lt : n < w+a) :
    alternate a w p n = if n < w then 1 else 0 := by
  apply Option.some.inj
  have bound : n < period (two a w) := by rwa [width]
  rw [alternate,← turn, Nat.mod_eq_of_lt bound, ← lookup_eq, two,lookup]
  by_cases first : n < w
  · rw [ite_eq_left first,ite_eq_left first]
  rw [ite_eq_right first,ite_eq_right first,lookup,ite_eq_left (show n-w < a by omega)]

theorem wraps {a w : ℕ} (q : 0 < w) (p : 0 < w + a) :
    alternate a w p (w+a) = 1 := by
  have e : alternate a w p (0 + period (two a w)) = alternate a w p 0 :=
    periodic _ _ _
  rw [Nat.zero_add,width,first_period p p,ite_eq_left q] at e
  exact e

theorem distinguish {a w b v : ℕ} (p : 0 < w+a) (q : 0 < v+b)
    (pa : 0 < a) (short : w < v) : alternate a w p ≠ alternate b v q := by
  intro e
  have h := congrFun e w
  rw [first_period p (by omega), first_period q (by omega),ite_eq_right (lt_irrefl _),
    ite_eq_left short] at h
  contradiction

theorem distinguish_after {a w b : ℕ} (p : 0 < w+a) (q : 0 < w+b)
    (pw : 0 < w) (short : a < b) : alternate a w p ≠ alternate b w q := by
  intro e
  have h := congrFun e (w+a)
  rw [wraps pw p,first_period q (by omega),ite_eq_right (show ¬ w+a < w by omega)] at h
  contradiction

/-- Here the ordered pair itself is observable, not just its ratio. -/
theorem equal_iff {a w b v : ℕ} (pa : 0 < a) (pw : 0 < w) (pb : 0 < b) (pv : 0 < v) :
    alternate a w (by omega) = alternate b v (by omega) ↔ a = b ∧ w = v := by
  constructor
  · intro e
    have same : w = v := le_antisymm
      (le_of_not_gt (fun h => distinguish _ _ pb h e.symm))
      (le_of_not_gt (fun h => distinguish _ _ pa h e))
    subst v
    exact ⟨le_antisymm
      (le_of_not_gt (fun h => distinguish_after _ _ pw h e.symm))
      (le_of_not_gt (fun h => distinguish_after _ _ pw h e)),rfl⟩
  rintro ⟨rfl,rfl⟩
  rfl

theorem one_one : Balance.clock 1 1 = alternate 1 1 (by decide) := by
  funext n
  induction n using Nat.twoStepInduction with
  | zero => decide
  | one => decide
  | more n ih _ =>
    rw [Balance.periodic 1 1 n (by decide)]
    exact ih.trans (periodic (two 1 1) (by decide) n).symm

/-- The only common trace at the given phases is simple alternation.
This is equality of lane choices, not equality of selected clauses. -/
theorem balance_iff {a w b v : ℕ} (pa : 0 < a) (pw : 0 < w) (pb : 0 < b) (pv : 0 < v) :
    Balance.clock a w = alternate b v (by omega) ↔ a = w ∧ b = 1 ∧ v = 1 := by
  have sum : 0 < v+b := by omega
  have bal : 0 < a+w := by omega
  constructor
  · intro h
    have le : a ≤ w := by
      by_contra! e
      have at0 := congrFun h 0
      rw [first_period sum sum,ite_eq_left pv] at at0
      simp [Balance.clock,Balance.debt,Balance.choose,e] at at0
    have first : Balance.clock a w 0 = 1 := by
      simp [Balance.clock,Balance.debt,Balance.choose,not_lt.mpr le]
    have d1 : Balance.debt a w 1 = -(a : ℤ) := by
      rw [Balance.update a w 0,first]; simp [Balance.debt]
    have second : Balance.clock a w 1 = 0 := by
      rw [Balance.clock,d1,Balance.choose,ite_eq_left (Or.inl (by omega))]
    have d2 : Balance.debt a w 2 = -(a : ℤ) + w := by
      rw [Balance.update a w 1,second,d1,ite_eq_left rfl]
    have third : Balance.clock a w 2 = 1 := by
      rw [Balance.clock,d2,Balance.choose,ite_eq_right (by omega)]
    have widthOne : v = 1 := by
      by_contra ne
      have t := congrFun h 1
      rw [second, first_period sum (by omega),ite_eq_left (show 1 < v by omega)] at t
      contradiction
    have lengthOne : b = 1 := by
      by_contra ne
      have t := congrFun h 2
      rw [third, first_period sum (by omega),ite_eq_right (show ¬2 < v by omega)] at t
      contradiction
    subst v b
    rw [← one_one] at h
    exact ⟨by simpa using (Balance.equal_iff bal (by decide : 0 < 1+1)).mp h,rfl,rfl⟩
  rintro ⟨rfl,rfl,rfl⟩
  rw [← one_one]
  exact (Balance.equal_iff bal (by decide)).mpr (by simp)

end Blocks

namespace Switching

variable {I : Type*} (clocks : I → ℕ → Fin 2)

/-- A policy may be chosen at every turn. A state-dependent choice
also determines such a sequence along every individual run. -/
def follow (choose : ℕ → I) (n : ℕ) := clocks (choose n) n

def Common := ∀ i, ∃ n ≥ i, ∀ k, clocks k n = 0

/-- The common turns, not the separate fairness of the choices, give
the exact service guarantee on the arbitrarily delayed job family. -/
theorem robust_iff :
    (∀ choose b, Serves (follow clocks choose) (Stream.trace b (follow clocks choose))) ↔
      Common clocks := by
  constructor
  · intro robust
    by_contra fail
    unfold Common at fail
    push Not at fail
    obtain ⟨i,miss⟩ := fail
    obtain ⟨fallback,_⟩ := miss i le_rfl
    have choices : ∀ n, ∃ k, i ≤ n → clocks k n ≠ 0 := by
      intro n
      by_cases h : i ≤ n
      · obtain ⟨k,skip⟩ := miss n h
        exact ⟨k,fun _ => skip⟩
      exact ⟨fallback,fun le => (h le).elim⟩
    choose selector spec using choices
    exact Stream.starves (b := i) (c := follow clocks selector) spec (robust selector i)
  intro common choose
  apply (Stream.recurs_iff _).mpr
  intro i
  obtain ⟨j,large,age⟩ := common i
  exact ⟨j,large,age (choose j)⟩

/-- Common periodic service can be decided on one shared window. -/
theorem periodic_iff {period : ℕ} (pos : 0 < period)
    (repeats : ∀ k n, clocks k (n+period) = clocks k n) :
    Common clocks ↔ ∃ n < period, ∀ k, clocks k n = 0 := by
  constructor
  · intro h
    obtain ⟨n,_,both⟩ := h 0
    refine ⟨n % period,Nat.mod_lt _ pos,fun k => ?_⟩
    exact (show Function.Periodic (clocks k) period from repeats k).map_mod_nat n |>.trans (both k)
  rintro ⟨n,_,both⟩ i
  refine ⟨n + i*period,(Nat.le_mul_of_pos_right _ pos).trans (Nat.le_add_left _ _),fun k => ?_⟩
  induction i with
  | zero => simpa using both k
  | succ i ih => rw [Nat.succ_mul,←add_assoc,repeats,ih]

/-- Two phase shifts of the same fair alternation. -/
def shifted (i : Bool) (n : ℕ) : Fin 2 := if n % 2 = i.toNat then 0 else 1

theorem separately : ∀ i b, Serves (shifted i) (Stream.trace b (shifted i)) := by
  intro i
  apply (Stream.recurs_iff _).mpr
  intro n
  cases i
  · exact ⟨2*n,by omega,by simp [shifted]⟩
  exact ⟨2*n+1,by omega,by simp [shifted]⟩

def evade (n : ℕ) := decide (n % 2 = 0)

theorem jointly (b : ℕ) :
    ¬ Serves (follow shifted evade) (Stream.trace b (follow shifted evade)) := by
  apply Stream.starves
  intro i _
  by_cases even : i%2 = 0
  · simp [follow,evade,shifted,even]
  simp [follow,evade,shifted,even]

/-- Without changing either clock, preserving a common age turn
makes arbitrary interleavings safe for this service observer. -/
def aligned (i : Bool) :=
  if i then Balance.clock 2 3 else Blocks.alternate 2 3 (by decide)

theorem shared : Common aligned := by
  apply (periodic_iff aligned (by decide : 0 < 5) ?_).mpr
  · exact ⟨3,by decide,by intro i; cases i <;> decide⟩
  intro i n
  cases i <;> simp only [aligned,Bool.false_eq_true,↓reduceIte]
  · exact Blocks.periodic (Blocks.two 2 3) (by decide) n
  have period : 5 = (2:ℕ) + 3 := by decide
  rw [period,Balance.periodic 2 3 n (by decide)]

theorem aligned_service (choose : ℕ → Bool) (b : ℕ) :
    Serves (follow aligned choose) (Stream.trace b (follow aligned choose)) :=
  (robust_iff aligned).mpr shared choose b

end Switching

namespace Controls

def quota : Blocks.Plan 2 := [(1,3),(0,2)]
def blocked := Blocks.clock quota (by decide)

theorem same_totals :
    visits (Balance.clock 2 3) 0 5 = 2 ∧ visits blocked 0 5 = 2 ∧
    visits (Balance.clock 2 3) 1 5 = 3 ∧ visits blocked 1 5 = 3 := by decide

theorem distinct :
    (List.range 5).map (Balance.clock 2 3) = [1,0,1,0,1] ∧
    (List.range 5).map blocked = [1,1,1,0,0] := by decide

theorem first_job :
    pick (Balance.clock 2 3) (Stream.trace 0 (Balance.clock 2 3)) 1 = some (1,true) ∧
    pick blocked (Stream.trace 0 blocked) 1 = some (1,false) := by
  have v0 : Balance.clock 2 3 0 = 1 := by decide
  have v1 : Balance.clock 2 3 1 = 0 := by decide
  have b0 : blocked 0 = 1 := by decide
  have b1 : blocked 1 = 1 := by decide
  simp [pick,Stream.trace,run,Snapshot.tick,Snapshot.initial,Stream.views,Stream.work,
    WeightedOccurrenceControl.PortfolioFrontier.initial,
    WeightedOccurrenceControl.PortfolioFrontier.selected,
    WeightedOccurrenceControl.PortfolioFrontier.advance,
    sorted,Stream.cost,v0,v1,b0,b1]

end Controls

end Mettapedia.GSLT.Core.GivenClauseLoop.Clock
