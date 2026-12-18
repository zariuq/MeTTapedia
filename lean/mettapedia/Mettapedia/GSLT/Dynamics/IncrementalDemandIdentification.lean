module

public import Mettapedia.GSLT.Dynamics.DemandIdentification
public import Mettapedia.GSLT.Scope.DynamicTheories

/-!
# Memory forced by maintaining a sufficient producer report

An independent side report suffices to disambiguate exact two-demand
bags. Requiring that report to survive insertions forces full counts
on uniform populations, regardless of how the report is chosen.
Admitting a restriction to each named value forces all multiplicities.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Dynamics.DemandIdentification

open Multiset Mettapedia.GSLT.Scope

variable {α T M : Type*}

theorem shift_separates (f : ℕ → T) (sep : ∀ n, 1 < n → f n ≠ f (n*n))
    {a b : ℕ} (before : a < b) : ∃ j, f (a+j) ≠ f (b+j) := by
  by_contra! same
  let d := b-a
  have pos : 0 < d := by omega
  have move (t : ℕ) (large : a ≤ t) : f t = f (t+d) := by
    have eq := same (t-a)
    rwa [show a+(t-a) = t by omega, show b+(t-a) = t+d by omega] at eq
  let n := (a+2)*d
  have tall : a+2 ≤ n := by
    simpa only [Nat.mul_one] using Nat.mul_le_mul_left (a+2) pos
  have period (k : ℕ) : f n = f (n+k*d) := by
    induction k with
    | zero => simp
    | succ k ih => rw [Nat.succ_mul,← Nat.add_assoc]; exact ih.trans (move _ (by omega))
  apply sep n (by omega)
  have length : n + ((n-1)*(a+2))*d = n*n := by
    rw [Nat.mul_assoc]
    change n + (n-1)*n = n*n
    rw [Nat.sub_mul,Nat.one_mul,Nat.add_sub_of_le (Nat.le_mul_self _)]
  exact (period ((n-1)*(a+2))).trans (congrArg f length)

theorem shift_injective (f : ℕ → T) (sep : ∀ n, 1 < n → f n ≠ f (n*n)) :
    Function.Injective (fun n => fun j => f (n+j)) := by
  intro a b eq
  rcases Nat.lt_trichotomy a b with lt|rfl|gt
  · obtain ⟨j,h⟩ := shift_separates f sep lt
    exact (h (congrFun eq j)).elim
  · rfl
  · obtain ⟨j,h⟩ := shift_separates f sep gt
    exact (h (congrFun eq.symm j)).elim

def insertOne (x : α) (b : Multiset α) := x ::ₘ b

theorem inserted (x : α) (j n : ℕ) :
    (insertOne x)^[j] (replicate n x) = replicate (n+j) x := by
  induction j with
  | zero => rfl
  | succ j ih => rw [Function.iterate_succ_apply',ih,Nat.add_succ,replicate_succ]; rfl

variable {X : Type}

/-- No assumption that the observer depends only on the count. -/
theorem count_forced (view : Multiset X → M) (ok : Identifies view) (x : X)
    (step : Supports view (insertOne x)) :
    Function.Injective (fun n => view (replicate n x)) := by
  let f (n : ℕ) := view (replicate n x)
  have sep (n : ℕ) (large : 1 < n) : f n ≠ f (n*n) :=
    ((identifies_iff _).mp ok x n large).symm
  intro n k eq
  apply shift_injective f sep
  funext j
  have same := (step.iterate j).constant eq
  rw [inserted,inserted] at same
  exact same

theorem sufficient (view : Multiset X → M) (faithful : Function.Injective view) :
    Identifies view :=
  (identifies_iff _).mpr fun x n many eq => by
    have same := congrArg card (faithful eq)
    rw [card_replicate, card_replicate] at same
    have larger := Nat.mul_lt_mul_of_pos_left many (by omega : 0 < n)
    rw [Nat.mul_one] at larger
    exact larger.ne same.symm

theorem any_update (view : Multiset X → M) (faithful : Function.Injective view)
    (f : Multiset X → Multiset X) : Supports view f := by
  refine ⟨fun y => view (f (Function.invFun view y)),fun x => ?_⟩
  exact congrArg (fun z => view (f z)) (Function.leftInverse_invFun faithful x)

theorem named_iff [DecidableEq X] (view : Multiset X → M) :
    (Identifies view ∧ (∀ x, Supports view (insertOne x)) ∧
      ∀ x, Supports view (Multiset.filter (Eq x))) ↔ Function.Injective view := by
  constructor
  · rintro ⟨ok,add,select⟩ a b eq
    refine Multiset.ext.mpr fun x => count_forced view ok x (add x) ?_
    have h := (select x).constant eq
    rwa [Multiset.filter_eq,Multiset.filter_eq] at h
  · intro inj
    exact ⟨sufficient _ inj,fun _ => any_update _ inj _,fun _ => any_update _ inj _⟩

theorem card_identifies : Identifies (Multiset.card (α := X)) := by
  apply (identifies_iff _).mpr
  intro x n many
  rw [card_replicate, card_replicate]
  have larger := Nat.mul_lt_mul_of_pos_left many (by omega : 0 < n)
  rw [Nat.mul_one] at larger
  exact larger.ne'

theorem card_inserts (x : X) : Supports Multiset.card (insertOne x) :=
  ⟨Nat.succ,fun b => (card_cons x b).symm⟩

theorem side_lost :
    ¬ Supports (fun b : Multiset Bool => bit b.card) (insertOne true) := by
  have wrong : bit 2 = bit 3 ∧ bit 3 ≠ bit 4 := by decide +kernel
  exact not_supports_of_split (x := replicate 2 true) (y := replicate 3 true)
    (by simpa using wrong.1) (by simpa [insertOne] using wrong.2)

open SatisfactionSquares DynamicTheories

def bitQuery (b : Multiset X) (v : Bool) := bit b.card = v

theorem after_inserts (xs : List X) (b : Multiset X) :
    (run insertOne xs b).card = b.card + xs.length := by
  induction xs generalizing b with
  | nil => simp [run]
  | cons x xs ih =>
    change (run insertOne xs (x ::ₘ b)).card = _
    rw [ih,card_cons,List.length_cons]
    omega

theorem dynamic_card (x : X) (b c : Multiset X) :
    theory (dynSat insertOne bitQuery) b = theory (dynSat insertOne bitQuery) c ↔
      b.card = c.card := by
  constructor
  · intro eq
    apply shift_injective bit (fun n h => by rw [flip n h]; cases bit n <;> decide)
    funext j
    let l := List.replicate j x
    have same := Set.ext_iff.mp eq (l,bit (c.card+j))
    change (bit (run insertOne l b).card = _ ↔ bit (run insertOne l c).card = _) at same
    simpa only [l,after_inserts,List.length_replicate,iff_true] using same
  · intro same
    ext ⟨xs,v⟩
    simp [theory,dynSat,bitQuery,after_inserts,same]

theorem dynamic_least (x : X) (view : Multiset X → M)
    (read : ∀ ⦃a b⦄, view a = view b → bit a.card = bit b.card)
    (updates : ∀ i, Supports view (insertOne i)) {a b : Multiset X} (eq : view a = view b) :
    a.card = b.card := by
  apply (dynamic_card x _ _).mp
  apply dynamicTheory_coarsest insertOne bitQuery view _ updates eq
  intro u v same
  ext j
  simp [theory,bitQuery,read same]

section Minimal

open Mettapedia.GSLT.Core.NonFactorization

universe w

/-- Sufficient side information for a bag whose only edits are
insertions. Minimality is ordered by inclusion of kernels. -/
def Minimal (view : Multiset X → T) : Prop :=
  Identifies view ∧ (∀ x, Supports view (insertOne x)) ∧
  ∀ {Z : Type w} (other : Multiset X → Z), Identifies other → (∀ x, Supports other (insertOne x)) →
    ConstantOnFibers view other → ConstantOnFibers other view

theorem size_minimal (x : X) :
    Minimal.{w,_} (Multiset.card (α := X)) := by
  refine ⟨card_identifies,card_inserts,?_⟩
  intro Z other ok upd coarse b c eq
  apply count_forced other ok x (upd x)
  exact (coarse _ _ (card_replicate ..)).trans
    (eq.trans (coarse _ _ (card_replicate ..)).symm)

variable [DecidableEq X]

/-- At each value retain the count only if every occurrence is that
value. All mixtures are forgotten, including their total size. -/
def uniformPart (b : Multiset X) (x : X) : Option ℕ :=
  if b = replicate b.card x then some b.card else none

theorem reads_uniform (x : X) (n : ℕ) :
    uniformPart (replicate n x) x = some n := by simp [uniformPart]

theorem uniform_step (b : Multiset X) (x y : X) :
    uniformPart (insertOne x b) y =
      if x = y then (uniformPart b y).map Nat.succ else none := by
  by_cases same : x = y
  · subst y
    simp [uniformPart,insertOne,replicate_succ]
  · have mixed : insertOne x b ≠ replicate (insertOne x b).card y :=
      fun h => same (eq_replicate_card.mp h x (mem_cons_self ..))
    rw [uniformPart,ite_eq_right mixed,ite_eq_right same]

theorem uniform_inserts (x : X) : Supports uniformPart (insertOne x) :=
  ⟨fun old y => if x = y then (old y).map Nat.succ else none,
    fun b => funext (fun y => (uniform_step b x y).symm)⟩

theorem uniform_identifies : Identifies (uniformPart (X := X)) := by
  refine (identifies_iff _).mpr fun x n many eq => ?_
  have h := congrFun eq x
  rw [reads_uniform,reads_uniform,Option.some.injEq] at h
  exact (identifies_iff _).mp card_identifies x n many (by rw [card_replicate, card_replicate,h])

theorem stays_mixed {c : Multiset X} {x : X} (miss : uniformPart c x = none) :
    uniformPart (insertOne x c) = uniformPart (insertOne x (insertOne x c)) := by
  funext y
  by_cases eq : x = y
  · subst y
    simp [uniform_step,miss]
  · simp [uniform_step,eq]

theorem uniform_minimal : Minimal.{w,_} (uniformPart (X := X)) := by
  refine ⟨uniform_identifies,uniform_inserts,?_⟩
  intro Z other ok upd coarse b c eq
  have preserve (x : X) (n : ℕ) (u : Multiset X)
      (same : other (replicate n x) = other u) :
      uniformPart u x = some n := by
    by_cases full : u = replicate u.card x
    · have h : n = u.card := count_forced other ok x (upd x)
        (same.trans (congrArg other full))
      rw [uniformPart,ite_eq_left full,h]
    have miss : uniformPart u x = none := by rw [uniformPart,ite_eq_right full]
    have one := (upd x).constant same
    have two := (upd x).constant one
    have wrong := one.trans ((coarse _ _ (stays_mixed miss)).trans two.symm)
    have impossible : n+1 = n+1+1 := by
      apply count_forced other ok x (upd x)
      dsimp only
      rw [replicate_succ _ (n+1),replicate_succ]
      exact wrong
    omega
  funext x
  by_cases hb : b = replicate b.card x
  · rw [uniformPart,ite_eq_left hb]
    exact (preserve x _ _ ((congrArg other hb).symm.trans eq)).symm
  by_cases hc : c = replicate c.card x
  · exact (preserve x _ _ ((congrArg other hc).symm.trans eq.symm)).trans
      (show uniformPart c x = some c.card by rw [uniformPart,ite_eq_left hc]).symm
  simp [uniformPart,hb,hc]

theorem loses_size :
    ¬ ConstantOnFibers (uniformPart (X := Bool)) card := by
  intro test
  have wrong := test {true,false} {true,true,false} (by
    funext x
    cases x <;> decide +kernel)
  exact (by decide : (2 : ℕ) ≠ 3) wrong

theorem loses_name :
    ¬ ConstantOnFibers (card (α := Bool)) uniformPart := by
  intro test
  have bad := congrFun (test {true} {false} rfl) true
  exact (by decide : some (1:ℕ) ≠ none) bad

theorem no_common_coarsening (other : Multiset Bool → M) (ok : Identifies other)
    (upd : ∀ x, Supports other (insertOne x)) :
    ¬ (ConstantOnFibers card other ∧ ConstantOnFibers uniformPart other) := by
  rintro ⟨size,mixed⟩
  have force := (size_minimal false).2.2 other ok upd size
  exact loses_size (fun b c same => force b c (mixed b c same))

end Minimal

section Congruence

def Updates {X : Type} {M : Type*} (view : Multiset X → M) := ∀ x, Supports view (insertOne x)

variable {X : Type} {M : Type*} {view : Multiset X → M} {p q : Multiset X}

theorem Updates.add (updates : Updates view) (eq : view p = view q) (b : Multiset X) :
    view (p+b) = view (q+b) := by
  induction b using Multiset.induction_on with
  | empty => simpa
  | cons x s ih =>
    simpa only [add_cons,insertOne] using (updates x).constant ih

theorem Updates.both (updates : Updates view) {r s : Multiset X}
    (pq : view p = view q) (rs : view r = view s) : view (p+r) = view (q+s) :=
  (updates.add pq r).trans (by simpa only [add_comm q] using updates.add rs q)

theorem Updates.scale (updates : Updates view) (eq : view p = view q) (n : ℕ) :
    view (n • p) = view (n • q) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [succ_nsmul,succ_nsmul]
    exact updates.both ih eq

end Congruence

end Mettapedia.GSLT.Dynamics.DemandIdentification
